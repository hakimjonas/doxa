/// Defunctionalized interpreter: evaluation, quoting, conversion, and
/// bidirectional type checking, all sharing one driver loop.
///
/// Implements the semantics described in `SPEC.md` §4 and §3.3 without
/// using the host call stack for semantic recursion. See SPEC §4.5 for
/// the rationale: Church-encoded programs in pure CoC routinely produce
/// β-reduction chains and nested-binder structures that exceed any
/// fixed-size call stack, and a [StackOverflowError] would violate SPEC
/// §6's error-reporting contract. The checker (which consumes the same
/// terms a parser produces, including Church-encoded terms) is held to
/// the same invariant.
///
/// Architecture: **one driver loop** ([_drive]) dispatches over a sealed
/// [_Step] (evaluate a term, apply two values, quote a value, conv two
/// values, check/infer a term, yield a value/term/conv-result) and an
/// explicit control stack of [_Frame]s. Eval, apply, quote, conv, check,
/// and infer all share the same driver and the same stack.
///
/// Invariant: **no function in this file calls itself transitively, and
/// no function in this file calls any other semantic function.** The only
/// Dart calls are [_drive]'s single entry from each public API and the
/// pattern-match dispatch inside [_drive]'s `while (true)` loop. Therefore
/// the host call stack is bounded by a small constant, independent of
/// β-reduction depth, binder nesting, neutral-spine length, conversion
/// mismatch depth, OR source term depth.
///
/// Public entry points:
///
///   * [eval]: evaluate a [Term] in an [Env] to a [Value]
///   * [apply]: apply one [Value] to another
///   * [quote]: reify a [Value] back to a [Term] at a given context depth
///   * [nf]: normal form: a single driver run that evaluates and then
///     quotes, with no intermediate Dart frame between the two phases
///   * [conv]: definitional equality of two [Value]s at a given depth,
///     returning a [ConvResult] that carries the first-found mismatch on
///     failure (SPEC §4.3, strict on universe levels in v1)
///   * [infer]: bidirectional type inference: produce the type [Value]
///     of a term under a [Ctx], throwing [DoxaCheckError] on failure
///   * [check]: bidirectional type checking against an expected type,
///     throwing [DoxaCheckError] on mismatch
///
/// Invariants upheld by callers:
///
///   * [eval] is only called on de-Bruijn-only terms. [TFree] reaching
///     evaluation throws [StateError]: indicates an elaborator bug, not
///     a user error.
///   * [apply] is only called on a function-shaped head ([VLam] or
///     [VNeutral]). A non-function head throws [StateError]: indicates
///     a type-checker bug, not a user error.
///   * [quote] uses de Bruijn *levels* (counted from the root). The
///     `level` argument counts how many binders already surround the
///     value being quoted.
///   * [conv] does **not** compare [VLam] domain annotations. The domain
///     is only present for [quote]'s reconstruction; the type of a lambda
///     comes from its enclosing Pi via bidirectional checking, not from
///     the annotation (SPEC §4.3).
///   * [infer] / [check] receive kernel terms with no [TFree] (the
///     elaborator closes free names before handing off). A [TFree]
///     reaching either throws [UnexpectedFree].
library;

import 'dart:math' show max;

import 'check.dart';
import 'ctx.dart';
import 'env.dart';
import 'level.dart';
import 'meta.dart';
import 'registry.dart';
import 'surface.dart' show DoxaSpan;
import 'term.dart';
import 'value.dart';

part 'eval_helpers.dart';

// -------------------------------------------------------------------------
// Level constants (universe polymorphism).
// -------------------------------------------------------------------------
const _l0 = LLevel(0);
const _l1 = LLevel(1);
const _vType1 = VType(_l1);

/// Classification sentinel for [_inferValueType]'s Pi arm.
///
/// That helper is only asked whether the type it returns is
/// Prop-sorted or SProp-sorted, and neither predicate matches a
/// [VType]. The level is therefore irrelevant; `Type 0` is chosen so
/// the value stays a well-formed sort. This is not a type claim and
/// never leaves the irrelevance check.
const _vSortTypeSentinel = VType(_l0);

// ===========================================================================
// Conversion result.
// ===========================================================================

/// The outcome of a definitional-equality check.
sealed class ConvResult {
  /// Base constructor.
  const ConvResult();

  /// True if the two values converted.
  bool get isOk => this is ConvOk;
}

/// Values converted successfully.
final class ConvOk extends ConvResult {
  /// The singleton success result.
  const ConvOk();
}

/// Values failed to convert. [got] and [expected] are the innermost
/// two sub-values at which the comparison first diverged. "Innermost"
/// because the driver delivers the deepest mismatch upward through any
/// outer conv frames unchanged, outer frames do not wrap or re-describe
/// the mismatch, so what the caller sees is the actual diverging pair.
///
/// A higher layer produces human-readable diagnostics by [quote]-ing
/// both values at the originating depth.
final class ConvMismatch extends ConvResult {
  /// The value that was produced / inferred.
  final Value got;

  /// The value that was expected.
  final Value expected;

  /// Creates a conversion mismatch.
  const ConvMismatch(this.got, this.expected);
}

/// Conversion was not decided because a Miller pattern problem was
/// postponed. The corresponding obligation is stored on the
/// [MetaContext] under [constraintId]. This is not [ConvOk]: callers
/// that can continue elaboration proceed under the recorded obligation,
/// and callers that cannot propagate or reject it.
final class ConvPostponed extends ConvResult {
  /// The id of the constraint in the meta context's store.
  final int constraintId;

  /// Creates a postponed conversion result.
  const ConvPostponed(this.constraintId);
}

// -------------------------------------------------------------------------
// Level constraints and materialization.
// -------------------------------------------------------------------------

/// Resolve solved level metavariables in [level].
Level _materializeLevel(Level level, MetaContext? metas) =>
    metas == null ? level : metas.resolveLevels(level);

/// Create and record a deferred level constraint when [left] or [right]
/// still mentions an unsolved level metavariable. Returns null when no
/// constraint is needed.
ConvPostponed? _maybePostponeLevel(
  Level left,
  Level right,
  LevelConstraintRelation relation,
  MetaContext? metas,
  DoxaSpan? span,
) {
  if (metas == null) return null;
  if (!levelContainsMeta(left) && !levelContainsMeta(right)) return null;
  final id = metas.allocateConstraintId();
  final constraint = DeferredLevelConstraint(
    id: id,
    origin: span ?? metas.activeSpan,
    left: left,
    right: right,
    relation: relation,
    unsolvedLevelMetaIds:
        {...levelMetaIds(left), ...levelMetaIds(right)}.toList()..sort(),
  );
  constraint.retry = () => _retryLevelConstraint(constraint, metas);
  metas.addConstraint(constraint);
  return ConvPostponed(id);
}

/// Retry one deferred level constraint.
///
/// Equality with a bare metavariable side solves that metavariable by the
/// hard-equality rules; `?m = max(?m, l)` reduces to the lower bound
/// `l <= ?m`; inequalities and compound equalities never assign a level
/// metavariable during elaboration. With no unsolved meta the constraint is
/// decided by [levelEq] or [levelLeq].
ConstraintRetryOutcome _retryLevelConstraint(
  DeferredLevelConstraint constraint,
  MetaContext metas,
) {
  final left = metas.resolveLevels(constraint.left);
  final right = metas.resolveLevels(constraint.right);
  constraint.left = left;
  constraint.right = right;
  final unsolved = <int>{...levelMetaIds(left), ...levelMetaIds(right)};
  constraint.unsolvedLevelMetaIds = unsolved.toList()..sort();
  if (unsolved.isEmpty) {
    final ok =
        constraint.relation == LevelConstraintRelation.eq
            ? levelEq(left, right)
            : levelLeq(left, right);
    return ok ? ConstraintRetryOutcome.solved : ConstraintRetryOutcome.failed;
  }
  if (constraint.relation == LevelConstraintRelation.eq) {
    final nl = normalizeLevel(left);
    final nr = normalizeLevel(right);
    if (levelEq(nl, nr)) return ConstraintRetryOutcome.solved;
    final lm = bareLevelMetaId(nl);
    final rm = bareLevelMetaId(nr);
    if (lm != null && rm != null) {
      if (lm == rm) return ConstraintRetryOutcome.solved;
      final later = lm > rm ? lm : rm;
      final earlier = lm > rm ? rm : lm;
      if (!metas.isLevelSolved(later)) {
        metas.solveLevel(later, LMeta(earlier));
      }
      return ConstraintRetryOutcome.solved;
    }
    if (lm != null) {
      if (levelMetaIds(nr).contains(lm)) {
        final reduced = withoutBareLevelMetaComponent(nr, lm);
        if (reduced != null) {
          constraint.relation = LevelConstraintRelation.leq;
          constraint.left = reduced;
          constraint.right = LMeta(lm);
          return ConstraintRetryOutcome.pending;
        }
        constraint.occursCheckMetaId = lm;
        return ConstraintRetryOutcome.failed;
      }
      if (!metas.isLevelSolved(lm)) metas.solveLevel(lm, right);
      return ConstraintRetryOutcome.solved;
    }
    if (rm != null) {
      if (levelMetaIds(nl).contains(rm)) {
        final reduced = withoutBareLevelMetaComponent(nl, rm);
        if (reduced != null) {
          constraint.relation = LevelConstraintRelation.leq;
          constraint.left = reduced;
          constraint.right = LMeta(rm);
          return ConstraintRetryOutcome.pending;
        }
        constraint.occursCheckMetaId = rm;
        return ConstraintRetryOutcome.failed;
      }
      if (!metas.isLevelSolved(rm)) metas.solveLevel(rm, left);
      return ConstraintRetryOutcome.solved;
    }
  }
  return ConstraintRetryOutcome.pending;
}

/// Compare two reference level lists strictly (equality).
ConvResult _levelListsConvert(
  List<Level> a,
  List<Level> b,
  MetaContext? metas,
  DoxaSpan? span,
) {
  if (a.length != b.length) {
    return const ConvMismatch(VUnknown(), VUnknown());
  }
  final pending = <int>[];
  for (var i = 0; i < a.length; i++) {
    var left = _materializeLevel(a[i], metas);
    var right = _materializeLevel(b[i], metas);
    final p = _maybePostponeLevel(
      left,
      right,
      LevelConstraintRelation.eq,
      metas,
      span,
    );
    if (p != null) {
      pending.add(p.constraintId);
      continue;
    }
    left = _materializeLevel(a[i], metas);
    right = _materializeLevel(b[i], metas);
    if (!levelEq(left, right)) {
      return ConvMismatch(VType(left), VType(right));
    }
  }
  if (pending.isNotEmpty) {
    return ConvPostponed(pending.first);
  }
  return _ok;
}

/// The canonical success value, reused to avoid per-call allocation.
const ConvOk _ok = ConvOk();

// ===========================================================================
// Steps: what the driver is currently doing.
// ===========================================================================

/// A single step of the machine.
sealed class _Step {
  const _Step();
}

/// Evaluate [term] in [env]; yields a [Value].
final class _Eval extends _Step {
  final Term term;
  final Env env;
  const _Eval(this.term, this.env);
}

/// Apply [fn] to [arg]; yields a [Value].
final class _Apply extends _Step {
  final Value fn;
  final Value arg;
  const _Apply(this.fn, this.arg);
}

/// Quote [value] at [level]; yields a [Term].
final class _Quote extends _Step {
  final Value value;
  final int level;
  const _Quote(this.value, this.level);
}

/// Deliver [value] to the pending frame (or return it if the stack is empty).
final class _YieldV extends _Step {
  final Value value;
  const _YieldV(this.value);
}

/// Deliver [term] to the pending frame (or return it if the stack is empty).
final class _YieldT extends _Step {
  final Term term;
  const _YieldT(this.term);
}

/// Compare [a] and [b] for definitional equality at context depth [level];
/// yields a [ConvResult].
final class _Conv extends _Step {
  final Value a;
  final Value b;
  final int level;
  const _Conv(this.a, this.b, this.level);
}

/// Check that [got] is a subtype of [expected] at context depth [level];
/// yields a [ConvResult] (reusing the same result type because the
/// diagnostic shape is identical).
///
/// Subtype differs from [_Conv] only at universes (`Type n ≤ Type m`
/// iff `n ≤ m`) and recurses through Pi contravariantly in the domain
/// and covariantly in the codomain. Everywhere else it is strict
/// equality (via [_Conv]), CIC's `≤` is a small relaxation of `≡`,
/// not a general subtyping relation.
///
/// Used at the Conv rule in the checker and at application
/// argument-against-domain checks (SPEC §8.3).
final class _Subtype extends _Step {
  final Value got;
  final Value expected;
  final int level;
  const _Subtype(this.got, this.expected, this.level);
}

/// Deliver [result] to the pending frame (or return it if the stack is
/// empty).
final class _YieldC extends _Step {
  final ConvResult result;
  const _YieldC(this.result);
}

/// Infer the type of [term] under [ctx]; yields a [Value] (the inferred
/// type) on the [_YieldV] channel. Throws a [DoxaCheckError] on failure.
final class _Infer extends _Step {
  final Ctx ctx;
  final Term term;
  const _Infer(this.ctx, this.term);
}

/// Check that [term] has type [expected] under [ctx]; on success yields
/// the [expected] value on the [_YieldV] channel (a sentinel, callers
/// that don't care about the result value can discard it). Throws a
/// [DoxaCheckError] on mismatch.
final class _Check extends _Step {
  final Ctx ctx;
  final Term term;
  final Value expected;
  const _Check(this.ctx, this.term, this.expected);
}

// ===========================================================================
// Frames: what to do when a value or term is delivered.
// ===========================================================================

/// A continuation on the control stack.
sealed class _Frame {
  const _Frame();
}

// --- Value-consuming frames (fired when current step is [_YieldV]) ---

/// After the function position of a [TApp] is evaluated, evaluate the
/// argument in [env] and then apply.
final class _EvalArg extends _Frame {
  final Term arg;
  final Env env;
  const _EvalArg(this.arg, this.env);
}

/// After the argument of a [TApp] is evaluated, apply [fn] to it.
final class _ApplyFn extends _Frame {
  final Value fn;
  const _ApplyFn(this.fn);
}

/// After a function value is produced (e.g. by forcing a [VDelayed]),
/// apply it to the already-known [arg]. This is the mirror of
/// [_ApplyFn]: there the function is known and the arg is being
/// computed; here the arg is known and the function is being computed.
/// Used by [VDelayed] re-application so the forced head is applied to
/// the pending argument in the correct order (`forced arg`, not
/// `arg forced`).
final class _ApplyArg extends _Frame {
  final Value arg;
  const _ApplyArg(this.arg);
}

/// After a [TLam]'s domain is evaluated, wrap with [env] and [body]
/// into a [VLam].
final class _BuildLam extends _Frame {
  final Env env;
  final Term body;
  final String? nameHint;
  final Icit icit;
  const _BuildLam(this.env, this.body, this.nameHint, this.icit);
}

/// After a [TPi]'s domain is evaluated, wrap with [env] and [codomain]
/// into a [VPi].
final class _BuildPi extends _Frame {
  final Env env;
  final Term codomain;
  final String? nameHint;
  final Icit icit;
  const _BuildPi(this.env, this.codomain, this.nameHint, this.icit);
}

/// After a [TLet]'s bound expression is evaluated, extend [env] with
/// the value and evaluate [body] under the extended env. Does NOT
/// produce a VLet, eval inlines the let entirely.
final class _EvalLetBody extends _Frame {
  final Env env;
  final Term body;
  final bool isRec;
  final String? name;
  final int? decreasingArg;
  final int? arity;
  const _EvalLetBody(
    this.env,
    this.body, {
    this.isRec = false,
    this.name,
    this.decreasingArg,
    this.arity,
  });
}

/// Fires after a [TMatch]'s scrutinee is evaluated. `value` is the
/// scrutineeV. Schedules motive evaluation (if any) followed by
/// [_MatchDispatch]. If [motive] is null, goes straight to dispatch
/// with a null motiveV.
final class _MatchAfterScrutinee extends _Frame {
  final Term? motive;
  final List<TMatchCase> cases;
  final Env env;
  const _MatchAfterScrutinee(this.motive, this.cases, this.env);
}

/// Fires after the motive is evaluated (stuck scrutinee with explicit
/// motive path only). `value` is the motiveV; the handler builds the
/// stuck [VMatch]. For the canonical-scrutinee and null-motive paths,
/// [_MatchAfterScrutinee] handles the dispatch directly without
/// allocating this frame.
final class _MatchDispatch extends _Frame {
  final Value scrutineeV;
  final List<TMatchCase> cases;
  final Env env;
  const _MatchDispatch(this.scrutineeV, this.cases, this.env);
}

/// Progressively build a [VData] by evaluating its args left-to-right.
///
/// Index-based accumulator: [collected] is mutated in place as each
/// arg's value is delivered, and [nextIndex] advances along [args]
/// (the original, shared arg list). Yields the final [VData] when
/// `nextIndex == args.length` after the append. O(N) total, matching
/// the VNeutral spine pattern in conv.
final class _BuildData extends _Frame {
  final String name;
  final List<Value> collected;
  final List<Term> args;
  final int nextIndex;
  final Env env;
  final List<Level> levels;
  const _BuildData(
    this.name,
    this.collected,
    this.args,
    this.nextIndex,
    this.env,
    this.levels,
  );
}

/// Progressively quote a [VData]'s args. T-consuming: when the current
/// arg's Term is delivered, append to [collected] in place and advance
/// `nextIndex` along the original [args] list.
final class _QDataArg extends _Frame {
  final String name;
  final List<Term> collected;
  final List<Value> args;
  final int nextIndex;
  final int level;
  final List<Level> levels;
  const _QDataArg(
    this.name,
    this.collected,
    this.args,
    this.nextIndex,
    this.level,
    this.levels,
  );
}

/// Progressively quote a [VConstr]'s args (mirror of [_QDataArg]).
final class _QConstrArg extends _Frame {
  final String dataName;
  final String ctorName;
  final List<Term> collected;
  final List<Value> args;
  final int nextIndex;
  final int level;
  final List<Level> levels;
  const _QConstrArg(
    this.dataName,
    this.ctorName,
    this.collected,
    this.args,
    this.nextIndex,
    this.level,
    this.levels,
  );
}

/// After the current delivered value `f` is yielded, apply it to
/// [args]`[nextIndex]` and continue (via another _ApplyChain if more
/// args remain, or yield directly when done).
///
/// Used by ι-reduction to drive a sequence of applications of the
/// selected method to the ctor's non-param args (interleaved with
/// recursive-call values). Each step runs through the driver, so
/// subsequent ι-reductions on returned VRec values unfold naturally.
final class _ApplyChain extends _Frame {
  /// The full argument list to apply, left-to-right.
  final List<Value> args;

  /// The index of the next arg to apply (guaranteed in range when
  /// this frame is pushed).
  final int nextIndex;

  const _ApplyChain(this.args, this.nextIndex);
}

/// Progressively build a [VConstr] by evaluating its args
/// left-to-right. Same index-based pattern as [_BuildData].
final class _BuildConstr extends _Frame {
  final String dataName;
  final String ctorName;
  final List<Value> collected;
  final List<Term> args;
  final int nextIndex;
  final Env env;
  final DataDecl? data;
  final CtorDecl? ctor;
  final Map<String, TopBindingEntry>? topBindings;
  final List<Level> levels;
  const _BuildConstr(
    this.dataName,
    this.ctorName,
    this.collected,
    this.args,
    this.nextIndex,
    this.env,
    this.data,
    this.ctor,
    this.topBindings,
    this.levels,
  );
}

/// After a [TQuot]'s carrier is evaluated, evaluate the relation and
/// produce [VQuot].
final class _EvalQuot extends _Frame {
  final Term relation;
  final Env env;
  final Value sort;
  final Value? carrier;
  const _EvalQuot(this.relation, this.env, this.sort, [this.carrier]);
}

/// After a [TQuotMk]'s arg is evaluated, produce [VQuotMk].
final class _EvalQuotMk extends _Frame {
  final Value sort;
  const _EvalQuotMk(this.sort);
}

/// After a [TQuotLift]'s function is evaluated, evaluate the compatibility
/// proof and produce [VQuotLift]. The term is the induced map, so there is
/// no ι-reduction here: applying it to an injection reduces in [_Apply].
final class _EvalQuotLift extends _Frame {
  final Term proofTerm;
  final Env env;
  final Value? fn;
  const _EvalQuotLift(this.proofTerm, this.env, [this.fn]);
}

/// After a [TQuotInd]'s motive is evaluated, evaluate the injection proof
/// and produce [VQuotInd]. The term is the eliminator, so there is no
/// ι-reduction here: applying it to an injection reduces in [_Apply].
final class _EvalQuotInd extends _Frame {
  final Term proofTerm;
  final Env env;
  final Value? motive;
  const _EvalQuotInd(this.proofTerm, this.env, [this.motive]);
}

/// After a [TQuotSound]'s left injection is evaluated, evaluate the right
/// injection and then the proof, producing [VQuotSound].
final class _EvalQuotSound extends _Frame {
  final Term rhsTerm;
  final Term proofTerm;
  final Env env;
  final Value? lhs;
  final Value? rhs;
  const _EvalQuotSound(
    this.rhsTerm,
    this.proofTerm,
    this.env, [
    this.lhs,
    this.rhs,
  ]);
}

/// Eval a [TProj] expression: evaluate the expr, then project the field.
final class _EvalProj extends _Frame {
  final String fieldName;
  const _EvalProj(this.fieldName);
}

/// After inferring the type of a [TProj]'s qualifier, look up the
/// field's declared type from the record's constructor.
final class _InferProjFieldType extends _Frame {
  final String fieldName;
  final Term qualifier;
  final Env outerEnv;
  const _InferProjFieldType(this.fieldName, this.qualifier, this.outerEnv);
}

/// Cross-mode frame. When a value is delivered, transition to quote mode
/// at the captured [level]. Used to bridge from eval back to quote when
/// a closure has just been opened for quote's benefit.
final class _QuoteAt extends _Frame {
  final int level;
  const _QuoteAt(this.level);
}

/// Cross-mode. When a value is delivered, stash it as the "got" side,
/// schedule applying [rightV] to the same [applied] argument to get the
/// "expected" side, and then conv at [level]. Produces:
///
///   [_ConvPairLeft] → pop → _Apply(rightV, applied) → [_ConvPairRight] → pop
///   → _Conv(stashedLeft, deliveredRight, level)
final class _ConvPairLeft extends _Frame {
  final Value rightV;
  final Value applied;
  final int level;

  /// True means "after pairing, do subtype"; false means conv.
  final bool asSubtype;
  const _ConvPairLeft(
    this.rightV,
    this.applied,
    this.level, {
    this.asSubtype = false,
  });
}

/// Sister frame of [_ConvPairLeft]: when the second value arrives, pair it
/// with [stashedLeft] and kick off a _Conv.
final class _ConvPairRight extends _Frame {
  final Value stashedLeft;
  final int level;

  /// True means "finish with subtype"; false means conv.
  final bool asSubtype;
  const _ConvPairRight(this.stashedLeft, this.level, {this.asSubtype = false});
}

// --- Conv-sequencing frames (fired when current step is [_YieldC]) ---

/// Sequential AND: if the conv just delivered is Ok or postponed, run a
/// second _Conv [then]; a mismatch short-circuits and propagates unchanged.
/// A pending result from the first comparison is carried through [then] so
/// later mismatches dominate and a posteriori success still yields the
/// postponed obligation.
///
/// Used for Pi-Pi comparison (first compare domains, then compare opened
/// codomains) and for neutral spine comparison.
final class _ConvThen extends _Frame {
  final _Conv then;
  const _ConvThen(this.then);
}

/// Merge a carried [pending] result with the comparison just delivered:
/// a mismatch dominates, and otherwise the earlier postponed obligation is
/// yielded after all later comparisons succeeded.
final class _ConvMergePending extends _Frame {
  final ConvPostponed pending;
  const _ConvMergePending(this.pending);
}

/// Sequential AND with cross-mode bridge: if the conv just delivered is
/// Ok, apply both [leftV] and [rightV] to a fresh neutral at [level] and
/// compare the resulting bodies at [level]+1. Otherwise propagate the
/// mismatch unchanged.
///
/// Used for:
///   * Pi-Pi codomain descent (conv: both sides leftV/rightV wrap the
///     original Pi's codomain closure; [asSubtype] false).
///   * Pi-Pi subtype codomain descent ([asSubtype] true, the final
///     comparison is [_Subtype] covariantly).
///   * VLam-VLam body descent.
final class _ConvThenOpen extends _Frame {
  final Value leftV;
  final Value rightV;
  final int level;

  /// True means "after opening, compare bodies with _Subtype (covariant)";
  /// false means "with _Conv (strict)."
  final bool asSubtype;
  const _ConvThenOpen(
    this.leftV,
    this.rightV,
    this.level, {
    this.asSubtype = false,
  });
}

// --- Check/infer frames (value-consuming unless noted) ---

/// After inferring the domain's type of a [TPi]: require VType, stash
/// its level [n], and schedule evaluation of the domain so we can
/// extend the context for the codomain.
final class _InferPiHaveDomType extends _Frame {
  final Ctx ctx;
  final Term dom;
  final Term cod;
  const _InferPiHaveDomType(this.ctx, this.dom, this.cod);
}

/// After evaluating the domain of a [TPi]: extend the context with the
/// domain value and schedule inferring the codomain. The stashed [n] is
/// the domain's universe level.
final class _InferPiHaveDomV extends _Frame {
  final Ctx ctx;
  final Term cod;

  /// Domain sort (Prop or Type n).
  final _Sort domSort;
  const _InferPiHaveDomV(this.ctx, this.cod, this.domSort);
}

/// After inferring the codomain's type of a [TPi]: require VType, combine
/// with stashed [n] into VType(max n m) and yield.
final class _InferPiHaveCodType extends _Frame {
  /// Stashed domain sort (from the prior dom-type check).
  final _Sort domSort;
  const _InferPiHaveCodType(this.domSort);
}

/// After inferring the function type of a [TApp]: require VPi, schedule
/// checking the argument against the domain, and remember the codomain
/// closure plus the evaluation env for the argument.
final class _InferAppHaveFnType extends _Frame {
  final Ctx ctx;
  final Term arg;
  const _InferAppHaveFnType(this.ctx, this.arg);
}

/// After checking the argument of a [TApp] succeeded: schedule evaluating
/// the argument in [env], carrying [cod] so we can apply it to the value.
final class _InferAppHaveCheck extends _Frame {
  final Closure cod;
  final Term arg;
  final Env env;
  const _InferAppHaveCheck(this.cod, this.arg, this.env);
}

/// After evaluating the argument of a [TApp]: evaluate the codomain
/// closure's body in its env extended with the argument value. The
/// resulting value yields as the App's inferred type.
final class _InferAppHaveArgV extends _Frame {
  final Closure cod;
  const _InferAppHaveArgV(this.cod);
}

/// After inferring the domain annotation's type on a [TLam]: require
/// VType, schedule evaluating the annotation to form the extended
/// context for inferring the body.
final class _InferLamHaveDomType extends _Frame {
  final Ctx ctx;
  final Term dom;
  final Term body;
  final String? nameHint;
  const _InferLamHaveDomType(this.ctx, this.dom, this.body, this.nameHint);
}

/// After evaluating the domain annotation of a [TLam]: extend the ctx
/// and schedule inferring the body. The body's level is ctx.level+1.
final class _InferLamHaveDomV extends _Frame {
  final Ctx ctx;
  final Term body;
  final String? nameHint;
  const _InferLamHaveDomV(this.ctx, this.body, this.nameHint);
}

/// After inferring the body type of a [TLam]: schedule quoting the body
/// type at [bodyLevel] so we can build a Pi with the body-as-closure.
/// The outer [env] and evaluated domain [domV] will be captured by the
/// Pi's closure.
final class _InferLamHaveBodyType extends _Frame {
  final Env env;
  final Value domV;
  final int bodyLevel;
  final String? nameHint;
  const _InferLamHaveBodyType(
    this.env,
    this.domV,
    this.bodyLevel,
    this.nameHint,
  );
}

/// T-consuming frame. After quoting the body type of a [TLam]: build
/// and yield VPi(domV, Closure(env, bodyTerm)).
final class _InferLamHaveBodyTerm extends _Frame {
  final Env env;
  final Value domV;
  final String? nameHint;
  const _InferLamHaveBodyTerm(this.env, this.domV, this.nameHint);
}

// --- let sequencing frames (infer and check) ---

/// After inferring the domain's type on a TLet: require VType/VProp,
/// then evaluate the domain to a value.
///
/// [checkExpected] is null when the let is being inferred and the
/// expected type when the let is being checked. It is carried through
/// the chain to choose the body's mode in [_LetHaveBoundV].
final class _LetHaveDomType extends _Frame {
  final Ctx ctx;
  final Term domain;
  final Term bound;
  final Term body;
  final String? nameHint;
  final Value? checkExpected;
  const _LetHaveDomType(
    this.ctx,
    this.domain,
    this.bound,
    this.body,
    this.nameHint,
    this.checkExpected,
  );
}

/// After evaluating the domain of a TLet: check the bound expression
/// against it, then evaluate the bound expression to a value.
final class _LetHaveDomV extends _Frame {
  final Ctx ctx;
  final Term bound;
  final Term body;
  final String? nameHint;
  final Value? checkExpected;
  const _LetHaveDomV(
    this.ctx,
    this.bound,
    this.body,
    this.nameHint,
    this.checkExpected,
  );
}

/// After `check(ctx, bound, domainV)` succeeds: evaluate the bound
/// expression to a value so we can bind it in the ctx.
final class _LetHaveCheck extends _Frame {
  final Ctx ctx;
  final Term bound;
  final Term body;
  final Value domainV;
  final String? nameHint;
  final Value? checkExpected;
  const _LetHaveCheck(
    this.ctx,
    this.bound,
    this.body,
    this.domainV,
    this.nameHint,
    this.checkExpected,
  );
}

/// After evaluating the bound expression of a TLet: extend the ctx
/// with (domainV, boundV) and elaborate the body. Infer the body's type
/// when [checkExpected] is null; otherwise check the body against it.
final class _LetHaveBoundV extends _Frame {
  final Ctx ctx;
  final Term body;
  final Value domainV;
  final Value? checkExpected;
  const _LetHaveBoundV(this.ctx, this.body, this.domainV, this.checkExpected);
}

// --- infer(TData) / infer(TConstr) sequencing ---

/// After a TData or TConstr's arg[nextIndex] has passed `_Check`, evaluate
/// it in the caller's ctx.env so the resulting value can extend the
/// telescope environment for checking arg[nextIndex + 1].
///
/// Holds everything needed to continue processing: the data decl (and
/// optional ctor decl if this is a TConstr inference), the argument
/// list, the index of the arg just checked, the running telescope env
/// (built from the outer scope plus all previously-evaluated args), and
/// the combined telescope types of the head being applied.
final class _InferIndAfterCheck extends _Frame {
  /// The inductive type being inferred.
  final DataDecl dataDecl;

  /// The constructor being inferred (null when inferring a TData head).
  final CtorDecl? ctorDecl;

  /// The caller's ctx, for evaluating args in the outer env and
  /// scheduling further checks under ctx-extending frames.
  final Ctx ctx;

  /// The full argument list (all of them; not sublist-copied).
  final List<Term> args;

  /// The index of the argument that was just checked.
  final int index;

  /// The telescope env: outer ENil extended by each previously-evaluated
  /// arg. At index=0's _InferIndAfterCheck fire, this is ENil; at index=k's
  /// fire, it has values for args[0..k-1]. `Env` because telescope types
  /// are elaborated under the telescope binders (not the caller's).
  final Env teleEnv;

  /// Level arguments instantiated at the reference.
  final List<Level> levels;

  const _InferIndAfterCheck({
    required this.dataDecl,
    required this.ctorDecl,
    required this.ctx,
    required this.args,
    required this.index,
    required this.teleEnv,
    required this.levels,
  });
}

/// After `_InferIndAfterCheck` scheduled `_Eval(args[index], ctx.env)`
/// and the value is produced, extend the telescope env with it and
/// either schedule the next arg's check or produce the final result.
final class _InferIndAfterEval extends _Frame {
  final DataDecl dataDecl;
  final CtorDecl? ctorDecl;
  final Ctx ctx;
  final List<Term> args;
  final int index;
  final Env teleEnv;

  /// Level arguments instantiated at the reference.
  final List<Level> levels;

  const _InferIndAfterEval({
    required this.dataDecl,
    required this.ctorDecl,
    required this.ctx,
    required this.args,
    required this.index,
    required this.teleEnv,
    required this.levels,
  });
}

/// After inferring the annotation's type on a TLam being check-ed against
/// a VPi: require the annotation type to be a sort, then schedule
/// evaluating the annotation term so we can compare it contravariantly
/// against the Pi's domain (see [_CheckLamAnnotV]).
final class _CheckLamAnnotDone extends _Frame {
  final Ctx ctx;
  final Term annotTerm;
  final Term body;
  final Value piDom;
  final Closure piCod;
  final Value expected;
  const _CheckLamAnnotDone(
    this.ctx,
    this.annotTerm,
    this.body,
    this.piDom,
    this.piCod,
    this.expected,
  );
}

/// After evaluating the TLam's annotation to a value: subtype-check that
/// the Pi's domain is ≤ the annotation (contravariant). On success,
/// descend into the body.
///
/// This is the cumulativity-aware check that v1 (strict conv) skipped.
/// Without it, a lambda with annotation `Type 0` would incorrectly
/// check against `(Type 2 -> ...)`, the caller would pass a Type-2
/// value, but the body assumes the bound variable has type Type 0.
final class _CheckLamAnnotV extends _Frame {
  final Ctx ctx;
  final Term body;
  final Value piDom;
  final Closure piCod;
  final Value expected;
  const _CheckLamAnnotV(
    this.ctx,
    this.body,
    this.piDom,
    this.piCod,
    this.expected,
  );
}

/// C-consuming frame: after the subtype(piDom, annotV) check, if OK,
/// descend into the lambda's body. Otherwise propagate the mismatch
/// as a TypeMismatch error.
final class _CheckLamAnnotSubtype extends _Frame {
  final Ctx ctx;
  final Term body;
  final Value piDom;
  final Closure piCod;
  final Value annotV;
  final Value expected;
  const _CheckLamAnnotSubtype(
    this.ctx,
    this.body,
    this.piDom,
    this.piCod,
    this.annotV,
    this.expected,
  );
}

/// After opening the Pi's codomain via apply: descend into the body with
/// the extended ctx, checking it against the opened codomain. On success
/// yield the original [expected] (check-success sentinel).
final class _CheckLamOpenedCod extends _Frame {
  final Ctx bodyCtx;
  final Term body;
  final Value expected;
  const _CheckLamOpenedCod(this.bodyCtx, this.body, this.expected);
}

/// After an inferred type has been produced during the fallback of
/// [_Check]: schedule a [_Conv] against the expected type. Stash [got]
/// to include in a potential mismatch error.
final class _CheckFallbackGotType extends _Frame {
  final int level;
  final Value expected;
  const _CheckFallbackGotType(this.level, this.expected);
}

/// C-consuming frame. After the conv check in [_Check]'s fallback: if
/// Ok, yield [expected]; otherwise throw [TypeMismatch] with [got] and
/// [expected] and the inner conv mismatch.
///
/// [level] is the Ctx level at which the fallback ran; threaded into
/// the TypeMismatch so the renderer can seed its outer-binder scope
/// correctly (SPEC §6.2 tier 1, prevents `?-N` negative-index
/// placeholders in rendered errors).
final class _CheckFallbackConvResult extends _Frame {
  final Value got;
  final Value expected;
  final int level;
  const _CheckFallbackConvResult(this.got, this.expected, this.level);
}

/// Replace the delivered value with [expected] and yield.
///
/// When a nested `_Check` finishes, its success yield is its own
/// `expected`. But the outer caller of the current `_Check` wants the
/// outer `expected` as the check-success sentinel. This frame forces
/// the substitution.
final class _CheckSuccessYield extends _Frame {
  final Value expected;
  const _CheckSuccessYield(this.expected);
}

// --- match check frames ---

/// After evaluating an explicit motive in infer mode, re-dispatch as
/// a check of the match against the motive value. `value` on entry is
/// the motiveV; the check's success yields that same motiveV which
/// is what the caller's infer chain expects.
final class _InferMatchAfterMotive extends _Frame {
  final Ctx ctx;
  final TMatch matchTerm;
  const _InferMatchAfterMotive(this.ctx, this.matchTerm);
}

/// After inferring the scrutinee's type (yielded as `value`), dispatch
/// to arm-by-arm checking.
final class _CheckMatchScrutineeType extends _Frame {
  final Ctx ctx;
  final TMatch matchTerm;
  final Value expected;
  const _CheckMatchScrutineeType({
    required this.ctx,
    required this.matchTerm,
    required this.expected,
  });
}

/// Fires after a match arm has been checked. Advance to the next arm
/// or succeed. `value` is the check-success sentinel from the arm.
final class _CheckMatchArm extends _Frame {
  final Ctx ctx;
  final TMatch matchTerm;
  final DataDecl dataDecl;

  /// The evaluated param values from the scrutinee's inferred type.
  final List<Value> paramsV;

  /// The evaluated index values from the scrutinee's inferred type
  /// (threaded so the next-arm step can apply first-order refinement
  /// against the ctor's resultIndices).
  final List<Value> indicesV;

  /// The index of the arm we just checked.
  final int armIndex;
  final Value expected;
  const _CheckMatchArm({
    required this.ctx,
    required this.matchTerm,
    required this.dataDecl,
    required this.paramsV,
    required this.indicesV,
    required this.armIndex,
    required this.expected,
  });
}

/// After inferring the scrutinee's type for a null-motive match, decide
/// whether the result type can be inferred from the arms.
///
/// Null-motive inference is admitted only for a non-indexed data type
/// with at least one arm. Indexed scrutinees and empty matches still
/// require an explicit `returning`.
final class _InferMatchNullScrutineeType extends _Frame {
  final Ctx ctx;
  final TMatch matchTerm;
  const _InferMatchNullScrutineeType(this.ctx, this.matchTerm);
}

/// After inferring the first arm's body type, check the remaining arms
/// against it and yield it as the match's type.
///
/// The first arm's type is a value in the first arm's binder-extended
/// context. It is usable for the remaining arms only when it does not
/// mention the arm binders; a dependent first arm still needs an
/// explicit `returning`.
final class _InferMatchFirstArmType extends _Frame {
  final Ctx ctx;
  final TMatch matchTerm;
  final DataDecl dataDecl;
  final List<Value> paramsV;
  final List<Value> indicesV;
  final int nBinders;
  const _InferMatchFirstArmType({
    required this.ctx,
    required this.matchTerm,
    required this.dataDecl,
    required this.paramsV,
    required this.indicesV,
    required this.nBinders,
  });
}

// --- Quotient inference frames ---

/// After inferring a [TQuot]'s carrier type, check it's a sort and eval the carrier.
final class _InferQuotHaveCarrierType extends _Frame {
  final Ctx ctx;
  final Term carrier;
  final Term relation;
  final Term sort;
  const _InferQuotHaveCarrierType(
    this.ctx,
    this.carrier,
    this.relation,
    this.sort,
  );
}

/// After evaluating a [TQuot]'s carrier, quote it and check the relation.
final class _InferQuotHaveCarrierV extends _Frame {
  final Ctx ctx;
  final Term relation;
  final Term sort;
  final _Sort carrierSort;
  const _InferQuotHaveCarrierV(
    this.ctx,
    this.relation,
    this.sort,
    this.carrierSort,
  );
}

/// After quoting the carrier (term arrived in _YieldT), build expected rel type and check.
final class _InferQuotAfterCarrierQuote extends _Frame {
  final Ctx ctx;
  final Term relation;
  final Term sort;
  final _Sort carrierSort;
  final Value carrier;
  const _InferQuotAfterCarrierQuote(
    this.ctx,
    this.relation,
    this.sort,
    this.carrierSort,
    this.carrier,
  );
}

/// After checking relation, yield the result sort.
final class _InferQuotAfterRelationCheck extends _Frame {
  final _Sort carrierSort;
  const _InferQuotAfterRelationCheck(this.carrierSort);
}

// --- Term-consuming frames (fired when current step is [_YieldT]) ---

/// After a Pi's domain is quoted, open the codomain closure (by evaluating
/// the body in env extended with a fresh neutral at [level]) and quote the
/// result at [level]+1. The newly-quoted domain is carried into [_QPiBuild]
/// on the stack before eval is invoked.
final class _QPiCod extends _Frame {
  final Closure codomain;
  final int level;
  final String? nameHint;
  final Icit icit;
  const _QPiCod(this.codomain, this.level, this.nameHint, this.icit);
}

/// After a Pi's codomain has been quoted, combine with the saved [domain]
/// into a [TPi].
final class _QPiBuild extends _Frame {
  final Term domain;
  final String? nameHint;
  final Icit icit;
  const _QPiBuild(this.domain, this.nameHint, this.icit);
}

/// Fast-path build for quoting a Pi whose codomain closure was marked
/// `bodyIsNormal` and level-aligned. Skip the open/eval/quote round-trip
/// on the codomain and reuse [codomainTerm] directly after the domain
/// has been quoted.
final class _QPiBuildNormal extends _Frame {
  final Term codomainTerm;
  final String? nameHint;
  final Icit icit;
  const _QPiBuildNormal(this.codomainTerm, this.nameHint, this.icit);
}

/// After quoting a [VMatch]'s scrutinee, schedule motive quoting;
/// `value` on entry = scrutineeT. If [motiveV] is null, skip motive
/// quoting and emit a `TMatch` with null motive directly.
final class _QMatchAfterScrutinee extends _Frame {
  final Value? motiveV;
  final List<TMatchCase> caseTerms;
  final int level;
  const _QMatchAfterScrutinee(this.motiveV, this.caseTerms, this.level);
}

/// After quoting a [VMatch]'s motive, assemble the final `TMatch`.
/// `value` on entry = motiveT; the scrutineeT is carried via the
/// [scrutineeT] field.
final class _QMatchBuild extends _Frame {
  final Term scrutineeT;
  final List<TMatchCase> caseTerms;
  const _QMatchBuild(this.scrutineeT, this.caseTerms);
}

/// After a [VQuot]'s carrier is quoted, quote the relation.
final class _QQuotRelation extends _Frame {
  final Value relation;
  final int level;
  final Term sortTerm;
  const _QQuotRelation(this.relation, this.level, this.sortTerm);
}

/// After a [VQuot]'s relation is quoted, combine into a [TQuot].
final class _QQuotBuild extends _Frame {
  final Term carrier;
  final Term sortTerm;
  const _QQuotBuild(this.carrier, this.sortTerm);
}

/// After a [VQuotMk]'s arg is quoted, produce [TQuotMk].
final class _QQuotMk extends _Frame {
  final Term sortTerm;
  const _QQuotMk(this.sortTerm);
}

/// After a [VQuotLift]'s function is quoted, quote the compatibility proof.
final class _QQuotLiftProof extends _Frame {
  final Value proof;
  final int level;
  const _QQuotLiftProof(this.proof, this.level);
}

/// After a [VQuotLift]'s proof is quoted, produce [TQuotLift].
final class _QQuotLiftBuild extends _Frame {
  final Term fn;
  const _QQuotLiftBuild(this.fn);
}

/// After a [VQuotSound]'s left injection is quoted, quote the right one.
final class _QQuotSoundRhs extends _Frame {
  final Value rhs;
  final Value proof;
  final int level;
  const _QQuotSoundRhs(this.rhs, this.proof, this.level);
}

/// After a [VQuotSound]'s right injection is quoted, quote the proof.
final class _QQuotSoundProof extends _Frame {
  final Term lhs;
  final Value proof;
  final int level;
  const _QQuotSoundProof(this.lhs, this.proof, this.level);
}

/// After a [VQuotSound]'s proof is quoted, produce [TQuotSound].
final class _QQuotSoundBuild extends _Frame {
  final Term lhs;
  final Term rhs;
  const _QQuotSoundBuild(this.lhs, this.rhs);
}

/// After a [VQuotInd]'s motive is quoted, quote the injection proof.
final class _QQuotIndProof extends _Frame {
  final Value proof;
  final int level;
  const _QQuotIndProof(this.proof, this.level);
}

/// After a [VQuotInd]'s proof is quoted, produce [TQuotInd].
final class _QQuotIndBuild extends _Frame {
  final Term motive;
  const _QQuotIndBuild(this.motive);
}

/// Stack-safe recursor ι-reduction. A naive ι-reduction for `VRec ...
/// canonical-scrutinee` would compute recursive IHs eagerly via inlined
/// `apply(VRec(head), subArg)` calls. Each subArg could itself reduce to
/// another VConstr whose ι-reduction fires more inlined applies, one
/// Dart frame per structural level. Deep succ-towers or list-fold
/// scrutinees would blow the stack at ~2k depth.
///
/// Driver-native redesign: split ι-reduction into two stages.
///
/// Stage 1: IH computation. Walk `ctorDecl.args`; for each
/// recursive-occurrence arg, schedule `_Apply(VRec(head), subArg)`
/// as a driver step, then accumulate the result into the `ihs` list
/// via [_RecCollectIH]. Non-recursive args go directly into
/// [methodArgs].
///
/// Stage 2: method application. Once all IHs are in hand, drive
/// the sequential application of `method` to
/// `[methodArgs..., ihs...]` via the existing [_ApplyChain] frame
/// (bounded by method arity).
final class _RecCollectIH extends _Frame {
  final Value method;
  final DataDecl dataDecl;
  final CtorDecl ctorDecl;
  final List<Value> headSpine;
  final List<Value> scrutArgs;
  final int paramCount;
  final int subArgIndex;
  final List<Value> methodArgs;
  final List<Value> ihs;

  /// The block the ctor belongs to, or null for a single-data VRec.
  final List<DataDecl>? block;

  /// Motive-sort overrides parallel to [block], for rebuilding the
  /// block head in a Pi-chain IH lambda.
  final List<Term?>? motiveSorts;

  /// The member index of the current recursive sub-argument, or null
  /// for a single-data VRec. The sibling head for this IH is
  /// `VMutualRec(block, memberIndex, ...)`.
  final int? memberIndex;

  /// Shared outer parameters for the shared shape, or the eliminated
  /// member's parameters for the per-member shape. Null for a VRec.
  final List<Value>? blockParams;

  /// The motive values in block order, or null for a single-data VRec.
  final List<Value>? blockMotives;

  /// The method values in block order, or null for a single-data VRec.
  final List<Value>? blockMethods;

  /// Concatenated block level arguments used when rebuilding a per-member
  /// sibling head in a Pi-chain IH.
  final List<Level>? blockLevels;

  const _RecCollectIH({
    required this.method,
    required this.dataDecl,
    required this.ctorDecl,
    required this.headSpine,
    required this.scrutArgs,
    required this.paramCount,
    required this.subArgIndex,
    required this.methodArgs,
    required this.ihs,
    this.block,
    this.motiveSorts,
    this.memberIndex,
    this.blockParams,
    this.blockMotives,
    this.blockMethods,
    this.blockLevels,
  });
}

/// Stack-safe VMatch-arm body evaluation.
///
/// `value` on entry is the evaluated body of arm [armIndex]. Schedule
/// quoting the body at the arm's extended depth (level + nBinders);
/// after that yields a Term, [_QMatchArmAfterQuote] accumulates it
/// into [builtArms] and advances to the next arm (or finishes).
///
/// Arm iteration is driver-native (through frames) rather than a Dart
/// for-loop so host-stack depth stays constant: an arm body may itself
/// be a VMatch over a recursive top-level reference, and a Dart-loop
/// quote would recurse once per nested-match layer.
final class _QMatchArmAfterEval extends _Frame {
  final Value sv;
  final Value? mv;
  final List<VMatchCase> cases;
  final Env env;
  final int level;
  final List<TMatchCase> builtArms;
  final int armIndex;
  const _QMatchArmAfterEval({
    required this.sv,
    required this.mv,
    required this.cases,
    required this.env,
    required this.level,
    required this.builtArms,
    required this.armIndex,
  });
}

/// `value` on entry is the quoted body Term
/// for arm [armIndex]. Accumulate into [builtArms], advance to arm
/// [armIndex] + 1 (or finish by quoting scrutinee + motive).
final class _QMatchArmAfterQuote extends _Frame {
  final Value sv;
  final Value? mv;
  final List<VMatchCase> cases;
  final Env env;
  final int level;
  final List<TMatchCase> builtArms;
  final int armIndex;
  const _QMatchArmAfterQuote({
    required this.sv,
    required this.mv,
    required this.cases,
    required this.env,
    required this.level,
    required this.builtArms,
    required this.armIndex,
  });
}

/// Like [_QPiCod], but for a [VLam]'s body.
final class _QLamBody extends _Frame {
  final Closure body;
  final int level;
  final String? nameHint;
  final Icit icit;
  const _QLamBody(this.body, this.level, this.nameHint, this.icit);
}

/// Like [_QPiBuild], but for a [VLam].
final class _QLamBuild extends _Frame {
  final Term domain;
  final String? nameHint;
  final Icit icit;
  const _QLamBuild(this.domain, this.nameHint, this.icit);
}

/// After the head of a neutral spine is quoted (or an outer app term is
/// produced), quote the next argument [arg] at [level].
final class _QAppArg extends _Frame {
  final Value arg;
  final int level;
  const _QAppArg(this.arg, this.level);
}

/// After an argument term has been produced, combine with saved [fn]
/// into a [TApp].
final class _QAppBuild extends _Frame {
  final Term fn;
  const _QAppBuild(this.fn);
}

// ===========================================================================
// Public API.
// ===========================================================================

/// Evaluate [term] in [env] to a [Value].
Value eval(Term term, Env env) =>
    _drive(_Eval(term, env), <_Frame>[], env.dataDecls, metas: env.metas)
        as Value;

/// Force a [VDelayed] β-redex by running one β-step: eval the
/// closure body in the closure's captured env extended with the
/// deferred arg. The result may still contain further `VDelayed`
/// nodes at deeper positions, callers force on demand.
///
/// Lazy-motive forcing, in the manner of weak-head normalisation:
/// `_Conv` forces at the head before structural compare; `_Apply`
/// forces before extending the spine; `_Quote` forces to reify.
Value _forceDelayed(VDelayed v) =>
    _drive(
          _Eval(v.closure.body, v.closure.env.extend(v.arg)),
          <_Frame>[],
          v.closure.env.dataDecls,
        )
        as Value;

/// Evaluates a delayed constructor argument in [env].
///
/// The delayed term is forced on a later drive, so it keeps the top-binding
/// view of the drive that built the constructor value. The view is passed
/// explicitly because a closure's captured environment can hold only the
/// bindings that existed when the closure was built.
Value _evalDelayed(
  Term term,
  Env env,
  Map<String, TopBindingEntry>? topBindings,
) =>
    _drive(
          _Eval(term, env),
          <_Frame>[],
          env.dataDecls,
          topBindings: topBindings,
        )
        as Value;

/// True iff [term] mentions any `TMeta(_)`. Used as the heuristic
/// discriminator for lazy β: a [VLam] whose body contains
/// unsolved-ish metavariables should stay stuck as [VDelayed] when
/// applied to a non-variable value, because β would substitute the
/// arg into meta spines and can degrade pattern-fragment shape.
///
/// A VLam whose body has no metas (e.g. the user's `plus`, `append`,
/// or `cong`'s `f`) β-reduces normally, the discriminator doesn't
/// affect ordinary evaluation.
///
/// The walk itself lives in `meta.dart`; the elaborator uses the same
/// predicate to detect an inferred type that still holds an unsolved
/// metavariable.
bool _termContainsMeta(Term t) => termContainsMeta(t);

/// If [t] is `TApp*(TMeta(id), a1, …, an)`,
/// return `(id, [a1, …, an])` with args in leftmost-first order.
/// Otherwise return null.
///
/// Used by shift-at-crossing walkers to detect a `TMeta σ` subterm
/// whose spine must be re-anchored to the meta's declaration-site
/// scope.
(int, List<Term>)? _termHeadTMetaAndSpine(Term t) {
  final args = <Term>[];
  var cur = t;
  while (cur is TApp) {
    args.add(cur.arg);
    cur = cur.fn;
  }
  if (cur is! TMeta) return null;
  return (cur.id, args.reversed.toList());
}

/// Apply [fn] to [arg]. β-reduces if [fn] is a [VLam], extends the spine
/// if [fn] is a [VNeutral]. A non-function head is a kernel invariant
/// violation (ill-typed term reached evaluation).
///
/// [dataDecls] is threaded into the driver when the caller has an
/// inductive registry. The VFun unfold path supplies it so a projection
/// inside a recursive function's body can resolve the record's fields.
Value apply(Value fn, Value arg, [List<DataDecl>? dataDecls]) =>
    _drive(_Apply(fn, arg), <_Frame>[], dataDecls) as Value;

/// Reify [value] to a [Term] at context depth [level].
Term quote(int level, Value value, {MetaContext? metas}) =>
    _drive(_Quote(value, level), <_Frame>[], null, metas: metas) as Term;

/// Reify [value] at [level] with [dataDecls] threaded into the driver so a
/// projection on a constructor value resolves during quoting.
Term quoteWithDataDecls(
  int level,
  Value value,
  List<DataDecl> dataDecls, {
  MetaContext? metas,
}) => _drive(_Quote(value, level), <_Frame>[], dataDecls, metas: metas) as Term;

/// Reify [value] at [level] with a [metas] context threaded into the
/// driver, so `quote(VMatch)`'s arm-body substitution takes the
/// meta-spine-aware path. Exposed for the scope-faithfulness harness
/// (`test/vmatch_roundtrip_test.dart`), which must exercise the
/// `metas != null` branch in isolation.
Term quoteWithMetas(int level, Value value, MetaContext metas) =>
    _drive(_Quote(value, level), <_Frame>[], null, metas: metas) as Term;

/// Force [v] when its head is a solved metavariable, substituting the
/// solution at its declaration site and re-applying the spine.
///
/// The elaborator's instance search uses this to see the head of a class
/// argument that argument checking already solved: the codomain closure
/// captured the argument as a metavariable neutral, and the solution
/// lives in [metas].
Value forceMetaHead(
  Value v,
  MetaContext metas, [
  Map<String, TopBindingEntry>? topBindings,
]) => _forceMetaHead(v, metas, topBindings);

/// Compute the normal form of [term] in the empty environment.
///
/// Single-loop: the driver evaluates then quotes without any intermediate
/// Dart frame. The pre-loaded [_QuoteAt] frame transitions from the final
/// evaluation value into quote mode at level 0.
Term nf(Term term) {
  final stack = <_Frame>[const _QuoteAt(0)];
  return _drive(_Eval(term, const ENil()), stack, null) as Term;
}

/// Definitional equality of [a] and [b] at context depth [level].
///
/// Implements SPEC §4.3: α, β, and η, strict on universe levels. Does not
/// compare [VLam] domain annotations. Returns [ConvOk] on success or a
/// [ConvMismatch] pointing at the innermost diverging pair.
///
/// [dataDecls], when supplied, enables SPEC §8.2 definitional proof
/// irrelevance: at conv-mismatch sites, the driver consults the
/// registry to check whether both values have Prop-sorted types;
/// if so, the conversion is admitted. Omitting the registry (the
/// default for low-level callers and most tests) keeps conv purely
/// structural.
///
/// [metas], when supplied, enables pattern unification:
/// a `VNeutral(NMeta(id) spine)` on either side triggers a Miller-
/// pattern solve attempt (occurs check + scope check + commit).
/// Omitting the meta-context keeps conv meta-agnostic (metas are
/// treated as opaque neutrals, distinct from one another).
ConvResult conv(
  int level,
  Value a,
  Value b, {
  List<DataDecl>? dataDecls,
  MetaContext? metas,
  Map<String, TopBindingEntry>? topBindings,
  DoxaSpan? span,
}) =>
    _drive(
          _Conv(a, b, level),
          <_Frame>[],
          dataDecls,
          metas: metas,
          topBindings: topBindings,
          span: span ?? metas?.activeSpan,
        )
        as ConvResult;

/// Cumulativity-aware comparison: succeeds when [got] is a *subtype* of
/// [expected] at depth [level] (`Type n ≤ Type m` for `n ≤ m`, Pi
/// codomain covariant / domain contravariant; identical to [conv]
/// everywhere else). This is the relation check mode uses: an inferred
/// type need only be a subtype of the expected type, not strictly equal.
ConvResult subtype(
  int level,
  Value got,
  Value expected, {
  List<DataDecl>? dataDecls,
  MetaContext? metas,
  Map<String, TopBindingEntry>? topBindings,
  DoxaSpan? span,
}) =>
    _drive(
          _Subtype(got, expected, level),
          <_Frame>[],
          dataDecls,
          metas: metas,
          topBindings: topBindings,
          span: span ?? metas?.activeSpan,
        )
        as ConvResult;

/// Infer the type of [term] in [ctx]. Throws [DoxaCheckError] on failure.
Value infer(Ctx ctx, Term term) =>
    _drive(
          _Infer(ctx, term),
          <_Frame>[],
          ctx.dataDecls,
          metas: ctx.metas,
          topBindings: ctx.env.topBindings,
          span: ctx.metas?.activeSpan,
        )
        as Value;

/// Check that [term] has type [expected] in [ctx]. Returns [expected] on
/// success (a sentinel; callers that don't need the result discard it). Throws
/// [DoxaCheckError] on mismatch.
Value check(Ctx ctx, Term term, Value expected) =>
    _drive(
          _Check(ctx, term, expected),
          <_Frame>[],
          ctx.dataDecls,
          metas: ctx.metas,
          topBindings: ctx.env.topBindings,
          span: ctx.metas?.activeSpan,
        )
        as Value;

// ===========================================================================
// Driver.
// ===========================================================================

/// The single dispatch loop. Returns either a [Value] or a [Term]
/// depending on which kind of yield matches the empty stack.
///
/// All semantic recursion in the kernel flows through this loop: [_Eval],
/// [_Apply], and [_Quote] steps push frames and transform into further
/// steps; yields pop frames and transform accordingly. The Dart call stack
/// never grows beyond the constant depth of this one function.
Object _drive(
  _Step start,
  List<_Frame> stack,
  List<DataDecl>? dataDecls, {
  MetaContext? metas,
  Map<String, TopBindingEntry>? topBindings,
  DoxaSpan? span,
}) {
  var step = start;
  var stepCount = 0;
  const maxSteps = 10000000;
  while (true) {
    if (++stepCount > maxSteps) {
      throw StateError(
        '_drive exceeded $maxSteps steps. Last step: ${step.runtimeType}',
      );
    }
    switch (step) {
      // -----------------------------------------------------------------
      // _Eval: evaluate a term in an environment.
      // -----------------------------------------------------------------
      case _Eval(:final term, :final env):
        switch (term) {
          case TType(:final level):
            step = _YieldV(VType(_materializeLevel(level, metas)));

          case TUnknown():
            step = const _YieldV(VUnknown());

          case TProp():
            step = const _YieldV(VProp());

          case TSProp():
            step = const _YieldV(VSProp());

          case TBound(:final index):
            step = _YieldV(env.lookup(index));

          case TFree(:final name):
            throw StateError(
              'eval reached TFree($name): kernel invariant violated '
              '(open term in evaluator).',
            );

          case TApp(:final fn, :final arg):
            // Schedule "evaluate arg then apply" and continue by
            // evaluating the function.
            stack.add(_EvalArg(arg, env));
            step = _Eval(fn, env);

          case TLam(:final domain, :final body, :final name, :final icit):
            // Schedule VLam construction and evaluate the domain.
            stack.add(_BuildLam(env, body, name, icit));
            step = _Eval(domain, env);

          case TPi(:final domain, :final codomain, :final name, :final icit):
            stack.add(_BuildPi(env, codomain, name, icit));
            step = _Eval(domain, env);

          case TLet(
            bound: final boundTerm,
            body: final bodyTerm,
            :final isRec,
            :final name,
            recDecreasingArg: final decreasingArg,
            recArity: final arity,
          ):
            // Eval the bound expression; the resulting value gets
            // extended into the env when `_EvalLetBody` fires, and the
            // body is evaluated under the new env. Domain and name
            // hint are not needed at eval time, they're for the
            // checker (domain) and diagnostics (name).
            stack.add(
              _EvalLetBody(
                env,
                bodyTerm,
                isRec: isRec,
                name: name,
                decreasingArg: decreasingArg,
                arity: arity,
              ),
            );
            step = _Eval(boundTerm, env);

          case TData(name: final n, args: final dataArgs, :final levels):
            final resolvedLevels = [
              for (final l in levels) _materializeLevel(l, metas),
            ];
            if (dataArgs.isEmpty) {
              step = _YieldV(VData(n, const <Value>[], levels: resolvedLevels));
            } else {
              // Seed an index-based accumulator; the frame's handler
              // mutates `collected` in place and advances `nextIndex`.
              stack.add(
                _BuildData(n, <Value>[], dataArgs, 1, env, resolvedLevels),
              );
              step = _Eval(dataArgs[0], env);
            }

          case TConstr(
            dataName: final dn,
            ctorName: final cn,
            args: final ctorArgs,
            :final levels,
          ):
            final resolvedLevels = [
              for (final l in levels) _materializeLevel(l, metas),
            ];
            if (ctorArgs.isEmpty) {
              step = _YieldV(
                VConstr(dn, cn, const <Value>[], levels: resolvedLevels),
              );
            } else {
              final data = env.lookupData(dn);
              final ctor = data == null ? null : env.lookupCtor(dn, cn);
              final collected = <Value>[];
              final next = _delayProofArguments(
                env,
                data,
                ctor,
                ctorArgs,
                collected,
                0,
                topBindings,
              );
              if (next == ctorArgs.length) {
                step = _YieldV(
                  VConstr(dn, cn, collected, levels: resolvedLevels),
                );
              } else {
                stack.add(
                  _BuildConstr(
                    dn,
                    cn,
                    collected,
                    ctorArgs,
                    next + 1,
                    env,
                    data,
                    ctor,
                    topBindings,
                    resolvedLevels,
                  ),
                );
                step = _Eval(ctorArgs[next], env);
              }
            }

          case TRec(:final dataName, :final levels):
            // Look up the DataDecl via the env's registry. TRec only
            // appears as the RHS of mechanically-generated recursor
            // bindings (see _elabData in elab.dart), so a missing
            // registration is a kernel invariant violation rather than
            // a user error.
            final decl = env.lookupData(dataName);
            if (decl == null) {
              throw StateError(
                'eval reached TRec($dataName) with no matching DataDecl '
                'in env.dataDecls. Kernel invariant violation: TRec is '
                'only emitted by _elabData for a registered data type.',
              );
            }
            step = _YieldV(
              VRec(
                decl,
                const <Value>[],
                levels: [for (final l in levels) _materializeLevel(l, metas)],
              ),
            );

          case TMutualRec(
            :final members,
            :final member,
            :final motiveSorts,
            :final branches,
            :final levels,
          ):
            // Resolve every block member through the env's registry.
            // Like TRec, the term is only emitted by the elaborator (a
            // later increment) and a missing registration is a kernel
            // invariant violation, not a user error.
            final block = <DataDecl>[];
            for (final name in members) {
              final decl = env.lookupData(name);
              if (decl == null) {
                throw StateError(
                  'eval reached TMutualRec(${members.join(", ")}, '
                  '$member) with no DataDecl for $name in '
                  'env.dataDecls. Kernel invariant violation: TMutualRec '
                  'is only emitted for registered block members.',
                );
              }
              block.add(decl);
            }
            _checkMutualRecBranches('eval', members, member, branches, block);
            final memberIndex = members.indexOf(member);
            if (memberIndex < 0) {
              throw StateError(
                'eval reached TMutualRec for eliminated member $member, '
                'which is not in members ${members.join(", ")}. Kernel '
                'invariant violation.',
              );
            }
            step = _YieldV(
              VMutualRec(
                block,
                memberIndex,
                motiveSorts,
                const <Value>[],
                levels: [for (final l in levels) _materializeLevel(l, metas)],
              ),
            );

          case TTop(:final name, :final levels):
            // Prefer the _drive-level threaded topBindings over the
            // closure-captured env map. Stored
            // VLam closures (built during `TopEnv.toCtx`'s incremental
            // build) carry an env with only the topBindings in scope
            // at build time. When such a closure is later applied
            // inside a real conv/check/infer driven with a fuller
            // topBindings map, resolving TTop via the _drive param
            // finds the complete registry. Env.topBindings remains a
            // safe fallback for drive invocations that omit the map.
            final entry =
                (topBindings != null ? topBindings[name] : null) ??
                env.lookupTop(name);
            if (entry == null) {
              throw StateError(
                'eval reached TTop($name) with no matching entry in '
                'env.topBindings. Kernel invariant violation: the '
                'elaborator only emits TTop for registered top-level '
                'names.',
              );
            }
            // An opaque binding never unfolds: yield a neutral keyed
            // on the name. Checked before the VFun guard so opaque
            // recursive funs also stay stuck.
            final resolvedLevels = [
              for (final l in levels) _materializeLevel(l, metas),
            ];
            if (entry.isOpaque) {
              step = _YieldV(VNeutral(NTop(name, levels: resolvedLevels)));
              break;
            }
            Value instantiatedValue = entry.value;
            if (entry.levelParamCount > 0 && entry.declaredTerm != null) {
              final term = substituteLevelParams(
                entry.declaredTerm!,
                resolvedLevels,
              );
              final instEnv = ENil.withRegistries(
                dataDecls: env.dataDecls,
                topBindings: topBindings ?? env.topBindings,
                metas: metas,
              );
              instantiatedValue = eval(term, instEnv);
            }
            // A structurally-recursive `fun` yields a guarded VFun
            // (empty spine) instead of its raw VLam, so
            // it stays stuck until its decreasing argument is canonical
            // (CIC fix-reduction). Stubs (VNeutral(NTop)) during a
            // group's own check keep their stub value, guarding only
            // applies once the real VLam is installed.
            final dec = entry.recDecreasingArg;
            if (dec != null && instantiatedValue is! VNeutral) {
              step = _YieldV(
                VFun(
                  name,
                  instantiatedValue,
                  dec,
                  entry.recArity!,
                  const <Value>[],
                  levels: resolvedLevels,
                ),
              );
            } else {
              step = _YieldV(instantiatedValue);
            }

          case TMeta(:final id):
            // Yield a stuck metavariable neutral. Unfolding
            // of solved metas happens in the elaborator / unifier
            // layer via an explicit `force` walk (matches Kovács's
            // elaboration-zoo pattern). Keeping eval meta-agnostic
            // preserves the driver's separation: eval is purely
            // structural; meta-context manipulation sits above it.
            step = _YieldV(VNeutral(NMeta(id)));

          case TMatch(:final scrutinee, :final motive, :final cases):
            // Evaluate scrutinee first; then the motive (needed both
            // for stuck-match convertibility and for future type-
            // driven reductions); then dispatch.
            stack.add(_MatchAfterScrutinee(motive, cases, env));
            step = _Eval(scrutinee, env);

          case TQuot(:final carrier, :final relation, :final sort):
            stack.add(_EvalQuot(relation, env, _quotSortValue(sort, metas)));
            step = _Eval(carrier, env);

          case TQuotMk(:final arg, :final sort):
            stack.add(_EvalQuotMk(_quotSortValue(sort, metas)));
            step = _Eval(arg, env);

          case TQuotLift(:final fn, :final proof):
            stack.add(_EvalQuotLift(proof, env));
            step = _Eval(fn, env);

          case TQuotSound(:final lhs, :final rhs, :final proof):
            stack.add(_EvalQuotSound(rhs, proof, env));
            step = _Eval(lhs, env);

          case TQuotInd(:final motive, :final proof):
            stack.add(_EvalQuotInd(proof, env));
            step = _Eval(motive, env);

          case TProj(:final expr, :final fieldName):
            stack.add(_EvalProj(fieldName));
            step = _Eval(expr, env);
        }

      // -----------------------------------------------------------------
      // _Conv: compare two values for definitional equality.
      //
      // Follows SPEC §4.3. VLam domain annotations are NOT compared.
      // η is eager on both sides: whenever one side is VLam and the other
      // is not, we apply both to a fresh neutral and compare the bodies
      // for neutrals this just extends the spine, for VLam this β-reduces.
      // -----------------------------------------------------------------
      case _Conv(:final a, :final b, :final level):
        // Force solved metas at the head before any structural
        // dispatch. If the meta-context is populated and
        // a side is a meta-headed neutral whose meta is already
        // solved, unfold it (apply the solution to the spine) and
        // restart conv. Matches Kovács's `force` pattern, keeps
        // structural cases below unaware of meta machinery.
        if (metas != null) {
          final forcedA = _forceMetaHead(a, metas, topBindings);
          final forcedB = _forceMetaHead(b, metas, topBindings);
          if (!identical(forcedA, a) || !identical(forcedB, b)) {
            step = _Conv(forcedA, forcedB, level);
            break;
          }
        }
        // Lazy-motive: if both sides are VDelayed sharing
        // the SAME closure identity, compare arg pointwise without
        // forcing. This is the structural path that preserves
        // pattern-fragment meta spines inside the closure body
        // the whole reason VDelayed exists.
        //
        // If only one side is VDelayed, force it and retry (the
        // other side may be an eager-β form that equals the
        // delayed-β result). If both are VDelayed with different
        // closures, force both, they represent distinct β-redex
        // shapes whose meanings only coincide post-reduction.
        if (a is VDelayed && b is VDelayed && identical(a.closure, b.closure)) {
          step = _Conv(a.arg, b.arg, level);
          break;
        }
        if (a is VDelayed) {
          final forcedA = _forceDelayed(a);
          step = _Conv(forcedA, b, level);
          break;
        }
        if (b is VDelayed) {
          final forcedB = _forceDelayed(b);
          step = _Conv(a, forcedB, level);
          break;
        }
        if (a is VLazy) {
          step = _Conv(a.force(), b, level);
          break;
        }
        if (b is VLazy) {
          step = _Conv(a, b.force(), level);
          break;
        }
        // Guarded recursive funs (VFun). A stuck VFun represents
        // `name` applied to a spine whose decreasing
        // argument is not yet canonical (so it cannot ι-reduce). Two
        // such funs are definitionally equal iff they are the SAME
        // function applied to pointwise-convertible spines, exactly
        // VRec's discipline. They never need forcing: a VFun whose
        // decreasing arg is canonical already unfolded at `apply`
        // time, so any VFun reaching conv is genuinely stuck. A VFun
        // vs a non-VFun is a head mismatch (the proof, not conv,
        // bridges propositional-but-not-definitional equalities).
        if (a is VFun && b is VFun) {
          if (a.name != b.name || a.spine.length != b.spine.length) {
            step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
            break;
          }
          final levelCheck = _levelListsConvert(
            a.levels,
            b.levels,
            metas,
            span,
          );
          if (levelCheck is ConvMismatch) {
            step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
            break;
          }
          if (a.spine.isEmpty) {
            step = _YieldC(levelCheck);
            break;
          }
          // Compare spines pointwise even when the level comparison is
          // postponed: argument conversion can solve term metas and must
          // not be skipped. The postponed obligation is merged after the
          // spine chain succeeds.
          if (levelCheck is ConvPostponed) {
            stack.add(_ConvMergePending(levelCheck));
          }
          for (var i = a.spine.length - 1; i >= 1; i--) {
            stack.add(_ConvThen(_Conv(a.spine[i], b.spine[i], level)));
          }
          step = _Conv(a.spine[0], b.spine[0], level);
          break;
        }
        // VFun vs non-VFun is NOT special-cased here: it falls through
        // to the structural switch's `default`, which first tries
        // flex-rigid pattern unification (so a meta can solve to the
        // VFun, e.g. `?x := plus m zero` in `cong … ih`) and only then
        // reports a mismatch. Hard-mismatching here would block that
        // unification and break every proof that passes a stuck
        // recursive application as a `cong`/`trans` argument.
        // Strict proof irrelevance: any two SProp values are
        // definitionally equal regardless of their internal structure.
        // This fires before the structural switch, so SProp-to-SProp
        // comparison never descends into inner terms.
        if (a is VSProp && b is VSProp) {
          step = const _YieldC(_ok);
          break;
        }
        // Record η: if one side is a VConstr from a record type and
        // the other side is not a VConstr, η-expand by projecting all
        // fields from both sides and comparing pointwise.
        if (a is VConstr && b is! VConstr) {
          final dDecl = _lookupData(a.dataName, dataDecls);
          if (dDecl != null && _isRecordData(dDecl)) {
            final ctor = dDecl.ctors.first;
            final paramCount = dDecl.params.length;
            final pending = <_Frame>[];
            for (var i = 0; i < ctor.args.length; i++) {
              pending.add(
                _ConvThen(
                  _Conv(
                    a.args[paramCount + i],
                    VNeutral(NProj(b, ctor.args[i].name ?? '')),
                    level,
                  ),
                ),
              );
            }
            for (final f in pending.reversed) {
              stack.add(f);
            }
            step = const _YieldC(_ok);
            break;
          }
        }
        if (b is VConstr && a is! VConstr) {
          final dDecl = _lookupData(b.dataName, dataDecls);
          if (dDecl != null && _isRecordData(dDecl)) {
            final ctor = dDecl.ctors.first;
            final paramCount = dDecl.params.length;
            final pending = <_Frame>[];
            for (var i = 0; i < ctor.args.length; i++) {
              pending.add(
                _ConvThen(
                  _Conv(
                    VNeutral(NProj(a, ctor.args[i].name ?? '')),
                    b.args[paramCount + i],
                    level,
                  ),
                ),
              );
            }
            for (final f in pending.reversed) {
              stack.add(f);
            }
            step = const _YieldC(_ok);
            break;
          }
        }
        switch ((a, b)) {
          // VType × VType: strict on levels.
          case (VType(level: final la), VType(level: final lb)):
            final ra = _materializeLevel(la, metas);
            final rb = _materializeLevel(lb, metas);
            final pending = _maybePostponeLevel(
              ra,
              rb,
              LevelConstraintRelation.eq,
              metas,
              span,
            );
            if (pending != null) {
              step = _YieldC(pending);
            } else {
              final resolvedA = _materializeLevel(la, metas);
              final resolvedB = _materializeLevel(lb, metas);
              step = _YieldC(
                _levelEq(resolvedA, resolvedB)
                    ? _ok
                    : _mismatchOrIrrelevance(a, b, dataDecls),
              );
            }

          // VUnknown × VUnknown: the only conversion the unknown
          // marker admits. It is not a sort, not a Pi, not a data
          // type: against anything real it stays stuck below.
          case (VUnknown(), VUnknown()):
            step = const _YieldC(_ok);

          // VUnknown × anything real (and symmetrically): never
          // coerced. The marker names the absence of a type, so
          // claiming it equal to a real type would be a guess.
          case (VUnknown(), _):
          case (_, VUnknown()):
            step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));

          // Prop × Prop: α-convertible.
          case (VProp(), VProp()):
            step = const _YieldC(_ok);

          // SProp × SProp: strict irrelevance.
          case (VSProp(), VSProp()):
            step = const _YieldC(_ok);

          // VType × VProp/VProp × VType: distinct sorts, strict
          // equality rejects them (no cumulativity across sort
          // identity; see SPEC §8.2, Prop and Type are separate, not a
          // subtype chain).
          case (VType(), VProp()):
          case (VProp(), VType()):
            step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));

          // VSProp × {VType, VProp}: distinct sorts.
          case (VSProp(), VType()):
          case (VType(), VSProp()):
          case (VSProp(), VProp()):
          case (VProp(), VSProp()):
            step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));

          // VPi × VPi: domains first, then opened codomains at level+1.
          case (
            VPi(domain: final d1, codomain: final c1),
            VPi(domain: final d2, codomain: final c2),
          ):
            // Compare domains; if OK, open both codomains at level+1 and
            // compare those. We wrap each Pi's codomain closure as a VLam
            // because _Apply expects a function-shaped head (VLam or
            // VNeutral); the "domain" field of the VLam wrapper is unused
            // by _Apply, only the closure is consulted.
            stack.add(_ConvThenOpen(VLam(d1, c1), VLam(d2, c2), level));
            step = _Conv(d1, d2, level);

          // VLam × VLam: apply both to a fresh neutral at level, compare
          // bodies at level+1. Both sides β-reduce.
          //
          // VLam × VNeutral (and symmetric): η rule. Apply both to a
          // fresh neutral; the VLam side β-reduces, the VNeutral side
          // just extends its spine. If they agree after that, η holds.
          //
          // VLam × {VType, VPi}: structural mismatch, a function value
          // can never convert with a non-function value. This has to be
          // checked explicitly because _Apply on a non-function throws.
          // η: either side is a VLam. The other side must be
          // something that can be applied, another VLam, a VNeutral,
          // a stuck VRec, or a stuck VMatch. In every case, apply
          // both sides to a fresh neutral and compare the results.
          // The comparison reduces β on the VLam side and extends
          // the spine on the stuck side; if the two shapes
          // coincidentally match (e.g. `(x: T) => stuckThing x` vs
          // `stuckThing`), η lets them convert.
          //
          // Non-applicable values on the other side, VType, VProp,
          // VPi, VData, VConstr, are a structural mismatch and fail
          // the `(VLam(), _)` / `(_, VLam())` fallthrough below.
          case (VLam(), VLam()):
          case (VLam(), VNeutral()):
          case (VNeutral(), VLam()):
          case (VLam(), VRec()):
          case (VRec(), VLam()):
          case (VLam(), VMutualRec()):
          case (VMutualRec(), VLam()):
          case (VLam(), VMatch()):
          case (VMatch(), VLam()):
            final fresh = VNeutral(NVar(level));
            stack.add(_ConvPairLeft(b, fresh, level + 1));
            step = _Apply(a, fresh);

          case (VLam(), _):
          case (_, VLam()):
            step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));

          // VNeutral × VNeutral: compare heads and spines.
          case (VNeutral(neutral: final n1), VNeutral(neutral: final n2)):
            // Walk both spines outward collecting args. If lengths or
            // heads differ, immediate mismatch. Otherwise schedule a
            // chain of _ConvThen frames for the args, then dispatch on
            // the head shapes (NVar × NVar or NStuck × NStuck).
            final args1 = <Value>[];
            final args2 = <Value>[];
            var h1 = n1;
            var h2 = n2;
            while (h1 is NApp) {
              args1.add(h1.arg);
              h1 = h1.fn;
            }
            while (h2 is NApp) {
              args2.add(h2.arg);
              h2 = h2.fn;
            }
            // Pattern unification: if exactly one head is a
            // meta (and the meta-context is populated), try to solve
            // the flex-rigid case against the other neutral. Both-
            // metas (flex-flex) falls to the block right after.
            if (metas != null && (h1 is NMeta) != (h2 is NMeta)) {
              final r = _tryUnify(
                a,
                b,
                level,
                metas,
                dataDecls: dataDecls,
                topBindings: topBindings,
                span: span,
              );
              if (r != null) {
                step = _YieldC(r);
                break;
              }
              step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
              break;
            }
            // Flex-flex: both heads metas. Solved metas are
            // handled by the force-at-top step; here both metas are
            // unsolved.
            //
            //   * Same meta id → general aligned projection solution,
            //     then constant approximation when no aligned variable
            //     remains, then pointwise spine compare as before.
            //   * Different meta ids → general Miller / Abel-Pientka
            //     intersection (see `_tryFlexFlexIntersect`).
            if (metas != null && h1 is NMeta && h2 is NMeta) {
              if (h1.id == h2.id) {
                if (args1.length != args2.length) {
                  step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
                  break;
                }
                var allIdentical = true;
                for (var i = 0; i < args1.length; i++) {
                  if (!identical(args1[i], args2[i])) {
                    allIdentical = false;
                    break;
                  }
                }
                if (allIdentical) {
                  step = const _YieldC(_ok);
                  break;
                }
                final sameResult = _trySameMetaFlexFlex(
                  h1.id,
                  args1,
                  args2,
                  level,
                  metas,
                  dataDecls: dataDecls,
                  topBindings: topBindings,
                  span: span,
                );
                if (sameResult != null) {
                  step = _YieldC(sameResult);
                  break;
                }
                // No aligned projection: constant approximation is the
                // empty-shared fallback.
                final approxResult = _tryConstApproxAtSameMeta(
                  h1.id,
                  args1,
                  args2,
                  level,
                  metas,
                  dataDecls: dataDecls,
                  topBindings: topBindings,
                  span: span,
                );
                if (approxResult != null) {
                  step = _YieldC(approxResult);
                  break;
                }
                for (var i = 0; i < args1.length; i++) {
                  stack.add(_ConvThen(_Conv(args1[i], args2[i], level)));
                }
                step = const _YieldC(_ok);
                break;
              }
              final r = _tryFlexFlexIntersect(
                h1.id,
                args1,
                h2.id,
                args2,
                level,
                metas,
                dataDecls: dataDecls,
                topBindings: topBindings,
                span: span,
              );
              if (r != null) {
                step = _YieldC(r);
                break;
              }
              step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
              break;
            }
            if (args1.length != args2.length) {
              step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
            } else {
              // Compare heads. Valid head shapes:
              //   * NVar (local free variable at level)
              //   * NStuck (stuck Value, e.g. VMatch)
              //   * NTop (top-level-binding stub during its own check)
              //   * NMeta (unsolved metavariable, caught above as
              //     flex-flex if both sides are metas; here only if
              //     exactly one is, in which case the outer
              //     `(VNeutral, _)` flex-rigid arm would have caught
              //     it already if metas != null. This path is taken
              //     when metas == null, treat NMeta like NTop:
              //     same-id + same-spine-length → ok, else mismatch.)
              // Mismatched shapes are ConvMismatch.
              switch ((h1, h2)) {
                case (NVar(level: final l1), NVar(level: final l2)):
                  if (l1 != l2) {
                    step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
                  } else {
                    // Schedule arg pair comparisons. args1/args2 are
                    // in outermost-first order (last-applied first);
                    // we want to compare leftmost-first, i.e., the
                    // last element of the list first. Push frames in
                    // reverse so they pop in the right order.
                    for (var i = 0; i < args1.length; i++) {
                      stack.add(_ConvThen(_Conv(args1[i], args2[i], level)));
                    }
                    step = const _YieldC(_ok);
                  }
                case (NStuck(value: final v1), NStuck(value: final v2)):
                  // Compare the wrapped stuck values first; then
                  // arg pairs. If the heads diverge the spine's args
                  // are irrelevant.
                  for (var i = 0; i < args1.length; i++) {
                    stack.add(_ConvThen(_Conv(args1[i], args2[i], level)));
                  }
                  step = _Conv(v1, v2, level);
                case (
                  NTop(name: final tn1, levels: final tl1),
                  NTop(name: final tn2, levels: final tl2),
                ):
                  // Two top-level stubs converge iff they name the
                  // same top binding with convertible level arguments,
                  // and their spines match pointwise.
                  if (tn1 != tn2) {
                    step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
                  } else {
                    final levelCheck = _levelListsConvert(
                      tl1,
                      tl2,
                      metas,
                      span,
                    );
                    if (levelCheck is ConvMismatch) {
                      step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
                    } else if (args1.isEmpty) {
                      step = _YieldC(levelCheck);
                    } else {
                      if (levelCheck is ConvPostponed) {
                        stack.add(_ConvMergePending(levelCheck));
                      }
                      for (var i = args1.length - 1; i >= 0; i--) {
                        stack.add(_ConvThen(_Conv(args1[i], args2[i], level)));
                      }
                      step = const _YieldC(_ok);
                    }
                  }
                case (NMeta(id: final mn1), NMeta(id: final mn2)):
                  // metas == null path only. Treat as opaque: same
                  // id + equal spines → ok; else mismatch.
                  if (mn1 != mn2) {
                    step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
                  } else {
                    for (var i = 0; i < args1.length; i++) {
                      stack.add(_ConvThen(_Conv(args1[i], args2[i], level)));
                    }
                    step = const _YieldC(_ok);
                  }
                case (
                  NProj(expr: final e1, fieldName: final f1),
                  NProj(expr: final e2, fieldName: final f2),
                ):
                  if (f1 != f2) {
                    step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
                  } else {
                    for (var i = 0; i < args1.length; i++) {
                      stack.add(_ConvThen(_Conv(args1[i], args2[i], level)));
                    }
                    step = _Conv(e1, e2, level);
                  }
                case (NApp(), _):
                case (_, NApp()):
                  // Loop above walked past all NApps; reaching one
                  // here would mean the invariant was violated.
                  throw StateError('neutral spine head is NApp, unreachable');
                default:
                  // Any other head-shape mismatch: NVar × NStuck,
                  // NVar × NTop, NStuck × NTop, etc.
                  step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
              }
            }

          // VData × VData: same inductive name + pointwise-convertible
          // args.
          case (
            VData(name: final n1, args: final a1, levels: final l1),
            VData(name: final n2, args: final a2, levels: final l2),
          ):
            if (n1 != n2 || a1.length != a2.length) {
              step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
            } else {
              final levelCheck = _levelListsConvert(l1, l2, metas, span);
              if (levelCheck is ConvMismatch) {
                step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
              } else if (a1.isEmpty) {
                step = _YieldC(levelCheck);
              } else {
                // Compare arguments even when the level check is
                // postponed, and merge the obligation after they succeed.
                if (levelCheck is ConvPostponed) {
                  stack.add(_ConvMergePending(levelCheck));
                }
                // Push arg-pair conv frames in reverse so they pop in
                // forward order, same pattern as the VNeutral spine.
                for (var i = a1.length - 1; i >= 1; i--) {
                  stack.add(_ConvThen(_Conv(a1[i], a2[i], level)));
                }
                step = _Conv(a1[0], a2[0], level);
              }
            }

          // VConstr × VConstr: same data+ctor name + pointwise args.
          case (
            VConstr(
              dataName: final dn1,
              ctorName: final cn1,
              args: final a1,
              levels: final l1,
            ),
            VConstr(
              dataName: final dn2,
              ctorName: final cn2,
              args: final a2,
              levels: final l2,
            ),
          ):
            if (dn1 != dn2 || cn1 != cn2 || a1.length != a2.length) {
              step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
            } else if (_levelListsConvert(l1, l2, metas, span)
                case final levelCheck) {
              if (levelCheck is ConvMismatch) {
                step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
              } else if (a1.isEmpty) {
                step = _YieldC(levelCheck);
              } else {
                // Proof-sorted argument positions are equal by definitional
                // proof irrelevance and need no comparison. The telescope
                // lookup is additive: when the registry, the data
                // declaration, the constructor, or the argument count is
                // unavailable, every position is compared as before.
                List<bool>? irrelevant;
                if (dataDecls != null) {
                  final dDecl = _lookupData(dn1, dataDecls);
                  final ctorDecl =
                      dDecl == null ? null : _lookupCtor(dDecl, cn1);
                  if (dDecl != null && ctorDecl != null) {
                    irrelevant = _constrArgIrrelevance(
                      dDecl,
                      ctorDecl,
                      a1,
                      dataDecls,
                      topBindings,
                    );
                  }
                }
                var compared = false;
                if (levelCheck is ConvPostponed) {
                  stack.add(_ConvMergePending(levelCheck));
                }
                for (var i = a1.length - 1; i >= 0; i--) {
                  if (irrelevant == null || !irrelevant[i]) {
                    stack.add(_ConvThen(_Conv(a1[i], a2[i], level)));
                    compared = true;
                  }
                }
                step = compared ? const _YieldC(_ok) : _YieldC(levelCheck);
              }
            }

          // VRec × VRec: same data decl (by identity, recursor bindings
          // are registered once per data type) + pointwise-convertible
          // spine. Two stuck recursors compare equal iff they're applied
          // to convertible spines of the same length.
          case (
            VRec(dataDecl: final d1, spine: final s1, levels: final l1),
            VRec(dataDecl: final d2, spine: final s2, levels: final l2),
          ):
            if (!identical(d1, d2) || s1.length != s2.length) {
              step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
            } else {
              final levelCheck = _levelListsConvert(l1, l2, metas, span);
              if (levelCheck is ConvMismatch) {
                step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
              } else if (s1.isEmpty) {
                step = _YieldC(levelCheck);
              } else {
                if (levelCheck is ConvPostponed) {
                  stack.add(_ConvMergePending(levelCheck));
                }
                for (var i = s1.length - 1; i >= 1; i--) {
                  stack.add(_ConvThen(_Conv(s1[i], s2[i], level)));
                }
                step = _Conv(s1[0], s2[0], level);
              }
            }

          // VMutualRec × VMutualRec: same block (member lists identical
          // by DataDecl identity), same eliminated member index, and
          // pointwise-convertible spines. The block head never converts
          // with a per-member VRec, which the cases above and below
          // leave as a mismatch.
          case (
            VMutualRec(
              block: final b1,
              memberIndex: final m1,
              spine: final s1,
              levels: final l1,
            ),
            VMutualRec(
              block: final b2,
              memberIndex: final m2,
              spine: final s2,
              levels: final l2,
            ),
          ):
            var sameBlock = b1.length == b2.length && m1 == m2;
            if (sameBlock) {
              for (var i = 0; i < b1.length; i++) {
                if (!identical(b1[i], b2[i])) {
                  sameBlock = false;
                  break;
                }
              }
            }
            if (!sameBlock || s1.length != s2.length) {
              step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
            } else {
              final levelCheck = _levelListsConvert(l1, l2, metas, span);
              if (levelCheck is ConvMismatch) {
                step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
              } else if (s1.isEmpty) {
                step = _YieldC(levelCheck);
              } else {
                if (levelCheck is ConvPostponed) {
                  stack.add(_ConvMergePending(levelCheck));
                }
                for (var i = s1.length - 1; i >= 1; i--) {
                  stack.add(_ConvThen(_Conv(s1[i], s2[i], level)));
                }
                step = _Conv(s1[0], s2[0], level);
              }
            }

          // VMatch × VMatch: stuck matches compare by scrutinee +
          // motive + structural case-by-case equality. The case
          // comparison is syntactic on the body Term (alpha-equivalent
          // via de Bruijn): since two stuck matches from identical
          // elaboration runs share the exact same case bodies, this
          // suffices in the common case. More aggressive case-body
          // conversion
          // (evaluating each body under fresh neutrals and comparing
          // at higher level) could be added later if real programs
          // surface the need.
          case (
            VMatch(
              scrutinee: final sv1,
              motive: final mv1,
              cases: final c1,
              env: final env1,
            ),
            VMatch(
              scrutinee: final sv2,
              motive: final mv2,
              cases: final c2,
              env: final env2,
            ),
          ):
            if (c1.length != c2.length) {
              step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
            } else {
              // Structural case comparison. For each arm pair we
              // require matching ctor name + binder count, then
              // compare arm body Terms through a layered check:
              //
              //   1. Term.== on the bodies after `inlineSolvedMetas`.
              //      Covers identical elaboration paths (the deep-
              //      nested-VMatch stack-stress case lands here) plus
              //      the case where both sides carry the same
              //      solved-meta references, after inlining, both
              //      sides substitute the same solution terms.
              //
              //   2. Env-relative normalization through
              //      `_substArmBody` at the outer conv level. Two
              //      VMatches of the same source match with
              //      diverged envs (one β-reduced, one still
              //      parameterized by a lambda at a different
              //      depth) resolve each free TBound through their
              //      env into the same outer scope, Term.== on the
              //      normalized forms then matches.
              //
              //   3. Semantic fallback: evaluate each arm body
              //      under a fresh-NVar extension of its forced env
              //      and drop into the public `conv`. This lets
              //      flex-rigid pattern unification and flex-flex
              //      intersection fire on meta-headed sub-positions
              //      that tiers 1 and 2 can only compare
              //      syntactically. Handles proofs where `append xs
              //      (nil A)`-shape compositions produce VMatches
              //      whose arm bodies are structurally distinct but
              //      semantically equivalent up to pattern-fragment
              //      unification.
              //
              // Stack safety. Tier 1 is O(source term size) per
              // arm with no eval, satisfying the deep-nested-VMatch
              // stack-safety requirement (identical arm bodies from
              // the same
              // source TMatch remain identical `Term`s by
              // elaborator discipline). Tiers 2 and 3 only fire
              // when tier 1 fails; their eval + nested conv calls
              // run as fresh `_drive` loops, which never grow the
              // Dart stack beyond the driver's constant depth.
              //
              // Meta-headed entries in the captured envs are
              // handled uniformly: `_forceEnvMetas` unfolds solved
              // metas at env-entry heads; unsolved ones propagate
              // as `VNeutral(NMeta)` values that `_substArmBody`
              // quotes into faithful `TMeta … TApp` chains in the
              // normalized term, and that the tier-3 nested conv
              // can then try to solve via pattern unification.
              final forcedEnv1 =
                  metas == null ? env1 : _forceEnvMetas(env1, metas);
              final forcedEnv2 =
                  metas == null ? env2 : _forceEnvMetas(env2, metas);
              var casesOk = true;
              ConvPostponed? deferred;
              for (var i = 0; i < c1.length; i++) {
                final x = c1[i];
                final y = c2[i];
                if (x.ctorName != y.ctorName || x.nBinders != y.nBinders) {
                  casesOk = false;
                  break;
                }
                // Tier 1 fast path: identical body terms are equal
                // when the captured environment entries the body
                // reads hold the same values on both sides, after
                // inlining solved BARE metas via the shared
                // meta-context, so two bodies that differ only by
                // "meta not yet unfolded on one side but solved
                // identically in both contexts" still catch the fast
                // path without paying for `_substArmBody`.
                //
                // The environment check is required for soundness: the
                // arm body is a term whose free indices resolve in the
                // captured environment, so equal bodies under
                // environments with different entries denote different
                // values. A closed body reads no entries and keeps the
                // fast path. Entries that are convertible rather than
                // identical fall through to the env-substituting tiers.
                //
                // Use `inlineSolvedBareMetas`, NOT
                // `inlineSolvedMetas`. The tier-1 inline at a
                // VMatch arm-body crossing must PRESERVE
                // `TApp*(TMeta, σ)` subterms intact so
                // `_substArmBody`'s `walkSpineArg` can
                // interpret σ's TBound indices scope-correctly
                // against the captured env. Eager flattening of
                // `TApp*(TMeta, σ)` into `TApp*(solution, σ)`
                // displaces σ's indices to emission scope but the
                // enclosing term continues to cross scope
                // boundaries in nested VMatch walks, the
                // solution body's λ-binders get β-applied to σ
                // args that no longer reference the right outer
                // NVars.
                final xBody =
                    metas == null
                        ? x.body
                        : inlineSolvedBareMetas(x.body, metas);
                final yBody =
                    metas == null
                        ? y.body
                        : inlineSolvedBareMetas(y.body, metas);
                if (xBody == yBody &&
                    _sameCapturedEntries(xBody, x.nBinders, env1, env2)) {
                  continue;
                }

                // Tier 2 & 3 both need env-relative substitution:
                // each side's captured forced env is the only
                // source of truth for the arm body's free-index
                // resolution. `_substArmBody` walks the term,
                // replacing each free outer-scope TBound with the
                // quoted form of its env entry. Meta-headed env
                // entries quote to faithful `TMeta … TApp` chains,
                // not garbage, so this is safe regardless of
                // whether the env carries unsolved metas.
                final nx = _substArmBody(
                  xBody,
                  env: forcedEnv1,
                  level: level,
                  nBinders: x.nBinders,
                  metas: metas,
                );
                final ny = _substArmBody(
                  yBody,
                  env: forcedEnv2,
                  level: level,
                  nBinders: y.nBinders,
                  metas: metas,
                );
                // Tier 2: Term.== on the normalized forms.
                if (nx == ny) continue;

                // Tier 3: evaluate each arm body under its own
                // captured forced env (extended with fresh NVars
                // for the arm-local binders), then drop into
                // public conv so flex-flex intersection and
                // flex-rigid pattern unification can fire at
                // meta-headed sub-positions.
                //
                // Each side eval'ing under its OWN captured env
                // preserves the VMatch-captured outer-scope
                // references at the levels they were originally
                // captured, meta applications inside arm bodies
                // carry TBound spines indexed relative to the
                // allocation-time scope, and re-interpreting them
                // under the CAPTURED env produces the correct
                // binder-level references. A shared-env variant
                // that substituted outer TBounds first (via
                // `_substArmBody`) mis-interprets meta-app spines
                // whose indices were already bound to specific
                // arm-frame interpretations.
                //
                // Prefer the outer conv's threaded topBindings
                // over whatever snapshot the captured env carries,
                // a VMatch built during an incremental
                // `TopEnv.toCtx` walk retains the pre-binding
                // registry; the outer conv sees the complete one
                // (TTop eval routes through the same threaded map).
                //
                // Tier-3 env reconciliation:
                //
                // `_substArmBody` produced `nx`/`ny` terms where
                // outer-scope TBounds are in LEVEL-relative
                // coordinates (the formula uses `level + depth`
                // as the quote scope) and arm-local TBounds
                // 0..nBinders-1 are preserved. To eval these
                // consistently across both sides we use a
                // common env: outer slots resolve via identity
                // on `level` (so TBound(level-1-k) → NVar(k)),
                // and arm-local slots extend with fresh NVars
                // at the outer conv level.
                //
                // Both sides must use `nx`/`ny` (already env-
                // substituted) under this shared identity env, NOT
                // their raw captured envs: each side can reach the
                // stuck VMatch by a different reduction path (motive
                // β-substitution vs direct user expression), so two
                // same-depth captured envs may hold different entries
                // and resolve the same TBound to different NVars.
                // `_substArmBody` already emits outer-scope TBounds at
                // arm scope: a reference to `NVar(l)` becomes
                // `TBound(level + nBinders - 1 - l)`, which lies in
                // `[nBinders, level + nBinders)`, while arm-local
                // TBounds `0..nBinders-1` are preserved. Evaluating
                // nx/ny under a plain identity env of depth `armLevel`
                // therefore resolves every free TBound correctly.
                // Shifting the outer indices again would push them one
                // past the end of that env.
                final armLevel = level + x.nBinders;
                final armIdentityEnv = _armIdentityEnv(
                  level: level,
                  nBinders: x.nBinders,
                  topBindings: topBindings,
                  dataDecls: dataDecls,
                );
                final v1 = eval(nx, armIdentityEnv);
                final v2 = eval(ny, armIdentityEnv);
                final armConv = conv(
                  armLevel,
                  v1,
                  v2,
                  dataDecls: dataDecls,
                  metas: metas,
                  topBindings: topBindings,
                  span: span,
                );
                if (armConv is ConvMismatch) {
                  casesOk = false;
                  break;
                }
                if (armConv is ConvPostponed) {
                  deferred =
                      deferred == null
                          ? armConv
                          : ConvPostponed(deferred.constraintId);
                }
              }
              if (!casesOk) {
                step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
              } else {
                // Motives: null matches null (both implicit from
                // check context); explicit × explicit must convert;
                // null × explicit is a mismatch (one claimed a
                // specific return-type family, the other deferred).
                // Always compare scrutinee and motive even when an arm
                // comparison was postponed: a later mismatch must
                // dominate. The deferred obligation is yielded only after
                // every component succeeds.
                if (mv1 == null && mv2 == null) {
                  if (deferred != null) {
                    stack.add(_ConvMergePending(deferred));
                  }
                  step = _Conv(sv1, sv2, level);
                } else if (mv1 == null || mv2 == null) {
                  step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
                } else {
                  if (deferred != null) {
                    stack.add(_ConvMergePending(deferred));
                  }
                  stack.add(_ConvThen(_Conv(mv1, mv2, level)));
                  step = _Conv(sv1, sv2, level);
                }
              }
            }

          // VQuot × VQuot: compare carriers, relations, then sorts.
          case (
            VQuot(carrier: final c1, relation: final r1, sort: final s1),
            VQuot(carrier: final c2, relation: final r2, sort: final s2),
          ):
            stack.add(_ConvThen(_Conv(s1, s2, level)));
            stack.add(_ConvThen(_Conv(r1, r2, level)));
            step = _Conv(c1, c2, level);

          // VQuotMk × VQuotMk: the stored sort decides. Prop-sorted
          // injections convert by proof irrelevance and SProp-sorted
          // injections by strict irrelevance; Type-sorted injections
          // compare their levels and then their arguments. Distinct
          // Type-sorted elements stay distinct until `Quot.sound`.
          case (
            VQuotMk(arg: final a1, sort: final s1),
            VQuotMk(arg: final a2, sort: final s2),
          ):
            final sort1 = _materializeSortValue(s1, metas);
            final sort2 = _materializeSortValue(s2, metas);
            if (sort1 is VProp && sort2 is VProp) {
              step = const _YieldC(_ok);
            } else if (sort1 is VSProp && sort2 is VSProp) {
              step = const _YieldC(_ok);
            } else if (sort1 is VType && sort2 is VType) {
              final levelCheck = _levelListsConvert(
                [sort1.level],
                [sort2.level],
                metas,
                span,
              );
              if (levelCheck is ConvMismatch) {
                step = _YieldC(ConvMismatch(a, b));
              } else {
                if (levelCheck is ConvPostponed) {
                  stack.add(_ConvMergePending(levelCheck));
                }
                step = _Conv(a1, a2, level);
              }
            } else {
              step = _YieldC(ConvMismatch(a, b));
            }

          // VQuotLift × VQuotLift: compare the function and the proof
          // pointwise. The proofs are propositional, so proof irrelevance
          // settles them; the functions decide the comparison.
          case (
            VQuotLift(fn: final f1, proof: final p1),
            VQuotLift(fn: final f2, proof: final p2),
          ):
            stack.add(_ConvThen(_Conv(p1, p2, level)));
            step = _Conv(f1, f2, level);

          // VQuotInd × VQuotInd: compare the motive and the injection
          // proof. The motive family decides the elimination; the proof
          // lives in a proposition, so proof irrelevance can settle it.
          case (
            VQuotInd(motive: final m1, proof: final p1),
            VQuotInd(motive: final m2, proof: final p2),
          ):
            stack.add(_ConvThen(_Conv(p1, p2, level)));
            step = _Conv(m1, m2, level);

          // Any other shape combination: try flex-rigid
          // pattern unification first (if one side is a meta-headed
          // neutral and the other is rigid), then fall back to the
          // mismatch/irrelevance path.
          default:
            if (metas != null) {
              final r = _tryUnify(
                a,
                b,
                level,
                metas,
                dataDecls: dataDecls,
                topBindings: topBindings,
                span: span,
              );
              if (r != null) {
                step = _YieldC(r);
                break;
              }
            }
            step = _YieldC(_mismatchOrIrrelevance(a, b, dataDecls));
        }

      // -----------------------------------------------------------------
      // _Subtype: cumulativity-aware comparison.
      //
      // Subtype differs from conv only at universes and Pi; everywhere
      // else it delegates to conv. See SPEC §8.3.
      // -----------------------------------------------------------------
      case _Subtype(:final got, :final expected, :final level):
        switch ((got, expected)) {
          // Type n ≤ Type m  iff  n ≤ m.
          case (VType(level: final lg), VType(level: final le)):
            final rl = _materializeLevel(lg, metas);
            final re = _materializeLevel(le, metas);
            final pending = _maybePostponeLevel(
              rl,
              re,
              LevelConstraintRelation.leq,
              metas,
              span,
            );
            if (pending != null) {
              step = _YieldC(pending);
            } else {
              final resolvedGot = _materializeLevel(lg, metas);
              final resolvedExpected = _materializeLevel(le, metas);
              step = _YieldC(
                _levelGte(resolvedExpected, resolvedGot)
                    ? _ok
                    : ConvMismatch(got, expected),
              );
            }

          // Prop ≤ Prop.
          case (VProp(), VProp()):
            step = const _YieldC(_ok);

          // SProp ≤ SProp.
          case (VSProp(), VSProp()):
            step = const _YieldC(_ok);

          // SProp ≤ Prop (SProp eliminates into Prop).
          case (VSProp(), VProp()):
            step = const _YieldC(_ok);

          // Pi ≤ Pi: contravariant domain, covariant codomain.
          case (
            VPi(domain: final dg, codomain: final cg),
            VPi(domain: final de, codomain: final ce),
          ):
            // Contravariant: subtype(expected's domain, got's domain).
            // On success, open both and subtype covariantly via
            // _ConvThenOpen's asSubtype path.
            stack.add(
              _ConvThenOpen(VLam(dg, cg), VLam(de, ce), level, asSubtype: true),
            );
            step = _Subtype(de, dg, level);

          // Everything else: fall back to strict equality. That
          // includes VUnknown, which therefore converts only with
          // itself: `_Conv` owns the unknown's conversion rule.
          default:
            step = _Conv(got, expected, level);
        }

      // -----------------------------------------------------------------
      // _Infer: bidirectional type inference.
      // -----------------------------------------------------------------
      case _Infer(:final ctx, :final term):
        switch (term) {
          case TType(:final level):
            final resolved = _materializeLevel(level, metas);
            step = _YieldV(VType(_normalizeLevel(LSucc(resolved))));

          case TUnknown():
            throw const UnknownTypeReached('infer');

          case TProp():
            // Prop : Type 1 (SPEC §8.2).
            step = const _YieldV(_vType1);

          case TSProp():
            // SProp : Type 1 (same cumulativity as Prop).
            step = const _YieldV(_vType1);

          case TBound(:final index):
            step = _YieldV(ctx.lookupType(index));

          case TFree(:final name):
            throw UnexpectedFree(name);

          case TPi(:final domain, :final codomain):
            stack.add(_InferPiHaveDomType(ctx, domain, codomain));
            step = _Infer(ctx, domain);

          case TApp(:final fn, :final arg):
            stack.add(_InferAppHaveFnType(ctx, arg));
            step = _Infer(ctx, fn);

          case TLam(:final domain, :final body, :final name):
            stack.add(_InferLamHaveDomType(ctx, domain, body, name));
            step = _Infer(ctx, domain);

          case TLet(:final domain, :final bound, :final body, :final name):
            stack.add(_LetHaveDomType(ctx, domain, bound, body, name, null));
            step = _Infer(ctx, domain);

          case TData(:final name, :final args, :final levels):
            // Look up the inductive declaration in the ctx's registry
            // (populated by TopEnv.toCtx()).
            final decl = ctx.lookupData(name);
            if (decl == null) throw UnknownDataOrCtor(name);
            final resolvedLevels = [
              for (final l in levels) _materializeLevel(l, metas),
            ];
            final expected = decl.params.length + decl.indices.length;
            if (args.length != expected) {
              throw InductiveArityMismatch(
                dataName: name,
                gotArity: args.length,
                expectedArity: expected,
              );
            }
            if (args.isEmpty) {
              // Nullary data type: its type is just the target sort,
              // evaluated under the empty telescope env (the sort can't
              // depend on parameters or indices since there are none).
              step = _Eval(
                substituteLevelParams(decl.sort, resolvedLevels),
                _teleEnvFor(ctx),
              );
            } else {
              // Schedule check of args[0] against the first telescope
              // entry's type, then the AfterCheck frame drives the rest.
              final teleEnv = _teleEnvFor(ctx);
              final firstExpected = eval(
                substituteLevelParams(
                  _indexTelescope(decl, null, 0).type,
                  resolvedLevels,
                ),
                teleEnv,
              );
              stack.add(
                _InferIndAfterCheck(
                  dataDecl: decl,
                  ctorDecl: null,
                  ctx: ctx,
                  args: args,
                  index: 0,
                  teleEnv: teleEnv,
                  levels: resolvedLevels,
                ),
              );
              step = _Check(ctx, args[0], firstExpected);
            }

          case TConstr(
            :final dataName,
            :final ctorName,
            :final args,
            :final levels,
          ):
            final dataDecl = ctx.lookupData(dataName);
            if (dataDecl == null) throw UnknownDataOrCtor(dataName);
            final ctorDecl = ctx.lookupCtor(dataName, ctorName);
            if (ctorDecl == null) {
              throw UnknownDataOrCtor(dataName, ctorName);
            }
            final resolvedLevels = [
              for (final l in levels) _materializeLevel(l, metas),
            ];
            final expected = dataDecl.params.length + ctorDecl.args.length;
            if (args.length != expected) {
              throw InductiveArityMismatch(
                dataName: dataName,
                ctorName: ctorName,
                gotArity: args.length,
                expectedArity: expected,
              );
            }
            if (args.isEmpty) {
              // Nullary constructor. Result is
              // VData(dataName, <evaluated resultIndices>). The
              // telescope is empty, but the registry still has to be
              // present for an index expression headed by a top-level
              // binding.
              final indexEnv = _teleEnvFor(ctx);
              final resultIndexVals = <Value>[
                for (final t in ctorDecl.resultIndices)
                  eval(substituteLevelParams(t, resolvedLevels), indexEnv),
              ];
              step = _YieldV(
                VData(dataName, resultIndexVals, levels: resolvedLevels),
              );
            } else {
              final teleEnv = _teleEnvFor(ctx);
              final firstExpected = eval(
                substituteLevelParams(
                  _indexTelescope(dataDecl, ctorDecl, 0).type,
                  resolvedLevels,
                ),
                teleEnv,
              );
              stack.add(
                _InferIndAfterCheck(
                  dataDecl: dataDecl,
                  ctorDecl: ctorDecl,
                  ctx: ctx,
                  args: args,
                  index: 0,
                  teleEnv: teleEnv,
                  levels: resolvedLevels,
                ),
              );
              step = _Check(ctx, args[0], firstExpected);
            }

          case TRec(:final dataName, :final motiveSort, :final levels):
            // The recursor's type is mechanically derived from the
            // DataDecl. Look up the decl and synthesize its type term;
            // evaluate that term under the ctx's env to return its
            // VPi-chain value. motiveSort, when non-null, selects the
            // large-elim variant (T.rect) instead of the default T.rec.
            final decl = ctx.lookupData(dataName);
            if (decl == null) throw UnknownDataOrCtor(dataName);
            final resolvedLevels = [
              for (final l in levels) _materializeLevel(l, metas),
            ];
            step = _Eval(
              substituteLevelParams(
                synthRecursorType(decl, motiveSort: motiveSort),
                resolvedLevels,
              ),
              ctx.env,
            );

          case TMutualRec(
            :final members,
            :final member,
            :final motiveSorts,
            :final branches,
            :final levels,
          ):
            // The block head's type is derived from every member's
            // DataDecl, mirroring TRec. The block is resolved in
            // declaration order; member is the eliminated member.
            final block = <DataDecl>[];
            for (final name in members) {
              final decl = ctx.lookupData(name);
              if (decl == null) throw UnknownDataOrCtor(name);
              block.add(decl);
            }
            _checkMutualRecBranches('infer', members, member, branches, block);
            final resolvedLevels = [
              for (final l in levels) _materializeLevel(l, metas),
            ];
            step = _Eval(
              substituteLevelParams(
                synthMutualRecursorType(block, member, motiveSorts),
                resolvedLevels,
              ),
              ctx.env,
            );

          case TTop(:final name, :final levels):
            // Mirror the _Eval TTop dispatch, prefer the
            // _drive-level threaded topBindings over the
            // ctx env's map. See the matching comment in _Eval above.
            final entry =
                (topBindings != null ? topBindings[name] : null) ??
                ctx.env.lookupTop(name);
            if (entry == null) {
              throw StateError(
                'infer reached TTop($name) with no matching entry in '
                'env.topBindings. Kernel invariant violation: the '
                'elaborator only emits TTop for registered top-level '
                'names.',
              );
            }
            if (entry.levelParamCount > 0 && entry.declaredType != null) {
              final resolvedLevels = [
                for (final l in levels) _materializeLevel(l, metas),
              ];
              final instEnv = ENil.withRegistries(
                dataDecls: ctx.dataDecls,
                topBindings: topBindings ?? ctx.env.topBindings,
                metas: metas,
              );
              step = _Eval(
                substituteLevelParams(entry.declaredType!, resolvedLevels),
                instEnv,
              );
            } else {
              step = _YieldV(entry.type);
            }

          case TMeta(:final id):
            // Look up the meta's declared expected type in
            // the context's meta-context. The elaborator always
            // creates a TermMetaUnsolved with a concrete expected
            // type; reaching infer without that invariant means a
            // metavariable escaped without being registered.
            final metas = ctx.metas;
            if (metas == null) {
              throw StateError(
                'infer reached TMeta($id) with no MetaContext on ctx. '
                'Kernel invariant: metas require Ctx.metas != null.',
              );
            }
            final entry = metas.lookup(id);
            switch (entry) {
              case TermMetaUnsolved(:final typeExpected):
                step = _YieldV(typeExpected);
              case TermMetaSolved(:final typeExpected):
                // Return the PRE-SOLVE expected type, not
                // a re-inference of the solution term. Pattern-unif
                // solutions can contain quoted stuck forms (e.g.
                // `TMatch(null motive)`) that are well-typed only
                // under that expected type, not standalone infer.
                // The solution is audited against this same type at
                // the declaration boundary (`checkDeclResult`'s
                // `_validateSolvedMetas`); a check here would reject
                // the legitimate stuck forms. Lean/Coq/Agda keep the
                // meta type separate from the solution for the same
                // reason.
                step = _YieldV(typeExpected);
            }

          case TMatch(:final motive, :final cases):
            // Infer mode.
            //
            // With an explicit `returning P` clause, the match's
            // inferred type is P, and the arm bodies must actually
            // check against P for the inference to be sound. So we
            // re-dispatch as a check against motiveV: that runs the
            // full arm-checking machinery and then yields motiveV as
            // the success value (which is what infer mode wants).
            //
            // Without a motive clause, a non-indexed match can still
            // infer its type from the arms: the first arm's body type
            // is the result, and the remaining arms must check against
            // it. Indexed scrutinees and empty matches still require
            // an explicit motive.
            if (motive == null) {
              if (cases.isEmpty) throw const MatchMotiveRequired();
              stack.add(_InferMatchNullScrutineeType(ctx, term));
              step = _Infer(ctx, term.scrutinee);
              break;
            }
            stack.add(_InferMatchAfterMotive(ctx, term));
            step = _Eval(motive, ctx.env);

          case TQuot(:final carrier, :final relation, :final sort):
            stack.add(_InferQuotHaveCarrierType(ctx, carrier, relation, sort));
            step = _Infer(ctx, carrier);
            break;

          // The three quotient forms are check-mode rules. `mk` needs the
          // quotient type the element is injected into, `lift` needs the
          // function type `Quot A R -> B`, and `Quot.sound` needs the two
          // injections the equation relates; none of that is recoverable
          // from the operands alone.
          case TQuotMk():
            throw const QuotMkInInferMode();

          case TQuotLift():
            throw const QuotLiftInInferMode();

          case TQuotSound():
            throw const QuotSoundInInferMode();

          case TQuotInd():
            throw const QuotIndInInferMode();

          case TProj(:final expr, :final fieldName):
            // Infer the type of expr, then extract the field's type
            // from the record's constructor.
            stack.add(_InferProjFieldType(fieldName, expr, ctx.env));
            step = _Infer(ctx, expr);
        }

      // -----------------------------------------------------------------
      // _Check: bidirectional type checking against an expected type.
      //
      // Specializes on (TLam, VPi) to descend under the binder without
      // first inferring a Pi. Falls through to infer+conv otherwise.
      // -----------------------------------------------------------------
      case _Check(:final ctx, :final term, :final expected):
        // Auto-refl. When the user writes bare
        // `refl` (no arguments) and the expected type's head is
        // Eq[A] x y with conv(A, x, y) success, synthesize
        // `TConstr("Eq", "refl", [A, x])` and re-check. The
        // elaborator resolved `refl` by name to `TConstr("Eq", "refl", [])`
        // which would otherwise fail arity. We rescue in check mode
        // where the expected type supplies A and x.
        //
        // Keyed on the literal name `"Eq"`, as Lean's elaborator
        // recognises equality by a hardcoded name. No kernel flag;
        // the prelude-declared `Eq` is recognized by name only.
        //
        // When conv(A, x, y) fails, fall through to structural check:
        // the user wrote refl for two values that aren't def. equal,
        // which the subsequent check-against-Eq will flag as a real
        // TypeMismatch.
        if (term is TConstr &&
            term.dataName == 'Eq' &&
            term.ctorName == 'refl' &&
            term.args.isEmpty &&
            expected is VData &&
            expected.name == 'Eq' &&
            expected.args.length == 3 &&
            ctx.lookupData('Eq')?.levelParams.length ==
                expected.levels.length) {
          final a = expected.args[0];
          final x = expected.args[1];
          final y = expected.args[2];
          final convResult = conv(
            ctx.level,
            x,
            y,
            dataDecls: ctx.dataDecls,
            metas: ctx.metas,
            topBindings: ctx.env.topBindings,
            span: span,
          );
          if (convResult is ConvMismatch) {
            // The two sides of the expected Eq aren't def. equal. Raise a
            // TypeMismatch directly against the two Eq arguments (x vs y)
            // so the user sees the actual divergence, not a misleading
            // arity error.
            throw TypeMismatch(x, y, convResult, level: ctx.level);
          }
          // ConvOk, or a recorded postponement: fill in the A and x
          // arguments and re-check. A pending obligation rejects at the
          // boundary instead of being reported as ConvOk here.
          final aTerm = quote(ctx.level, a);
          final xTerm = quote(ctx.level, x);
          step = _Check(
            ctx,
            TConstr('Eq', 'refl', [aTerm, xTerm], levels: expected.levels),
            expected,
          );
          break;
        }
        // Quotient forms have check-mode rules only; their infer-mode
        // entries throw. Each rule validates operands against types the
        // expected type supplies, so the dispatch lives here rather than
        // in the infer-then-conv fallback.
        if (term is TQuotMk) {
          final expectedV = forceHeadMeta(ctx, expected);
          if (expectedV is! VQuot) throw NotAQuotient(expectedV);
          final storedSort = _quotSortValue(term.sort, metas);
          if (!_sortValuesEqual(storedSort, expectedV.sort, metas)) {
            final expectedSort = _materializeSortValue(expectedV.sort, metas);
            final actualSort = _materializeSortValue(storedSort, metas);
            throw TypeMismatch(
              actualSort,
              expectedSort,
              ConvMismatch(actualSort, expectedSort),
              level: ctx.level,
            );
          }
          // The injected element inhabits the carrier.
          check(ctx, term.arg, expectedV.carrier);
          step = _YieldV(expected);
          break;
        }
        if (term is TQuotLift) {
          final expectedV = forceHeadMeta(ctx, expected);
          if (expectedV is! VPi) throw NotAFunction(expectedV);
          final quotV = expectedV.domain;
          if (quotV is! VQuot) throw NotAQuotient(quotV);
          // The result type is fixed by `lift`'s type, so a codomain that
          // reads the quotient element would be a dependent elimination.
          // The slice has no dependent elimination.
          if (mentionsEnclosingBinder(expectedV.codomain.body)) {
            throw QuotLiftNeedsConstantResult(expectedV);
          }
          final resultSort = quotLiftResultSort(ctx, quotV, expectedV.codomain);
          if (resultSort is! VType) {
            throw QuotLiftNeedsTypeResult(expectedV, resultSort);
          }
          final bodyV = eval(
            expectedV.codomain.body,
            expectedV.codomain.env.extend(VNeutral(NVar(ctx.level))),
          );
          check(ctx, term.fn, arrowType(ctx, quotV.carrier, bodyV));
          final compat = quotLiftCompatibilityType(
            ctx,
            carrier: quotV.carrier,
            relation: quotV.relation,
            fn: eval(term.fn, ctx.env),
            body: bodyV,
            resultLevel: resultSort.level,
          );
          try {
            check(ctx, term.proof, compat);
          } on TypeMismatch catch (e) {
            // The failure is the compatibility condition, not a stray
            // type error: report it as such.
            throw QuotFnNotRespectingRelation(e.got, compat);
          }
          step = _YieldV(expected);
          break;
        }
        if (term is TQuotSound) {
          final shape = quotSoundShape(
            forceHeadMeta(ctx, expected),
            metas: ctx.metas,
          );
          if (shape == null) {
            throw QuotSoundNeedsInjection(forceHeadMeta(ctx, expected));
          }
          // The term caches the two carrier elements its injections
          // wrap. They are the term's subject, so they must convert with
          // the elements the expected equation names. A mismatch would
          // let a checked term carry operands that do not belong to its
          // type, and quoting it later would reproduce the wrong
          // equation.
          final lhsV = eval(term.lhs, ctx.env);
          final rhsV = eval(term.rhs, ctx.env);
          final lhsConv = conv(
            ctx.level,
            lhsV,
            shape.lhs,
            dataDecls: ctx.dataDecls,
            metas: ctx.metas,
            topBindings: ctx.env.topBindings,
          );
          if (lhsConv is ConvMismatch) {
            throw TypeMismatch(lhsV, shape.lhs, lhsConv, level: ctx.level);
          }
          final rhsConv = conv(
            ctx.level,
            rhsV,
            shape.rhs,
            dataDecls: ctx.dataDecls,
            metas: ctx.metas,
            topBindings: ctx.env.topBindings,
          );
          if (rhsConv is ConvMismatch) {
            throw TypeMismatch(rhsV, shape.rhs, rhsConv, level: ctx.level);
          }
          // The witness must inhabit the relation on the two elements.
          check(
            ctx,
            term.proof,
            apply(
              apply(shape.quot.relation, shape.lhs),
              shape.rhs,
              ctx.dataDecls,
            ),
          );
          step = _YieldV(expected);
          break;
        }
        if (term is TQuotInd) {
          final expectedV = forceHeadMeta(ctx, expected);
          if (expectedV is! VPi) throw NotAFunction(expectedV);
          final quotV = expectedV.domain;
          if (quotV is! VQuot) throw NotAQuotient(quotV);
          // Elimination into Prop is the dependent result this eliminator
          // provides. A Type-sorted motive is the constant `lift` case.
          final resultSort = quotIndResultSort(ctx, quotV, expectedV.codomain);
          if (resultSort is! VProp) {
            throw QuotIndNeedsPropResult(expectedV, resultSort);
          }
          // The stored motive must be the family the expected type names.
          final motiveV = eval(term.motive, ctx.env);
          final expectedMotiveV = quotIndMotiveValue(
            ctx,
            quotV,
            expectedV.codomain,
          );
          final motiveConv = conv(
            ctx.level,
            motiveV,
            expectedMotiveV,
            dataDecls: ctx.dataDecls,
            metas: ctx.metas,
            topBindings: ctx.env.topBindings,
          );
          if (motiveConv is ConvMismatch) {
            throw TypeMismatch(
              motiveV,
              expectedMotiveV,
              motiveConv,
              level: ctx.level,
            );
          }
          final parts = quotIndParts(ctx, quotV, expectedV.codomain);
          check(ctx, term.proof, parts.proofType);
          step = _YieldV(expected);
          break;
        }
        if (term is TMatch) {
          // Check a match by inferring the scrutinee's type, then
          // checking each arm's body against `expected` under the
          // arm's binder-extended ctx. A match with no explicit motive
          // (`matchTerm.motive == null`) uses `expected` as the
          // constant motive. Explicit motives raise a boundary error.
          stack.add(
            _CheckMatchScrutineeType(
              ctx: ctx,
              matchTerm: term,
              expected: expected,
            ),
          );
          step = _Infer(ctx, term.scrutinee);
        } else if (term is TLam && expected is VPi) {
          // Under cumulativity, the annotation on the lambda must
          // be contravariantly compared against the Pi's domain:
          // piDom ≤ annotation. A looser annotation is OK (the body
          // over-promises what it can consume); a tighter one is NOT
          // (the caller could pass values the body can't handle).
          //
          // Flow:
          //   1. Infer annotation's type (must be a sort).
          //   2. Evaluate annotation to get its value.
          //   3. Subtype-check piDom ≤ annotV.
          //   4. Extend ctx with piDom (NOT annotV, the body sees
          //      the caller's narrower view).
          //   5. Open Pi's codomain at fresh neutral.
          //   6. Check body against opened codomain.
          stack.add(
            _CheckLamAnnotDone(
              ctx,
              term.domain,
              term.body,
              expected.domain,
              expected.codomain,
              expected,
            ),
          );
          step = _Infer(ctx, term.domain);
        } else if (term is TLet) {
          // Check a let by checking its bound against the domain, then
          // checking its body against `expected` under the extended ctx.
          // The sequencing is the infer rule's, shared through the
          // `_Let*` frames; the frame carries `expected` so the last
          // step checks the body instead of inferring it. A check-mode
          // form in the body, such as a motive-less match, therefore
          // takes its type from the result type.
          //
          // The body check yields `expected` itself, the sentinel the
          // outer _Check must produce, so no success-yield frame is
          // needed.
          stack.add(
            _LetHaveDomType(
              ctx,
              term.domain,
              term.bound,
              term.body,
              term.name,
              expected,
            ),
          );
          step = _Infer(ctx, term.domain);
        } else {
          // Fallback: infer the term's type, then subtype against
          // expected (cumulativity-aware, see _CheckFallbackGotType).
          stack.add(_CheckFallbackGotType(ctx.level, expected));
          step = _Infer(ctx, term);
        }

      // -----------------------------------------------------------------
      // _Apply: apply a function value to an argument value.
      // -----------------------------------------------------------------
      case _Apply(:final fn, :final arg):
        switch (fn) {
          case VLazy():
            step = _Apply(fn.force(), arg);

          case VLam(:final closure):
            // Lazy-motive: delay β when body has metas AND
            // the arg is a VConstr (ctor instance like `cons A h t`),
            // the pattern where eager β substitutes a non-variable
            // into the body's meta application spines and degrades
            // Miller pattern-fragment shape. VNeutral args (plain
            // variables, meta-headed neutrals) and non-VConstr canon-
            // icals are safe to β normally. Bodies without metas β
            // as before, the discriminator is AND: both meta-
            // containing body AND ctor-shaped arg.
            if (arg is VConstr && _termContainsMeta(closure.body)) {
              step = _YieldV(VDelayed(closure, arg));
            } else {
              step = _Eval(closure.body, closure.env.extend(arg));
            }

          case VFun(
            :final name,
            :final lam,
            :final decreasingArg,
            :final arity,
            :final spine,
            :final levels,
          ):
            // Guarded fix-reduction. Accumulate the
            // arg onto the spine. Unfold (apply the underlying lambda to
            // the whole spine) ONLY when the spine is saturated AND the
            // decreasing-argument position holds a canonical VConstr
            // mirroring VRec's ι-reduction guard. Otherwise stay a stuck
            // VFun, which quotes to `TTop(name)` applied to the spine
            // (depth-portable; never frozen as an expanded match).
            final newSpine = [...spine, arg];
            final decArgFilled = newSpine.length > decreasingArg;
            // A proof-sorted constructor argument is stored as a [VLazy]
            // (see the constructor builder). A guarded fun's decreasing
            // slot can therefore hold a lazy value that hides a canonical
            // constructor. Force it to weak head normal form before the
            // canonical test. Only a saturated application reaches the
            // test, so a partial application is untouched, and the force
            // happens once per application. A non-canonical result (a
            // neutral, a stuck fun, or a stuck match) still keeps the fun
            // stuck, so the fix-reduction invariant is unchanged.
            if (decArgFilled && newSpine.length >= arity) {
              final dec = newSpine[decreasingArg];
              if (dec is VLazy) newSpine[decreasingArg] = dec.force();
            }
            final canUnfold =
                newSpine.length >= arity &&
                decArgFilled &&
                newSpine[decreasingArg] is VConstr;
            if (canUnfold) {
              // Unfold: apply the raw lambda to the accumulated spine.
              // Schedule the applications left-to-right via the apply
              // frame chain (driver-native, no host recursion).
              var v = lam;
              // Apply all but the last via a fold; the loop is bounded
              // by spine length (small), and each `apply` re-enters the
              // driver as its own bounded loop. Pass the inductive
              // registry so a projection in the unfolded body resolves.
              for (final a in newSpine) {
                v = apply(v, a, dataDecls);
              }
              step = _YieldV(v);
            } else {
              step = _YieldV(
                VFun(name, lam, decreasingArg, arity, newSpine, levels: levels),
              );
            }

          case VNeutral(:final neutral):
            // Stuck application: extend the spine.
            step = _YieldV(VNeutral(NApp(neutral, arg)));

          case VRec(:final dataDecl, :final spine, :final levels):
            // Extend the recursor's spine. If the spine is now saturated
            // and the scrutinee position holds a canonical VConstr,
            // ι-reduction fires: dispatch to the method for that ctor,
            // applied to the ctor's non-param args (with a recursive
            // call inserted after each recursive-sub-data arg).
            //
            // Otherwise the recursor stays stuck (VRec with extended
            // spine). Users may then apply further args or embed the
            // stuck recursor in larger terms.
            final newSpine = [...spine, arg];
            final arity = _recursorArity(dataDecl);
            // A recursor whose spine already reached arity was left stuck
            // because its scrutinee was not canonical. Further arguments
            // apply to the recursor's result; they are not new scrutinees.
            // Re-dispatching here would treat the first result argument as
            // the scrutinee and apply the wrong method.
            if (spine.length >= arity) {
              step = _YieldV(VRec(dataDecl, newSpine, levels: levels));
              break;
            }
            if (newSpine.length < arity) {
              step = _YieldV(VRec(dataDecl, newSpine, levels: levels));
              break;
            }
            // Saturated. Check the scrutinee.
            final scrut = arg;
            if (scrut is! VConstr || scrut.dataName != dataDecl.name) {
              // Either not a canonical ctor, or a ctor of a different
              // data type (kernel invariant violation, type checker
              // should have rejected this). Stay stuck.
              step = _YieldV(VRec(dataDecl, newSpine, levels: levels));
              break;
            }
            // Find the ctor's index to pick the corresponding method.
            var ctorIndex = -1;
            for (var i = 0; i < dataDecl.ctors.length; i++) {
              if (dataDecl.ctors[i].name == scrut.ctorName) {
                ctorIndex = i;
                break;
              }
            }
            if (ctorIndex < 0) {
              throw StateError(
                'ι-reduction: VConstr(${dataDecl.name}.${scrut.ctorName}) '
                'does not match any ctor of ${dataDecl.name}. Kernel '
                'invariant violation.',
              );
            }
            final ctorDecl = dataDecl.ctors[ctorIndex];
            // Spine layout: [params..., motive, indices..., method_0, ...,
            // method_{n-1}, scrutinee]
            final paramCount = dataDecl.params.length;
            final indexCount = dataDecl.indices.length;
            final method = newSpine[paramCount + 1 + indexCount + ctorIndex];
            // Build the argument list for the method by walking the
            // ctor's args telescope. Ordering per CIC convention: all
            // ctor-args first, then all IHs (one per recursive
            // ctor-arg) after.
            //
            // IHs are computed via DRIVER-NATIVE sub-ι-reduction: an
            // inline `apply(VRec(head), subArg)` call would re-enter
            // the driver, so a D-deep succ-tower scrutinee would
            // produce D nested Dart frames (breaking stack safety).
            //
            // Scheme: collect methodArgs and ihs in a bounded Dart
            // loop (safe, bounded by ctorDecl.args.length), but for
            // each recursive arg schedule a driver step via a
            // _RecCollectIH frame. The ihs list accumulates as the
            // driver yields each IH value.
            final headSpineLen =
                paramCount + 1 + indexCount + dataDecl.ctors.length;
            final headSpine = newSpine.sublist(0, headSpineLen);

            // Fast path: no recursive args in this ctor. No IH
            // computation needed; directly apply method to
            // non-param ctor args.
            var hasRecursive = false;
            for (var j = 0; j < ctorDecl.args.length; j++) {
              if (_isRecursiveOccurrence(
                dataDecl.name,
                ctorDecl.args[j].type,
              )) {
                hasRecursive = true;
                break;
              }
            }

            if (!hasRecursive) {
              final methodArgs = <Value>[
                for (var j = 0; j < ctorDecl.args.length; j++)
                  scrut.args[paramCount + j],
              ];
              if (methodArgs.isEmpty) {
                step = _YieldV(method);
              } else if (methodArgs.length == 1) {
                step = _Apply(method, methodArgs[0]);
              } else {
                stack.add(_ApplyChain(methodArgs, 1));
                step = _Apply(method, methodArgs[0]);
              }
              break;
            }

            // Recursive-args path: start with methodArgs =
            // [scrut.args[paramCount..]]. Walk the ctor's args via
            // _RecCollectIH frames, computing one IH per recursive
            // position in the driver loop.
            final methodArgs = <Value>[
              for (var j = 0; j < ctorDecl.args.length; j++)
                scrut.args[paramCount + j],
            ];
            final ihs = <Value>[];
            // Find the first recursive arg to start the IH walk.
            var firstRecJ = -1;
            for (var j = 0; j < ctorDecl.args.length; j++) {
              if (_isRecursiveOccurrence(
                dataDecl.name,
                ctorDecl.args[j].type,
              )) {
                firstRecJ = j;
                break;
              }
            }
            // Push a frame to resume after this first IH's _Apply
            // yields. Subsequent recursive args queue through the
            // same frame's advance logic.
            stack.add(
              _RecCollectIH(
                method: method,
                dataDecl: dataDecl,
                ctorDecl: ctorDecl,
                headSpine: headSpine,
                scrutArgs: scrut.args,
                paramCount: paramCount,
                subArgIndex: firstRecJ,
                methodArgs: methodArgs,
                ihs: ihs,
              ),
            );
            step = _Apply(
              VRec(dataDecl, headSpine),
              scrut.args[paramCount + firstRecJ],
            );

          case VMutualRec(
            block: final block,
            memberIndex: final memberIndex,
            motiveSorts: final motiveSorts,
            spine: final spine,
            levels: final levels,
          ):
            // Block counterpart of the VRec case. The spine layout is
            // [params (P), motives (n), eliminated indices (I_m),
            // methods (B), scrutinee]. A saturated head whose scrutinee
            // is a canonical constructor of the eliminated member
            // dispatches to the method at `P + n + I_m + globalIndex`
            // and inserts one block-recursor IH per recursive argument,
            // tagged with that argument's own member.
            final newSpine = [...spine, arg];
            final owner = block[memberIndex];
            final paramCount = owner.params.length;
            final indexCount = owner.indices.length;
            final memberCount = block.length;
            final branchCount = _mutualCtorCount(block);
            final arity = _mutualRecursorArity(block, memberIndex);
            if (spine.length >= arity || newSpine.length < arity) {
              step = _YieldV(
                VMutualRec(
                  block,
                  memberIndex,
                  motiveSorts,
                  newSpine,
                  levels: levels,
                ),
              );
              break;
            }
            final scrut = arg;
            if (scrut is! VConstr || scrut.dataName != owner.name) {
              // Not canonical, or a constructor of another member.
              // Stay stuck; the type checker rejects the latter.
              step = _YieldV(
                VMutualRec(
                  block,
                  memberIndex,
                  motiveSorts,
                  newSpine,
                  levels: levels,
                ),
              );
              break;
            }
            var ctorIndex = -1;
            for (var c = 0; c < owner.ctors.length; c++) {
              if (owner.ctors[c].name == scrut.ctorName) {
                ctorIndex = c;
                break;
              }
            }
            if (ctorIndex < 0) {
              throw StateError(
                'ι-reduction: VConstr(${owner.name}.${scrut.ctorName}) '
                'does not match any ctor of ${owner.name}. Kernel '
                'invariant violation.',
              );
            }
            final ctorDecl = owner.ctors[ctorIndex];
            if (!_hasSharedMutualParams(block)) {
              // Per-member spine: [motives, methods, eliminated params,
              // eliminated indices, scrutinee]. The method binds the
              // eliminated member's params before ctor args and IHs.
              var globalIndex = ctorIndex;
              for (var i = 0; i < memberIndex; i++) {
                globalIndex += block[i].ctors.length;
              }
              final method = newSpine[memberCount + globalIndex];
              final motives = newSpine.sublist(0, memberCount);
              final methods = newSpine.sublist(
                memberCount,
                memberCount + branchCount,
              );
              final params = newSpine.sublist(
                memberCount + branchCount,
                memberCount + branchCount + paramCount,
              );
              final methodArgs = <Value>[
                ...params,
                for (var j = 0; j < ctorDecl.args.length; j++)
                  scrut.args[paramCount + j],
              ];
              final firstRecJ = _mutualFirstRecursiveArg(block, ctorDecl);
              if (firstRecJ < 0) {
                if (methodArgs.isEmpty) {
                  step = _YieldV(method);
                } else if (methodArgs.length == 1) {
                  step = _Apply(method, methodArgs[0]);
                } else {
                  stack.add(_ApplyChain(methodArgs, 1));
                  step = _Apply(method, methodArgs[0]);
                }
                break;
              }
              final firstMember =
                  _mutualRecursiveArgMember(
                    block,
                    ctorDecl.args[firstRecJ].type,
                  )!;
              final firstBaseType =
                  _mutualBaseType(ctorDecl.args[firstRecJ].type)!;
              final firstBaseArgs = _mutualEvalBaseTerms(
                firstBaseType.args,
                params,
                scrut.args.sublist(paramCount, paramCount + firstRecJ),
                dataDecls,
                topBindings,
              );
              final firstSiblingSpine = <Value>[
                ...motives,
                ...methods,
                ...firstBaseArgs,
              ];
              stack.add(
                _RecCollectIH(
                  method: method,
                  dataDecl: owner,
                  ctorDecl: ctorDecl,
                  headSpine: const <Value>[],
                  scrutArgs: scrut.args,
                  paramCount: paramCount,
                  subArgIndex: firstRecJ,
                  methodArgs: methodArgs,
                  ihs: <Value>[],
                  block: block,
                  motiveSorts: motiveSorts,
                  memberIndex: firstMember,
                  blockParams: params,
                  blockMotives: motives,
                  blockMethods: methods,
                  blockLevels: levels,
                ),
              );
              step = _Apply(
                VMutualRec(
                  block,
                  firstMember,
                  motiveSorts,
                  firstSiblingSpine,
                  levels: levels,
                ),
                scrut.args[paramCount + firstRecJ],
              );
              break;
            }
            // Global constructor index in block order selects the
            // method after the leading arguments.
            var globalIndex = ctorIndex;
            for (var i = 0; i < memberIndex; i++) {
              globalIndex += block[i].ctors.length;
            }
            final method =
                newSpine[paramCount + memberCount + indexCount + globalIndex];
            final params = newSpine.sublist(0, paramCount);
            final motives = newSpine.sublist(
              paramCount,
              paramCount + memberCount,
            );
            final methods = newSpine.sublist(
              paramCount + memberCount + indexCount,
              paramCount + memberCount + indexCount + branchCount,
            );
            final methodArgs = <Value>[
              for (var j = 0; j < ctorDecl.args.length; j++)
                scrut.args[paramCount + j],
            ];
            // Block-aware recursion test: the peeled codomain head may
            // name any member, and the IH is tagged with that member.
            final firstRecJ = _mutualFirstRecursiveArg(block, ctorDecl);
            if (firstRecJ < 0) {
              if (methodArgs.isEmpty) {
                step = _YieldV(method);
              } else if (methodArgs.length == 1) {
                step = _Apply(method, methodArgs[0]);
              } else {
                stack.add(_ApplyChain(methodArgs, 1));
                step = _Apply(method, methodArgs[0]);
              }
              break;
            }
            final firstMember =
                _mutualRecursiveArgMember(
                  block,
                  ctorDecl.args[firstRecJ].type,
                )!;
            final firstBaseType =
                _mutualBaseType(ctorDecl.args[firstRecJ].type)!;
            final firstSubIndices = _mutualSubIndices(
              block[firstMember],
              firstBaseType,
              params,
              scrut.args.sublist(paramCount, paramCount + firstRecJ),
              dataDecls,
              topBindings,
            );
            final firstSiblingSpine = <Value>[
              ...params,
              ...motives,
              ...firstSubIndices,
              ...methods,
            ];
            stack.add(
              _RecCollectIH(
                method: method,
                dataDecl: owner,
                ctorDecl: ctorDecl,
                headSpine: const <Value>[],
                scrutArgs: scrut.args,
                paramCount: paramCount,
                subArgIndex: firstRecJ,
                methodArgs: methodArgs,
                ihs: <Value>[],
                block: block,
                motiveSorts: motiveSorts,
                memberIndex: firstMember,
                blockParams: params,
                blockMotives: motives,
                blockMethods: methods,
              ),
            );
            step = _Apply(
              VMutualRec(block, firstMember, motiveSorts, firstSiblingSpine),
              scrut.args[paramCount + firstRecJ],
            );

          case VMatch():
            // A stuck match applied to an argument becomes a neutral
            // application with the match as the stuck head. If the
            // match later reduces (because its scrutinee becomes
            // canonical in an outer context, e.g. if nested inside
            // another match that later dispatches), the neutral
            // spine will be rebuilt by conv/quote walkers.
            step = _YieldV(VNeutral(NApp(NStuck(fn), arg)));

          case VQuotLift(fn: final liftFn):
            // ι-reduction: lift f h (mk a) → f a. The compatibility
            // proof is not consulted; the term's type checked it.
            if (arg is VQuotMk) {
              step = _Apply(liftFn, arg.arg);
            } else {
              // Stuck: the head stays the lift value itself, so quoting
              // reproduces `lift f h q` rather than `f q`.
              step = _YieldV(VNeutral(NApp(NStuck(fn), arg)));
            }

          case VQuotInd(proof: final indProof):
            // ι-reduction: Quot.ind P h (mk a) → h a. The motive is not
            // consulted; the term's type checked it.
            if (arg is VQuotMk) {
              step = _Apply(indProof, arg.arg);
            } else {
              // Stuck: the head stays the eliminator itself, so quoting
              // reproduces `Quot.ind P h q`.
              step = _YieldV(VNeutral(NApp(NStuck(fn), arg)));
            }

          case VDelayed(:final closure, arg: final dArg):
            // Lazy-motive: force the delayed β-redex (the
            // head is a VLam-shaped closure waiting on dArg), then
            // apply the NEW arg to the forced result. Two-step
            // rewrite rather than one: `_ApplyArg(arg)` records the
            // new-arg to re-apply once forcing yields a value. We use
            // `_ApplyArg` (apply forced-head to stored arg), NOT
            // `_ApplyFn` (which would apply the stored arg AS A
            // FUNCTION to the forced head, backwards). The two-binder
            // motive path `(P i) c` exercises this: `P i` is the
            // VDelayed head, `c` the pending arg.
            stack.add(_ApplyArg(arg));
            step = _Eval(closure.body, closure.env.extend(dArg));

          case VType():
          case VProp():
          case VSProp():
          case VPi():
          case VData():
          case VConstr():
          case VQuot():
          case VQuotMk():
          case VQuotSound():
          case VProofType():
          case VUnknown():
            throw StateError(
              'apply: attempted to apply a non-function value '
              '(${fn.runtimeType}). Kernel invariant violated.',
            );
        }

      // -----------------------------------------------------------------
      // _Quote: reify a value to a term at a given context depth.
      // -----------------------------------------------------------------
      case _Quote(:final value, :final level):
        switch (value) {
          case VLazy():
            step = _Quote(value.force(), level);

          case VType(level: final l):
            step = _YieldT(TType(_materializeLevel(l, metas)));

          case VUnknown():
            step = const _YieldT(TUnknown());

          case VProofType():
            throw StateError(
              'quote: internal proof-type sentinel is not a term',
            );

          case VProp():
            step = const _YieldT(TProp());

          case VSProp():
            step = const _YieldT(TSProp());

          case VPi(:final domain, :final codomain, :final name, :final icit):
            // Fast path: the codomain closure was built by
            // _InferLamHaveBodyTerm with a body already in normal
            // form under env.extend(fresh). That's precisely the
            // shape the open/eval/quote round-trip would produce,
            // so reuse the body directly. Requires level alignment:
            // the closure expects a fresh neutral at level
            // `codomain.env.depth`, which must equal the current
            // `level` for the body's indices to remain valid.
            if (codomain.bodyIsNormal && codomain.env.depth == level) {
              // The fast path handles nested TPi/TLam correctly:
              // the body was quoted at env.depth+1, and wrapping
              // in TPi adds one more level, keeping TBound indices
              // aligned.  _codomainHasBinders rejects the fast path
              // for deeply-nested terms that are perfectly fine,
              // causing O(n^2) behaviour on Lam chains.
              stack.add(_QPiBuildNormal(codomain.body, name, icit));
              step = _Quote(domain, level);
            } else {
              // Schedule "after domain is quoted, open and quote codomain".
              stack.add(_QPiCod(codomain, level, name, icit));
              step = _Quote(domain, level);
            }

          case VLam(:final domain, :final closure, :final name, :final icit):
            stack.add(_QLamBody(closure, level, name, icit));
            step = _Quote(domain, level);

          case VNeutral(:final neutral):
            // Walk the neutral spine outward, pushing _QAppArg frames so
            // that args are quoted leftmost-first when the frames fire.
            // This walk uses a local while-loop, not recursion, depth
            // here is spine length, not binder depth.
            var n = neutral;
            while (n is NApp) {
              stack.add(_QAppArg(n.arg, level));
              n = n.fn;
            }
            switch (n) {
              case NVar(level: final nvarLevel):
                // Convert level to de Bruijn index relative to the
                // current depth.
                step = _YieldT(TBound(level - nvarLevel - 1));
              case NStuck(:final value):
                // Descend into the wrapped stuck value; its quote form
                // is the head of the app spine we just pushed.
                step = _Quote(value, level);
              case NTop(:final name, :final levels):
                // A top-level stub quotes back to TTop(name), a
                // kernel term the elaborator round-trips cleanly.
                step = _YieldT(TTop(name, levels: levels));
              case NMeta(:final id):
                // Unsolved metavariable. Quote to TMeta(id);
                // any spine applied to it was already pushed as
                // _QAppArg frames in the loop above, so the final
                // term is TApp(...TApp(TMeta(id), arg1)...argN).
                step = _YieldT(TMeta(id));
              case NProj(:final expr, :final fieldName):
                step = _YieldT(TProj(quote(level, expr), fieldName));
              case NApp():
                // Loop invariant: we walked past all NApps above.
                throw StateError(
                  'neutral spine walk ended at an NApp, unreachable',
                );
            }

          case VData(name: final n, args: final vargs, :final levels):
            if (vargs.isEmpty) {
              step = _YieldT(TData(n, const <Term>[], levels: levels));
            } else {
              stack.add(_QDataArg(n, <Term>[], vargs, 1, level, levels));
              step = _Quote(vargs[0], level);
            }

          case VConstr(
            dataName: final dn,
            ctorName: final cn,
            args: final vargs,
            :final levels,
          ):
            if (vargs.isEmpty) {
              step = _YieldT(TConstr(dn, cn, const <Term>[], levels: levels));
            } else {
              stack.add(_QConstrArg(dn, cn, <Term>[], vargs, 1, level, levels));
              step = _Quote(vargs[0], level);
            }

          case VRec(:final dataDecl, :final spine, :final levels):
            // Quote as TRec(dataName) applied to each spine entry via
            // a left-folded TApp chain. Uses _QAppArg / _QAppBuild
            // frames (the same pattern VNeutral uses for its spine).
            // Walk the spine outermost-first: push _QAppArg frames for
            // each entry in REVERSE so they pop in forward order,
            // producing `App(App(...App(TRec(name), s0), s1), ..., sn)`.
            for (var i = spine.length - 1; i >= 0; i--) {
              stack.add(_QAppArg(spine[i], level));
            }
            step = _YieldT(TRec(dataDecl.name, levels: levels));

          case VMutualRec(
            block: final block,
            memberIndex: final memberIndex,
            motiveSorts: final motiveSorts,
            spine: final spine,
            :final levels,
          ):
            // Stuck block head: TMutualRec applied to its spine, the
            // same left-fold shape as VRec. The surface name is
            // derived from the member list and the eliminated member.
            for (var i = spine.length - 1; i >= 0; i--) {
              stack.add(_QAppArg(spine[i], level));
            }
            step = _YieldT(
              TMutualRec(
                _mutualMemberNames(block),
                block[memberIndex].name,
                motiveSorts,
                _mutualBranches(block),
                levels: levels,
              ),
            );

          case VFun(:final name, :final spine, :final levels):
            // A stuck guarded fun quotes to
            // `TTop(name)` applied to its accumulated spine, exactly
            // the shape it was built from, so the round-trip re-evals
            // to the same VFun at ANY depth (depth-portable; this is
            // what guarding is for: no frozen-match arm bodies).
            for (var i = spine.length - 1; i >= 0; i--) {
              stack.add(_QAppArg(spine[i], level));
            }
            step = _YieldT(TTop(name, levels: levels));

          case VMatch(
            scrutinee: final sv,
            motive: final mv,
            :final cases,
            :final env,
          ):
            // Quote arm bodies via substitution, each free TBound in
            // the body reindexed to reflect its outer-scope binder
            // position.
            //
            // Two regimes, by the shape of the VMatch's captured env:
            //   * "Trivial identity" env (every env.lookup(i) =
            //     NVar(env.depth - 1 - i), i.e. fresh neutrals numbered
            //     by position): a uniform shift suffices. This is the
            //     deep-nested-VMatch stack-stress shape
            //     verbatim-with-shift is O(1) per layer, stack-safe.
            //   * Non-trivial envs (e.g. β-reduced stuck matches where
            //     the env captured outer NVars) need full substitution
            //     via a structural walk; `_substArmBody` handles those.
            //
            // Two failure modes this avoids: eval'ing bodies under fresh
            // neutrals can unfold TTop refs into new stuck VMatches and
            // recurse forever (OOM); preserving bodies verbatim without
            // reindexing leaves arm TBounds indexed against the VMatch's
            // env rather than the outer scope (semantically wrong when
            // the substituted expected is later eval'd).
            final shift = level - env.depth;
            final Term Function(VMatchCase) quoteArm;
            if (_envIsTrivialIdentity(env)) {
              quoteArm =
                  (c) =>
                      shift == 0
                          ? c.body
                          : _shiftTBoundPastThreshold(
                            c.body,
                            threshold: c.nBinders,
                            shiftBy: shift,
                          );
            } else {
              quoteArm =
                  (c) => _substArmBody(
                    c.body,
                    env: env,
                    level: level,
                    nBinders: c.nBinders,
                    metas: metas,
                  );
            }
            final quotedArms = <TMatchCase>[
              for (final c in cases)
                TMatchCase(
                  c.ctorName,
                  c.nBinders,
                  quoteArm(c),
                  c.binderNames,
                  span: c.span,
                ),
            ];
            stack.add(_QMatchAfterScrutinee(mv, quotedArms, level));
            step = _Quote(sv, level);

          case VDelayed(:final closure, :final arg):
            // Quote forces VDelayed: eval the closure body under
            // the extended env, then quote the resulting value.
            // VDelayed is an elaboration-time stuck shape; when
            // reified for diagnostics or meta-solution storage,
            // the β-reduction is completed. (Conv avoids quote
            // it handles VDelayed structurally at the Value level.)
            stack.add(_QuoteAt(level));
            step = _Eval(closure.body, closure.env.extend(arg));

          case VQuot(:final carrier, :final relation, :final sort):
            final sortTerm = quotSortValueTerm(sort, metas: metas);
            stack.add(_QQuotRelation(relation, level, sortTerm));
            step = _Quote(carrier, level);

          case VQuotMk(:final arg, :final sort):
            stack.add(_QQuotMk(quotSortValueTerm(sort, metas: metas)));
            step = _Quote(arg, level);

          case VQuotLift(:final fn, :final proof):
            stack.add(_QQuotLiftProof(proof, level));
            step = _Quote(fn, level);

          case VQuotSound(:final lhs, :final rhs, :final proof):
            stack.add(_QQuotSoundRhs(rhs, proof, level));
            step = _Quote(lhs, level);

          case VQuotInd(:final motive, :final proof):
            stack.add(_QQuotIndProof(proof, level));
            step = _Quote(motive, level);
        }

      // -----------------------------------------------------------------
      // _YieldV: a value has been produced; dispatch on the top frame.
      // -----------------------------------------------------------------
      case _YieldV(:final value):
        if (stack.isEmpty) {
          return value;
        }
        final frame = stack.removeLast();
        switch (frame) {
          case _EvalArg(:final arg, :final env):
            stack.add(_ApplyFn(value));
            step = _Eval(arg, env);

          case _ApplyFn(:final fn):
            step = _Apply(fn, value);

          case _ApplyArg(:final arg):
            step = _Apply(value, arg);

          case _BuildLam(:final env, :final body, :final nameHint, :final icit):
            step = _YieldV(
              VLam(value, Closure(env, body), name: nameHint, icit: icit),
            );

          case _BuildPi(
            :final env,
            :final codomain,
            :final nameHint,
            :final icit,
          ):
            step = _YieldV(
              VPi(value, Closure(env, codomain), name: nameHint, icit: icit),
            );

          case _EvalLetBody(
            :final env,
            :final body,
            :final isRec,
            :final name,
            :final decreasingArg,
            :final arity,
          ):
            // `value` is the evaluated bound expression. Extend env
            // and evaluate the body; no VLet is produced.
            if (isRec) {
              final vfun = VFun(
                name as String,
                value,
                decreasingArg!,
                arity!,
                const <Value>[],
              );
              step = _Eval(body, env.extend(vfun));
            } else {
              step = _Eval(body, env.extend(value));
            }

          case _MatchAfterScrutinee(:final motive, :final cases, :final env):
            if (value is VLazy) {
              stack.add(_MatchAfterScrutinee(motive, cases, env));
              step = _YieldV(value.force());
              break;
            }
            // `value` is the scrutineeV. Three cases:
            //  1. Canonical VConstr → dispatch immediately (skip motive
            //     eval; motive is not consumed by ι-reduction).
            //  2. Stuck + null source motive → build VMatch with null
            //     motive directly.
            //  3. Stuck + explicit source motive → evaluate motive,
            //     then build VMatch with the resulting motiveV.
            if (value is VConstr) {
              final paramCount = _dataParamCount(env, value.dataName);
              TMatchCase? matched;
              for (final arm in cases) {
                if (!arm.isWildcard && arm.ctorName == value.ctorName) {
                  matched = arm;
                  break;
                }
              }
              if (matched == null) {
                for (final arm in cases) {
                  if (arm.isWildcard) {
                    matched = arm;
                    break;
                  }
                }
              }
              if (matched == null) {
                // Coverage check at elaboration should prevent this.
                throw StateError(
                  'match: no arm for VConstr(${value.dataName}.'
                  '${value.ctorName}) and no wildcard present. '
                  'Elaborator coverage check violated.',
                );
              }
              // Extend env with the ctor's non-param args, innermost-
              // first. For `cons x xs` with paramCount=1,
              // value.args = [A, x, xs]; we want env.extend(x).extend(xs),
              // so `xs` is TBound(0) and `x` is TBound(1).
              var armEnv = env;
              final argsUsed = matched.nBinders;
              for (var i = 0; i < argsUsed; i++) {
                armEnv = armEnv.extend(value.args[paramCount + i]);
              }
              step = _Eval(matched.body, armEnv);
            } else if (motive == null) {
              // Stuck + null motive. Build VMatch with null motiveV.
              step = _YieldV(
                VMatch(value, null, [
                  for (final a in cases)
                    VMatchCase(
                      a.ctorName,
                      a.nBinders,
                      a.body,
                      a.binderNames,
                      span: a.span,
                    ),
                ], env),
              );
            } else {
              // Stuck + explicit motive. Evaluate motive, then build
              // VMatch via _MatchDispatch.
              stack.add(_MatchDispatch(value, cases, env));
              step = _Eval(motive, env);
            }

          case _MatchDispatch(:final scrutineeV, :final cases, :final env):
            // Only reached for stuck scrutinees with explicit motives.
            // `value` is the motiveV. Build the stuck VMatch.
            step = _YieldV(
              VMatch(scrutineeV, value, [
                for (final a in cases)
                  VMatchCase(
                    a.ctorName,
                    a.nBinders,
                    a.body,
                    a.binderNames,
                    span: a.span,
                  ),
              ], env),
            );

          case _BuildData(
            :final name,
            :final collected,
            :final args,
            :final nextIndex,
            :final env,
            :final levels,
          ):
            collected.add(value);
            if (nextIndex == args.length) {
              step = _YieldV(VData(name, collected, levels: levels));
            } else {
              stack.add(
                _BuildData(name, collected, args, nextIndex + 1, env, levels),
              );
              step = _Eval(args[nextIndex], env);
            }

          case _BuildConstr(
            :final dataName,
            :final ctorName,
            :final collected,
            :final args,
            :final nextIndex,
            :final env,
            :final data,
            :final ctor,
            :final topBindings,
            :final levels,
          ):
            collected.add(value);
            final next = _delayProofArguments(
              env,
              data,
              ctor,
              args,
              collected,
              nextIndex,
              topBindings,
            );
            if (next == args.length) {
              step = _YieldV(
                VConstr(dataName, ctorName, collected, levels: levels),
              );
            } else {
              stack.add(
                _BuildConstr(
                  dataName,
                  ctorName,
                  collected,
                  args,
                  next + 1,
                  env,
                  data,
                  ctor,
                  topBindings,
                  levels,
                ),
              );
              step = _Eval(args[next], env);
            }

          case _EvalQuot(
            :final relation,
            :final env,
            :final sort,
            :final carrier,
          ):
            if (carrier == null) {
              // First yield: value is the evaluated carrier.
              // Re-push with carrier stored, then eval relation.
              stack.add(_EvalQuot(relation, env, sort, value));
              step = _Eval(relation, env);
            } else {
              // Second yield: value is the evaluated relation.
              step = _YieldV(VQuot(carrier, value, sort));
            }

          case _EvalQuotMk(:final sort):
            step = _YieldV(VQuotMk(value, sort));

          case _EvalProj(:final fieldName):
            if (value is VLazy) {
              stack.add(_EvalProj(fieldName));
              step = _YieldV(value.force());
            } else if (value is VConstr) {
              step = _YieldV(_projectField(value, fieldName, dataDecls));
            } else {
              step = _YieldV(VNeutral(NProj(value, fieldName)));
            }

          case _EvalQuotLift(:final proofTerm, :final env, :final fn):
            if (fn == null) {
              // First yield: value is the evaluated function.
              stack.add(_EvalQuotLift(proofTerm, env, value));
              step = _Eval(proofTerm, env);
            } else {
              // Second yield: value is the evaluated proof.
              step = _YieldV(VQuotLift(fn, value));
            }

          case _EvalQuotInd(:final proofTerm, :final env, :final motive):
            if (motive == null) {
              // First yield: value is the evaluated motive.
              stack.add(_EvalQuotInd(proofTerm, env, value));
              step = _Eval(proofTerm, env);
            } else {
              // Second yield: value is the evaluated injection proof.
              step = _YieldV(VQuotInd(motive, value));
            }

          case _EvalQuotSound(
            :final rhsTerm,
            :final proofTerm,
            :final env,
            :final lhs,
            :final rhs,
          ):
            if (lhs == null) {
              // First yield: value is the evaluated left injection.
              stack.add(_EvalQuotSound(rhsTerm, proofTerm, env, value, null));
              step = _Eval(rhsTerm, env);
            } else if (rhs == null) {
              // Second yield: value is the evaluated right injection.
              stack.add(_EvalQuotSound(rhsTerm, proofTerm, env, lhs, value));
              step = _Eval(proofTerm, env);
            } else {
              // Third yield: value is the evaluated relation proof.
              step = _YieldV(VQuotSound(lhs, rhs, value));
            }

          case _QuoteAt(:final level):
            step = _Quote(value, level);

          case _ConvPairLeft(
            :final rightV,
            :final applied,
            :final level,
            :final asSubtype,
          ):
            // The left side has been applied; stash the result and
            // schedule applying the right side to the same fresh neutral.
            stack.add(_ConvPairRight(value, level, asSubtype: asSubtype));
            step = _Apply(rightV, applied);

          case _ConvPairRight(
            :final stashedLeft,
            :final level,
            :final asSubtype,
          ):
            // Both sides have been applied. Compare the opened bodies
            // at the deeper level, via either subtype or strict conv
            // depending on how this pair was set up.
            step =
                asSubtype
                    ? _Subtype(stashedLeft, value, level)
                    : _Conv(stashedLeft, value, level);

          // --- infer(TPi) sequencing ---
          //
          // PTS sort rules (SPEC §8.2):
          //   dom : Prop,   cod : Prop   => Pi : Prop
          //   dom : Type n, cod : Prop   => Pi : Prop   (impredicative Prop)
          //   dom : Prop,   cod : Type m => Pi : Type m
          //   dom : Type n, cod : Type m => Pi : Type (max n m)
          //
          // So the rule is: if codomain is Prop, Pi is Prop; otherwise
          // Pi's level is the max of domain-level (0 for Prop) and
          // codomain-level.

          case _InferPiHaveDomType(:final ctx, :final dom, :final cod):
            // `value` is the domain's type. It must be a sort (Prop or
            // VType n).
            final domSort = _asSort(value);
            if (domSort == null) throw NotAType(value);
            stack.add(_InferPiHaveDomV(ctx, cod, domSort));
            step = _Eval(dom, ctx.env);

          case _InferPiHaveDomV(:final ctx, :final cod, :final domSort):
            // `value` is the evaluated domain. Extend the ctx and infer
            // the codomain, carrying the stashed domain sort forward.
            // Quick path for sort-literal codomains: avoid losing
            // the specific sort through type inference (Prop/SProp
            // both infer as VType(1)).
            if (cod is TSProp) {
              step = _YieldV(_piSort(domSort, _sPropSort));
              break;
            }
            if (cod is TProp) {
              step = _YieldV(_piSort(domSort, _propSort));
              break;
            }
            stack.add(_InferPiHaveCodType(domSort));
            step = _Infer(ctx.extend(value), cod);

          case _InferPiHaveCodType(:final domSort):
            // `value` is the codomain's type, Prop or Type m.
            final codSort = _asSort(value);
            if (codSort == null) throw NotAType(value);
            step = _YieldV(_piSort(domSort, codSort));

          // --- infer(TApp) sequencing ---

          case _InferAppHaveFnType(:final ctx, :final arg):
            // `value` is the function's type. It must be a VPi.
            if (value is! VPi) throw NotAFunction(value);
            stack.add(_InferAppHaveCheck(value.codomain, arg, ctx.env));
            step = _Check(ctx, arg, value.domain);

          case _InferAppHaveCheck(:final cod, :final arg, :final env):
            // `value` is the check-success sentinel (= the domain
            // expected); discard and schedule evaluating the argument.
            stack.add(_InferAppHaveArgV(cod));
            step = _Eval(arg, env);

          case _InferAppHaveArgV(:final cod):
            // `value` is the evaluated argument. Evaluate the codomain
            // body in the closure's env extended with the arg.
            //
            // The argument was checked against the domain just before
            // this point, and that check may have solved metavariables
            // the closure's env captured (the implicit arguments of the
            // head, for example). Evaluation does not consult the
            // meta-context, so an entry still holding a solved meta's
            // neutral would reduce to a stuck form: for `cong f p`, the
            // codomain `Eq B (f x) (f y)` would evaluate `f ?x` before
            // `?x` is visible, and a lift's ι rule cannot fire on the
            // neutral. Force the solved heads in the env and on the
            // argument first, so the codomain sees the solutions.
            if (metas == null) {
              step = _Eval(cod.body, cod.env.extend(value));
            } else {
              final argV = _forceMetaHead(value, metas, cod.env.topBindings);
              step = _Eval(
                cod.body,
                _forceEnvMetas(cod.env, metas).extend(argV),
              );
            }

          case _InferProjFieldType(
            :final fieldName,
            :final qualifier,
            :final outerEnv,
          ):
            // `value` is the inferred type of the record expression.
            // It must be VData(name, params) for a record type.
            if (value is VData) {
              final dDecl = _lookupData(value.name, dataDecls);
              if (dDecl != null && _isRecordData(dDecl)) {
                final ctor = dDecl.ctors.first;
                var fieldIndex = -1;
                for (var i = 0; i < ctor.args.length; i++) {
                  if (ctor.args[i].name == fieldName) {
                    fieldIndex = i;
                    break;
                  }
                }
                if (fieldIndex >= 0) {
                  final fieldTypeTerm = ctor.args[fieldIndex].type;
                  // The field telescope stores field `i`'s type under the
                  // data parameters followed by fields `0 .. i-1`, with the
                  // most recent binder innermost. Preceding fields evaluate
                  // to their projections so a dependent field's type
                  // mentions the actual projection.
                  Env fieldEnv = const ENil();
                  for (var j = 0; j < dDecl.params.length; j++) {
                    fieldEnv = fieldEnv.extend(value.args[j]);
                  }
                  for (var j = 0; j < fieldIndex; j++) {
                    final prevName = ctor.args[j].name;
                    fieldEnv = fieldEnv.extend(
                      prevName == null
                          ? VNeutral(NVar(1000 + j))
                          : eval(TProj(qualifier, prevName), outerEnv),
                    );
                  }
                  step = _YieldV(eval(fieldTypeTerm, fieldEnv));
                  break;
                }
              }
            }
            throw StateError(
              'infer TProj: expected record type with field $fieldName, '
              'got ${value.runtimeType}',
            );

          // --- infer(TLam) sequencing ---

          case _InferLamHaveDomType(
            :final ctx,
            :final dom,
            :final body,
            :final nameHint,
          ):
            // The domain annotation must be a sort (Prop or Type n).
            if (_asSort(value) == null) throw NotAType(value);
            stack.add(_InferLamHaveDomV(ctx, body, nameHint));
            step = _Eval(dom, ctx.env);

          case _InferLamHaveDomV(:final ctx, :final body, :final nameHint):
            // `value` is the evaluated domain. Save ctx.env and this
            // domV for building the VPi later. Infer the body under
            // the extended ctx; the body's level is ctx.level+1.
            stack.add(
              _InferLamHaveBodyType(ctx.env, value, ctx.level + 1, nameHint),
            );
            step = _Infer(ctx.extend(value), body);

          case _InferLamHaveBodyType(
            :final env,
            :final domV,
            :final bodyLevel,
            :final nameHint,
          ):
            // `value` is the body's type. Quote it at bodyLevel to get
            // a term suitable for placing in a closure over `env`.
            stack.add(_InferLamHaveBodyTerm(env, domV, nameHint));
            step = _Quote(value, bodyLevel);

          // --- TLet sequencing (infer and check) ---

          case _LetHaveDomType(
            :final ctx,
            :final domain,
            :final bound,
            :final body,
            :final nameHint,
            :final checkExpected,
          ):
            // `value` is the domain's type. Require sort.
            if (_asSort(value) == null) throw NotAType(value);
            stack.add(_LetHaveDomV(ctx, bound, body, nameHint, checkExpected));
            step = _Eval(domain, ctx.env);

          case _LetHaveDomV(
            :final ctx,
            :final bound,
            :final body,
            :final nameHint,
            :final checkExpected,
          ):
            // `value` is the evaluated domain. Check that the bound
            // expression has this type.
            stack.add(
              _LetHaveCheck(ctx, bound, body, value, nameHint, checkExpected),
            );
            step = _Check(ctx, bound, value);

          case _LetHaveCheck(
            :final ctx,
            :final bound,
            :final body,
            :final domainV,
            :final checkExpected,
          ):
            // `value` is the check-success sentinel (= domainV). Eval
            // the bound expression to get its value for the ctx.
            stack.add(_LetHaveBoundV(ctx, body, domainV, checkExpected));
            step = _Eval(bound, ctx.env);

          case _LetHaveBoundV(
            :final ctx,
            :final body,
            :final domainV,
            :final checkExpected,
          ):
            // `value` is the evaluated bound expression. Extend the
            // ctx with (domainV, boundV) and elaborate the body in the
            // mode the frame was started in.
            final extended = ctx.extendWith(domainV, value);
            step =
                checkExpected == null
                    ? _Infer(extended, body)
                    : _Check(extended, body, checkExpected);

          // --- ι-reduction apply-chain sequencing ---

          case _ApplyChain(:final args, :final nextIndex):
            // `value` is the just-applied function. Apply it to the
            // next argument; if more remain, push another chain frame
            // for subsequent steps.
            if (nextIndex + 1 < args.length) {
              stack.add(_ApplyChain(args, nextIndex + 1));
            }
            step = _Apply(value, args[nextIndex]);

          // --- infer(TData / TConstr) sequencing ---

          case _InferIndAfterCheck(
            :final dataDecl,
            :final ctorDecl,
            :final ctx,
            :final args,
            :final index,
            :final teleEnv,
            :final levels,
          ):
            // `value` is the check-success sentinel (= the expected
            // type of args[index]). Discard it; schedule evaluating
            // args[index] so we can extend the telescope env with its
            // value before checking the next arg.
            stack.add(
              _InferIndAfterEval(
                dataDecl: dataDecl,
                ctorDecl: ctorDecl,
                ctx: ctx,
                args: args,
                index: index,
                teleEnv: teleEnv,
                levels: levels,
              ),
            );
            step = _Eval(args[index], ctx.env);

          case _InferIndAfterEval(
            :final dataDecl,
            :final ctorDecl,
            :final ctx,
            :final args,
            :final index,
            :final teleEnv,
            :final levels,
          ):
            // `value` is the evaluated args[index]. Extend the
            // telescope env and either schedule the next arg or
            // produce the final inferred type.
            final extended = teleEnv.extend(value);
            final nextIndex = index + 1;
            if (nextIndex == args.length) {
              // All args processed. Build the result Value.
              if (ctorDecl == null) {
                // TData head: result is the target sort evaluated
                // under the telescope env (though sorts don't actually
                // depend on the telescope; evaluating is uniform).
                step = _Eval(
                  substituteLevelParams(dataDecl.sort, levels),
                  extended,
                );
              } else {
                // TConstr head: result is
                // VData(dataName, paramVals ++ resultIndexVals),
                // where paramVals are the first params.length entries
                // of `extended` (innermost-first in env; outermost-
                // first as arg order) and resultIndexVals come from
                // evaluating each ctorDecl.resultIndices term under
                // `extended`.
                final paramCount = dataDecl.params.length;
                // extended has `args.length` values, innermost-first.
                // arg i was pushed at the i-th iteration, so it lives
                // at index (args.length - 1 - i) in the env. Read out
                // the first paramCount args (i = 0..paramCount-1).
                final paramVals = <Value>[
                  for (var i = 0; i < paramCount; i++)
                    extended.lookup(args.length - 1 - i),
                ];
                final resultIndexVals = <Value>[
                  for (final t in ctorDecl.resultIndices)
                    eval(substituteLevelParams(t, levels), extended),
                ];
                step = _YieldV(
                  VData(dataDecl.name, [
                    ...paramVals,
                    ...resultIndexVals,
                  ], levels: levels),
                );
              }
            } else {
              // Evaluate expected type of next arg under the extended
              // telescope env, then schedule its check.
              final nextExpected = eval(
                substituteLevelParams(
                  _indexTelescope(dataDecl, ctorDecl, nextIndex).type,
                  levels,
                ),
                extended,
              );
              stack.add(
                _InferIndAfterCheck(
                  dataDecl: dataDecl,
                  ctorDecl: ctorDecl,
                  ctx: ctx,
                  args: args,
                  index: nextIndex,
                  teleEnv: extended,
                  levels: levels,
                ),
              );
              step = _Check(ctx, args[nextIndex], nextExpected);
            }

          // --- check(TLam, VPi) sequencing ---

          case _CheckLamAnnotDone(
            :final ctx,
            :final annotTerm,
            :final body,
            :final piDom,
            :final piCod,
            :final expected,
          ):
            // `value` is the annotation's type. It must be a sort
            // (Prop or Type n). Then evaluate the annotation term
            // itself so we can subtype-compare it against the Pi's
            // domain contravariantly.
            if (_asSort(value) == null) throw NotAType(value);
            stack.add(_CheckLamAnnotV(ctx, body, piDom, piCod, expected));
            step = _Eval(annotTerm, ctx.env);

          case _CheckLamAnnotV(
            :final ctx,
            :final body,
            :final piDom,
            :final piCod,
            :final expected,
          ):
            // `value` is the evaluated annotation. Schedule
            // subtype(piDom, annotV), contravariant. On success, we
            // descend into the body with bodyCtx extended with piDom.
            stack.add(
              _CheckLamAnnotSubtype(ctx, body, piDom, piCod, value, expected),
            );
            step = _Subtype(piDom, value, ctx.level);

          case _CheckLamOpenedCod(:final bodyCtx, :final body, :final expected):
            // `value` is the opened codomain. Check the body against it.
            // The check will yield `value` on success; we need to yield
            // `expected` (the original Pi) as the check's top-level
            // success value. So wrap the whole check in a frame that
            // replaces the final yield.
            stack.add(_CheckSuccessYield(expected));
            step = _Check(bodyCtx, body, value);

          // --- check fallback sequencing ---

          case _CheckFallbackGotType(:final level, :final expected):
            // `value` is the inferred type. Use subtype (not strict
            // conv) so cumulativity lets `Type n` flow into a context
            // expecting `Type m` when n ≤ m. See SPEC §8.3.
            stack.add(_CheckFallbackConvResult(value, expected, level));
            step = _Subtype(value, expected, level);

          case _CheckSuccessYield(:final expected):
            // A successful check in a nested position has just yielded
            // its expected value; replace it with ours and continue.
            step = _YieldV(expected);

          case _InferMatchAfterMotive(:final ctx, :final matchTerm):
            // `value` is the motiveV. Re-dispatch as _Check against
            // motiveV, that runs the full arm-checking machinery and
            // ultimately yields motiveV back, which is what the
            // enclosing infer chain consumes.
            step = _Check(ctx, matchTerm, value);

          case _RecCollectIH(
            :final method,
            :final dataDecl,
            :final ctorDecl,
            :final headSpine,
            :final scrutArgs,
            :final paramCount,
            :final subArgIndex,
            :final methodArgs,
            :final ihs,
            :final block,
            :final motiveSorts,
            :final memberIndex,
            :final blockParams,
            :final blockMotives,
            :final blockMethods,
            :final blockLevels,
          ):
            // `value` is the IH for ctor-arg [subArgIndex] (the
            // recursive call's result). Accumulate and look for the
            // next recursive arg.
            ihs.add(value);
            // For Pi-typed recursive args (e.g. `f : (y: A) -> R y x -> Acc`),
            // transform the IH into a lambda: (y) -> (r) -> VRec (f y r).
            // Build a TLam chain, then evaluate to get a single VLam.
            if (subArgIndex >= 0) {
              final ctorArgType = ctorDecl.args[subArgIndex].type;
              if (ctorArgType is TPi) {
                Term base = ctorArgType;
                final piChain = <(String?, Term)>[];
                while (base is TPi) {
                  piChain.add((base.name, base.domain));
                  base = base.codomain;
                }
                if (piChain.isNotEmpty) {
                  final nPis = piChain.length;
                  // Build the IH as a TLam chain closed over the
                  // constructor telescope. The previous code evaluated
                  // the chain in ENil and built its body with neutrals
                  // at levels 0..nPis-1, which both discarded the
                  // telescope (unbound outer references) and collided
                  // with ambient binders at the iota site.
                  //
                  // Raw Pi domains are elaborated under the ctor-arg
                  // scope: params outermost, then prior ctor args. That
                  // scope extends the empty env in this order:
                  //   scrutArgs[0 .. teleLen-1]
                  // so lookup(0) is the last prior ctor arg, matching
                  // the domains' TBound(0). The new Pi binders are
                  // introduced by the TLam chain on top of this env,
                  // so a domain at chain position i sees its earlier
                  // binders at TBound(0..i-1) and the telescope at
                  // TBound(i..), exactly the raw term's indices.
                  final teleLen = paramCount + subArgIndex;
                  final outer =
                      block == null
                          ? headSpine
                          : _hasSharedMutualParams(block)
                          ? <Value>[
                            ...blockParams!,
                            ...blockMotives!,
                            ...blockMethods!,
                          ]
                          : <Value>[...blockMotives!, ...blockMethods!];
                  final headLen = outer.length;
                  // Keep the exact DataDecl instance so the recursor
                  // head in the IH body resolves to the same value
                  // identity. For a block head, every member's decl is
                  // kept by identity as well.
                  final registry = dataDecls ?? const <DataDecl>[];
                  final List<DataDecl> evalDataDecls;
                  if (block == null) {
                    evalDataDecls =
                        registry.any((d) => identical(d, dataDecl))
                            ? registry
                            : <DataDecl>[dataDecl, ...registry];
                  } else {
                    final missing = <DataDecl>[
                      for (final d in block)
                        if (!registry.any((r) => identical(r, d))) d,
                    ];
                    if (!missing.any((d) => identical(d, dataDecl)) &&
                        !registry.any((d) => identical(d, dataDecl))) {
                      missing.add(dataDecl);
                    }
                    evalDataDecls = <DataDecl>[...missing, ...registry];
                  }
                  Env chainEnv = ENil.withRegistries(
                    dataDecls: evalDataDecls,
                    topBindings:
                        topBindings ?? const <String, TopBindingEntry>{},
                  );
                  // f itself is outermost; the head spine sits outside
                  // the telescope, and the telescope is innermost so
                  // its raw TBound(0) is the last prior ctor arg.
                  final fDepth = nPis + teleLen + headLen;
                  chainEnv = chainEnv.extend(scrutArgs[teleLen]);
                  for (var h = headLen - 1; h >= 0; h--) {
                    chainEnv = chainEnv.extend(outer[h]);
                  }
                  for (var k = 0; k < teleLen; k++) {
                    chainEnv = chainEnv.extend(scrutArgs[k]);
                  }

                  // Body: head outer (f var_0 ... var_{nPis-1}),
                  // with the head rebuilt from the same spine values.
                  // A per-member arg rebuilds VRec; a block arg rebuilds
                  // the sibling VMutualRec at the argument's own member.
                  // The sibling's index arguments sit between the
                  // shared prefix (params and motives) and the methods;
                  // their raw terms already have the Pi binders and the
                  // constructor telescope at the same depths.
                  Term bodyTerm;
                  if (block == null) {
                    bodyTerm = TRec(dataDecl.name);
                    for (var h = 0; h < headLen; h++) {
                      bodyTerm = TApp(bodyTerm, TBound(nPis + teleLen + h));
                    }
                  } else if (_hasSharedMutualParams(block)) {
                    bodyTerm = TMutualRec(
                      _mutualMemberNames(block),
                      block[memberIndex!].name,
                      motiveSorts!,
                      _mutualBranches(block),
                    );
                    final prefixCount =
                        blockParams!.length + blockMotives!.length;
                    for (var h = 0; h < prefixCount; h++) {
                      bodyTerm = TApp(bodyTerm, TBound(nPis + teleLen + h));
                    }
                    final baseType = _mutualBaseType(ctorArgType);
                    if (baseType != null) {
                      for (final index in baseType.args.skip(
                        block[memberIndex].params.length,
                      )) {
                        bodyTerm = TApp(bodyTerm, index);
                      }
                    }
                    for (var h = prefixCount; h < headLen; h++) {
                      bodyTerm = TApp(bodyTerm, TBound(nPis + teleLen + h));
                    }
                  } else {
                    // Per-member sibling spine: motives and methods come
                    // first, followed by every base parameter and index
                    // argument. Raw base terms already see the Pi-chain
                    // binders and the owner's constructor telescope.
                    bodyTerm = TMutualRec(
                      _mutualMemberNames(block),
                      block[memberIndex!].name,
                      motiveSorts!,
                      _mutualBranches(block),
                      levels: blockLevels ?? const <Level>[],
                    );
                    for (var h = 0; h < headLen; h++) {
                      bodyTerm = TApp(bodyTerm, TBound(nPis + teleLen + h));
                    }
                    final baseType = _mutualBaseType(ctorArgType);
                    if (baseType != null) {
                      for (final arg in baseType.args) {
                        bodyTerm = TApp(bodyTerm, arg);
                      }
                    }
                  }
                  Term appliedF = TBound(fDepth);
                  // Arguments in source order: outermost Pi binder
                  // first, which is TBound(nPis-1) at the body.
                  for (var j = 0; j < nPis; j++) {
                    appliedF = TApp(appliedF, TBound(nPis - 1 - j));
                  }
                  bodyTerm = TApp(bodyTerm, appliedF);

                  // Wrap TLams innermost-first (piChain[nPis-1]
                  // innermost) so TBound(0) is the innermost binder.
                  for (var i = nPis - 1; i >= 0; i--) {
                    final (name, domain) = piChain[i];
                    bodyTerm = TLam(domain, bodyTerm, name: name);
                  }
                  ihs[ihs.length - 1] = eval(bodyTerm, chainEnv);
                }
              }
            }
            var nextJ = -1;
            for (var j = subArgIndex + 1; j < ctorDecl.args.length; j++) {
              final isRecursive =
                  block == null
                      ? _isRecursiveOccurrence(
                        dataDecl.name,
                        ctorDecl.args[j].type,
                      )
                      : _mutualRecursiveArgMember(
                            block,
                            ctorDecl.args[j].type,
                          ) !=
                          null;
              if (isRecursive) {
                nextJ = j;
                break;
              }
            }
            if (nextJ < 0) {
              // All IHs collected. Apply method to
              // [methodArgs..., ihs...].
              final allArgs = <Value>[...methodArgs, ...ihs];
              if (allArgs.isEmpty) {
                step = _YieldV(method);
              } else if (allArgs.length == 1) {
                step = _Apply(method, allArgs[0]);
              } else {
                stack.add(_ApplyChain(allArgs, 1));
                step = _Apply(method, allArgs[0]);
              }
            } else {
              // Schedule the next IH. The recursor head is the same
              // (head spine is fixed once the recursor is saturated).
              final int? nextMember =
                  block == null
                      ? null
                      : _mutualRecursiveArgMember(
                        block,
                        ctorDecl.args[nextJ].type,
                      );
              stack.add(
                _RecCollectIH(
                  method: method,
                  dataDecl: dataDecl,
                  ctorDecl: ctorDecl,
                  headSpine: headSpine,
                  scrutArgs: scrutArgs,
                  paramCount: paramCount,
                  subArgIndex: nextJ,
                  methodArgs: methodArgs,
                  ihs: ihs,
                  block: block,
                  motiveSorts: motiveSorts,
                  memberIndex: nextMember,
                  blockParams: blockParams,
                  blockMotives: blockMotives,
                  blockMethods: blockMethods,
                  blockLevels: blockLevels,
                ),
              );
              if (block == null) {
                step = _Apply(
                  VRec(dataDecl, headSpine),
                  scrutArgs[paramCount + nextJ],
                );
              } else if (_hasSharedMutualParams(block)) {
                final baseType = _mutualBaseType(ctorDecl.args[nextJ].type)!;
                final subIndices = _mutualSubIndices(
                  block[nextMember!],
                  baseType,
                  blockParams!,
                  scrutArgs.sublist(paramCount, paramCount + nextJ),
                  dataDecls,
                  topBindings,
                );
                final siblingSpine = <Value>[
                  ...blockParams,
                  ...blockMotives!,
                  ...subIndices,
                  ...blockMethods!,
                ];
                step = _Apply(
                  VMutualRec(block, nextMember, motiveSorts!, siblingSpine),
                  scrutArgs[paramCount + nextJ],
                );
              } else {
                final baseType = _mutualBaseType(ctorDecl.args[nextJ].type)!;
                final baseArgs = _mutualEvalBaseTerms(
                  baseType.args,
                  blockParams!,
                  scrutArgs.sublist(paramCount, paramCount + nextJ),
                  dataDecls,
                  topBindings,
                );
                final siblingSpine = <Value>[
                  ...blockMotives!,
                  ...blockMethods!,
                  ...baseArgs,
                ];
                step = _Apply(
                  VMutualRec(
                    block,
                    nextMember!,
                    motiveSorts!,
                    siblingSpine,
                    levels: blockLevels ?? const <Level>[],
                  ),
                  scrutArgs[paramCount + nextJ],
                );
              }
            }

          case _QMatchArmAfterEval(
            :final sv,
            :final mv,
            :final cases,
            :final env,
            :final level,
            :final builtArms,
            :final armIndex,
          ):
            // `value` is the evaluated body of arm [armIndex]. Now
            // quote it at the arm's extended depth.
            final arm = cases[armIndex];
            stack.add(
              _QMatchArmAfterQuote(
                sv: sv,
                mv: mv,
                cases: cases,
                env: env,
                level: level,
                builtArms: builtArms,
                armIndex: armIndex,
              ),
            );
            step = _Quote(value, level + arm.nBinders);

          case _CheckMatchScrutineeType(
            :final ctx,
            :final matchTerm,
            :final expected,
          ):
            // `value` is the scrutinee's inferred type. It must be a
            // VData(dataName, paramsV ++ indicesV); indices drive
            // index refinement for indexed families.
            if (value is! VData) {
              throw MatchScrutineeNotInductive(value);
            }
            final scrutineeData = ctx.lookupData(value.name);
            if (scrutineeData == null) {
              throw UnknownDataOrCtor(value.name);
            }
            // Invariant: every ctor arm in an elaborated TMatch belongs
            // to the scrutinee's data type. `_elabMatch` rejects the
            // monomorphic disagreement earlier as CtorMismatchInMatch.
            // This check covers a TMatch built outside `_elabMatch`, or
            // by a future path that does not perform that rejection: if
            // an arm does not belong to the scrutinee's data type, we
            // raise ScrutineeTypeMismatchesArm so callers can render a
            // crisp diagnostic pointing at the offending arm.
            for (final arm in matchTerm.cases) {
              if (arm.isWildcard) continue;
              var armCtorParentData = '';
              var foundInScrutinee = false;
              for (final c in scrutineeData.ctors) {
                if (c.name == arm.ctorName) {
                  foundInScrutinee = true;
                  break;
                }
              }
              if (foundInScrutinee) continue;
              // Find which inductive this ctor actually belongs to
              // (if any) so the diagnostic can name it.
              for (final d in ctx.env.dataDecls) {
                for (final c in d.ctors) {
                  if (c.name == arm.ctorName) {
                    armCtorParentData = d.name;
                    break;
                  }
                }
                if (armCtorParentData.isNotEmpty) break;
              }
              throw ScrutineeTypeMismatchesArm(
                arm.ctorName,
                armCtorParentData,
                scrutineeData.name,
                arm.span.isSynthetic ? null : arm.span,
              );
            }
            // SPEC §8.2 Prop-elim restriction + singleton exception.
            //
            // A match on a Prop-sorted inductive cannot in general
            // produce a Type-sorted result: combined with definitional
            // proof irrelevance (SPEC §8.2), distinct
            // proofs are def. equal, so distinct Type-valued computed
            // results would violate reflexivity.
            //
            // The singleton exception: Prop → Type is ADMITTED when
            // the inductive has ≤ 1 ctor AND that ctor has no
            // "informative" args. An arg is non-informative when its
            // type is itself Prop-sorted (proof-irrelevant, no runtime
            // data content). Params and indices don't count, they're
            // not in `ctor.args`. The rule is stated GENERALLY on the
            // data's shape, not by inductive name; `Eq`, `True`, `And`
            // all qualify structurally. `Or` (2 ctors), `Sigma[_, T]`
            // with a Type-sorted witness (informative arg) do not.
            //
            // When admitted, `Eq.rec`-style transport works: a Prop
            // proof eliminates into a Type-sorted motive because the
            // proof carries no runtime information (only 0 or 1
            // possible canonical shape, inhabiting at most one
            // equivalence class).
            if (scrutineeData.sort is TProp) {
              final expectedTerm = quote(ctx.level, expected);
              final expectedSort = infer(ctx, expectedTerm);
              if (expectedSort is! VProp) {
                // Would be Prop → Type elimination. Admit only if the
                // singleton exception applies.
                if (!_admitsSingletonElim(scrutineeData, ctx)) {
                  throw PropEliminationIntoType(
                    scrutineeData.name,
                    expectedSort,
                  );
                }
              }
            }

            // Extract the param values and the index values. For
            // non-indexed data, indicesV is empty and the coverage
            // check below reduces to the syntactic form already
            // guarded by elab.
            final paramCount = scrutineeData.params.length;
            final paramsV = value.args.sublist(0, paramCount);
            final indicesV = value.args.sublist(paramCount);

            // Coverage check for indexed families.
            //
            // Elab defers coverage on indexed data because the
            // scrutinee's index values are only visible here. A ctor
            // can be omitted from the arms if it is PROVABLY
            // unreachable under the scrutinee's indices, using
            // first-order ctor-head clash at corresponding index
            // positions. Reachable uncovered ctors → a check error.
            //
            // For non-indexed data, indexing is empty and this loop
            // is a no-op (elab already caught syntactic coverage).
            //
            // Wildcard arm absorbs any uncovered ctors.
            final hasWildcard = matchTerm.cases.any((c) => c.isWildcard);
            if (!hasWildcard && indicesV.isNotEmpty) {
              final armCtorNames = <String>{
                for (final c in matchTerm.cases)
                  if (!c.isWildcard) c.ctorName,
              };
              final reachableMissing = <String>[];
              for (final c in scrutineeData.ctors) {
                if (armCtorNames.contains(c.name)) continue;
                // Compute the ctor's result indices under a telescope
                // env made of paramsV + fresh neutrals for its args.
                // Then pairwise-check unifiability with indicesV.
                if (_ctorReachable(
                  scrutineeData,
                  c,
                  paramsV,
                  indicesV,
                  ctx.level,
                )) {
                  reachableMissing.add(c.name);
                }
              }
              if (reachableMissing.isNotEmpty) {
                throw IndexedMatchNotExhaustive(
                  scrutineeData.name,
                  reachableMissing,
                );
              }
            }

            // Honor an explicit motive (non-indexed case): the motive
            // is a type (viewed as the constant function `_ => motive`).
            // Evaluate it and check convertibility with `expected`. If
            // they disagree, the user claimed a return type the
            // surrounding context doesn't want, that's a TypeMismatch.
            // (Indexed families would instead apply the motive to the
            // scrutinee and its indices and compare via unification.)
            final matchMotive = matchTerm.motive;
            if (matchMotive != null) {
              final motiveV = eval(matchMotive, ctx.env);
              // For non-indexed data, the motive should be a type
              // (VType / VProp / VData / VPi whose head is Type-valued).
              // Treat the motive as the constant function's result
              // type and check convertibility with expected.
              final convResult = conv(
                ctx.level,
                motiveV,
                expected,
                dataDecls: ctx.dataDecls,
                metas: ctx.metas,
                topBindings: ctx.env.topBindings,
              );
              if (convResult is ConvMismatch) {
                throw TypeMismatch(
                  motiveV,
                  expected,
                  convResult,
                  level: ctx.level,
                );
              }
            }

            // Kick off arm-by-arm checking starting at index 0.
            if (matchTerm.cases.isEmpty) {
              // An empty match on a data type with zero ctors is valid
              // (unreachable code). Yield expected.
              step = _YieldV(expected);
            } else {
              step = _checkMatchArmStep(
                ctx,
                matchTerm,
                scrutineeData,
                paramsV,
                indicesV,
                0,
                expected,
                stack,
              );
            }

          case _CheckMatchArm(
            :final ctx,
            :final matchTerm,
            :final dataDecl,
            :final paramsV,
            :final indicesV,
            :final armIndex,
            :final expected,
          ):
            // The arm at `armIndex` just finished checking. Advance.
            final nextIndex = armIndex + 1;
            if (nextIndex >= matchTerm.cases.length) {
              // All arms checked. Yield expected.
              step = _YieldV(expected);
            } else {
              step = _checkMatchArmStep(
                ctx,
                matchTerm,
                dataDecl,
                paramsV,
                indicesV,
                nextIndex,
                expected,
                stack,
              );
            }

          case _InferMatchNullScrutineeType(:final ctx, :final matchTerm):
            // `value` is the scrutinee's inferred type. Null-motive
            // inference is admitted only for a non-indexed data type.
            if (value is! VData) {
              throw MatchScrutineeNotInductive(value);
            }
            final dataDecl = ctx.lookupData(value.name);
            if (dataDecl == null) {
              throw UnknownDataOrCtor(value.name);
            }
            if (dataDecl.indices.isNotEmpty) {
              throw const MatchMotiveRequired();
            }
            final paramCount = dataDecl.params.length;
            if (value.args.length < paramCount) {
              throw const MatchMotiveRequired();
            }
            final paramsV = value.args.sublist(0, paramCount);
            final indicesV = value.args.sublist(paramCount);
            final arm = matchTerm.cases.first;
            var armCtx = ctx;
            var nBinders = 0;
            if (!arm.isWildcard) {
              CtorDecl? ctorDecl;
              for (final c in dataDecl.ctors) {
                if (c.name == arm.ctorName) {
                  ctorDecl = c;
                  break;
                }
              }
              if (ctorDecl == null) {
                throw StateError(
                  'match: arm ctor "${arm.ctorName}" not registered in '
                  '${dataDecl.name}',
                );
              }
              var teleEnv = _teleEnvFor(ctx);
              for (var i = 0; i < paramsV.length; i++) {
                teleEnv = teleEnv.extend(paramsV[i]);
              }
              for (var j = 0; j < ctorDecl.args.length; j++) {
                final argTypeV = eval(ctorDecl.args[j].type, teleEnv);
                armCtx = armCtx.extend(argTypeV);
                teleEnv = teleEnv.extend(VNeutral(NVar(armCtx.level - 1)));
              }
              nBinders = ctorDecl.args.length;
            }
            stack.add(
              _InferMatchFirstArmType(
                ctx: ctx,
                matchTerm: matchTerm,
                dataDecl: dataDecl,
                paramsV: paramsV,
                indicesV: indicesV,
                nBinders: nBinders,
              ),
            );
            step = _Infer(armCtx, arm.body);

          case _InferMatchFirstArmType(
            :final ctx,
            :final matchTerm,
            :final dataDecl,
            :final paramsV,
            :final indicesV,
            :final nBinders,
          ):
            // `value` is the first arm's body type. A type that
            // mentions one of the arm binders belongs to a dependent
            // match; it cannot be yielded in the outer context.
            if (nBinders > 0) {
              final quoted = quote(ctx.level + nBinders, value);
              if (_termMentionsArmBinder(quoted, nBinders)) {
                throw const MatchMotiveRequired();
              }
            }
            if (matchTerm.cases.length <= 1) {
              step = _YieldV(value);
            } else {
              step = _checkMatchArmStep(
                ctx,
                matchTerm,
                dataDecl,
                paramsV,
                indicesV,
                1,
                value,
                stack,
              );
            }

          // --- quotient infer _YieldV handlers ---

          case _InferQuotHaveCarrierType(
            :final ctx,
            :final carrier,
            :final relation,
            :final sort,
          ):
            final carrierSort = _asSort(value);
            if (carrierSort == null) throw NotAType(value);
            final storedSort = _quotSortValue(sort, metas);
            if (!_sortValuesEqual(storedSort, value, metas)) {
              final got = _materializeSortValue(storedSort, metas);
              final expectedSort = _materializeSortValue(value, metas);
              throw TypeMismatch(
                got,
                expectedSort,
                ConvMismatch(got, expectedSort),
                level: ctx.level,
              );
            }
            stack.add(_InferQuotHaveCarrierV(ctx, relation, sort, carrierSort));
            step = _Eval(carrier, ctx.env);

          case _InferQuotHaveCarrierV(
            :final ctx,
            :final relation,
            :final sort,
            :final carrierSort,
          ):
            stack.add(
              _InferQuotAfterCarrierQuote(
                ctx,
                relation,
                sort,
                carrierSort,
                value,
              ),
            );
            step = _Quote(value, ctx.level);

          case _InferQuotAfterRelationCheck(:final carrierSort):
            step = _YieldV(_sortToValue(carrierSort));

          case _QPiCod():
          case _QPiBuild():
          case _QPiBuildNormal():
          case _QLamBody():
          case _QLamBuild():
          case _QAppArg():
          case _QAppBuild():
          case _QDataArg():
          case _QConstrArg():
          case _QMatchAfterScrutinee():
          case _QMatchBuild():
          case _QQuotRelation():
          case _QQuotBuild():
          case _QQuotMk():
          case _QQuotLiftProof():
          case _QQuotLiftBuild():
          case _QQuotSoundRhs():
          case _QQuotSoundProof():
          case _QQuotSoundBuild():
          case _QQuotIndProof():
          case _QQuotIndBuild():
          case _QMatchArmAfterQuote():
          case _ConvThen():
          case _ConvThenOpen():
          case _ConvMergePending():
          case _InferLamHaveBodyTerm():
          case _CheckFallbackConvResult():
          case _CheckLamAnnotSubtype():
          case _InferQuotAfterCarrierQuote():
            throw StateError(
              'internal: _YieldV on term/conv-expecting frame '
              '${frame.runtimeType}. This indicates a bug in the '
              'driver, a value has been produced where a term or '
              'conv-result was expected.',
            );
        }

      // -----------------------------------------------------------------
      // _YieldT: a term has been produced; dispatch on the top frame.
      // -----------------------------------------------------------------
      case _YieldT(:final term):
        if (stack.isEmpty) {
          return term;
        }
        final frame = stack.removeLast();
        switch (frame) {
          case _QPiCod(
            :final codomain,
            :final level,
            :final nameHint,
            :final icit,
          ):
            // We just quoted the domain. Now open the codomain and quote
            // the result at level+1. We push _QPiBuild(domain) so the
            // final TPi is built after the codomain term arrives, and
            // _QuoteAt(level+1) so the post-eval value transitions back
            // into quote mode in-loop (no Dart recursion).
            stack.add(_QPiBuild(term, nameHint, icit));
            stack.add(_QuoteAt(level + 1));
            final freshNVar = VNeutral(NVar(level));
            try {
              step = _Eval(codomain.body, codomain.env.extend(freshNVar));
            } catch (_) {
              try {
                var fallbackEnv =
                    ENil.withRegistries(
                          dataDecls: codomain.env.dataDecls,
                          topBindings: codomain.env.topBindings,
                        )
                        as Env;
                for (var j = 0; j < level; j++) {
                  fallbackEnv = fallbackEnv.extend(VNeutral(NVar(j)));
                }
                step = _Eval(codomain.body, fallbackEnv.extend(freshNVar));
              } catch (x2) {
                rethrow;
              }
            }

          case _QPiBuild(:final domain, :final nameHint, :final icit):
            step = _YieldT(TPi(domain, term, name: nameHint, icit: icit));

          case _QPiBuildNormal(
            :final codomainTerm,
            :final nameHint,
            :final icit,
          ):
            // Domain has just been quoted (term = domain). Reuse the
            // closure's already-normal body directly as the codomain.
            step = _YieldT(TPi(term, codomainTerm, name: nameHint, icit: icit));

          case _QLamBody(
            :final body,
            :final level,
            :final nameHint,
            :final icit,
          ):
            stack.add(_QLamBuild(term, nameHint, icit));
            stack.add(_QuoteAt(level + 1));
            final freshNVar = VNeutral(NVar(level));
            try {
              step = _Eval(body.body, body.env.extend(freshNVar));
            } catch (_) {
              try {
                var fallbackEnv =
                    ENil.withRegistries(
                          dataDecls: body.env.dataDecls,
                          topBindings: body.env.topBindings,
                        )
                        as Env;
                for (var j = 0; j < level; j++) {
                  fallbackEnv = fallbackEnv.extend(VNeutral(NVar(j)));
                }
                step = _Eval(body.body, fallbackEnv.extend(freshNVar));
              } catch (x2) {
                rethrow;
              }
            }

          case _QLamBuild(:final domain, :final nameHint, :final icit):
            step = _YieldT(TLam(domain, term, name: nameHint, icit: icit));

          case _QAppArg(:final arg, :final level):
            stack.add(_QAppBuild(term));
            step = _Quote(arg, level);

          case _QAppBuild(:final fn):
            step = _YieldT(TApp(fn, term));

          case _QDataArg(
            :final name,
            :final collected,
            :final args,
            :final nextIndex,
            :final level,
            :final levels,
          ):
            collected.add(term);
            if (nextIndex == args.length) {
              step = _YieldT(TData(name, collected, levels: levels));
            } else {
              stack.add(
                _QDataArg(name, collected, args, nextIndex + 1, level, levels),
              );
              step = _Quote(args[nextIndex], level);
            }

          case _QConstrArg(
            :final dataName,
            :final ctorName,
            :final collected,
            :final args,
            :final nextIndex,
            :final level,
            :final levels,
          ):
            collected.add(term);
            if (nextIndex == args.length) {
              step = _YieldT(
                TConstr(dataName, ctorName, collected, levels: levels),
              );
            } else {
              stack.add(
                _QConstrArg(
                  dataName,
                  ctorName,
                  collected,
                  args,
                  nextIndex + 1,
                  level,
                  levels,
                ),
              );
              step = _Quote(args[nextIndex], level);
            }

          case _QMatchArmAfterQuote(
            :final sv,
            :final mv,
            :final cases,
            :final env,
            :final level,
            :final builtArms,
            :final armIndex,
          ):
            // `term` = quoted body of arm [armIndex]. Accumulate, advance.
            final arm = cases[armIndex];
            builtArms.add(
              TMatchCase(
                arm.ctorName,
                arm.nBinders,
                term,
                arm.binderNames,
                span: arm.span,
              ),
            );
            final nextIndex = armIndex + 1;
            if (nextIndex >= cases.length) {
              // All arms built. Transition to scrutinee quoting.
              stack.add(_QMatchAfterScrutinee(mv, builtArms, level));
              step = _Quote(sv, level);
            } else {
              // Kick off arm [nextIndex]'s body evaluation.
              final nextArm = cases[nextIndex];
              var armEnv = env;
              for (var i = 0; i < nextArm.nBinders; i++) {
                armEnv = armEnv.extend(VNeutral(NVar(level + i)));
              }
              stack.add(
                _QMatchArmAfterEval(
                  sv: sv,
                  mv: mv,
                  cases: cases,
                  env: env,
                  level: level,
                  builtArms: builtArms,
                  armIndex: nextIndex,
                ),
              );
              step = _Eval(nextArm.body, armEnv);
            }

          case _QMatchAfterScrutinee(
            :final motiveV,
            :final caseTerms,
            :final level,
          ):
            // `term` = scrutineeT.
            if (motiveV == null) {
              // Null motive round-trips as null; no motive quoting
              // needed.
              step = _YieldT(TMatch(term, null, caseTerms));
            } else {
              // Schedule motive quoting, then assemble in [_QMatchBuild].
              stack.add(_QMatchBuild(term, caseTerms));
              step = _Quote(motiveV, level);
            }

          case _QMatchBuild(:final scrutineeT, :final caseTerms):
            // `term` = motiveT.
            step = _YieldT(TMatch(scrutineeT, term, caseTerms));

          case _QQuotRelation(:final relation, :final level, :final sortTerm):
            stack.add(_QQuotBuild(term, sortTerm));
            step = _Quote(relation, level);

          case _QQuotBuild(:final carrier, :final sortTerm):
            step = _YieldT(TQuot(carrier, term, sortTerm));

          case _QQuotMk(:final sortTerm):
            step = _YieldT(TQuotMk(term, sortTerm));

          case _QQuotLiftProof(:final proof, :final level):
            stack.add(_QQuotLiftBuild(term));
            step = _Quote(proof, level);

          case _QQuotLiftBuild(:final fn):
            step = _YieldT(TQuotLift(fn, term));

          case _QQuotSoundRhs(:final rhs, :final proof, :final level):
            // `term` = lhsT.
            stack.add(_QQuotSoundProof(term, proof, level));
            step = _Quote(rhs, level);

          case _QQuotSoundProof(:final lhs, :final proof, :final level):
            // `term` = rhsT.
            stack.add(_QQuotSoundBuild(lhs, term));
            step = _Quote(proof, level);

          case _QQuotSoundBuild(:final lhs, :final rhs):
            step = _YieldT(TQuotSound(lhs, rhs, term));

          case _QQuotIndProof(:final proof, :final level):
            stack.add(_QQuotIndBuild(term));
            step = _Quote(proof, level);

          case _QQuotIndBuild(:final motive):
            step = _YieldT(TQuotInd(motive, term));

          case _InferQuotAfterCarrierQuote(
            :final ctx,
            :final relation,
            sort: _,
            :final carrierSort,
            :final carrier,
          ):
            // The relation must be a relation: `A -> A -> Prop`.
            stack.add(_InferQuotAfterRelationCheck(carrierSort));
            step = _Check(ctx, relation, quotRelationType(ctx, carrier));

          // --- check/infer T-consuming frames ---

          case _InferLamHaveBodyTerm(:final env, :final domV, :final nameHint):
            // `term` was produced by _Quote at level `env.depth + 1`,
            // so it's already in normal form under the closure's
            // extended env. Mark the Closure so a subsequent _Quote
            // can skip the open/eval/quote round-trip that would
            // otherwise make the enclosing `infer TLam` chain
            // quadratic.
            assert(
              _maxTBoundIndex(term) <= env.depth,
              '_InferLamHaveBodyTerm: bodyIsNormal term contains '
              'TBound index exceeding env depth ${env.depth}',
            );
            step = _YieldV(
              VPi(domV, Closure(env, term, bodyIsNormal: true), name: nameHint),
            );

          case _EvalArg():
          case _ApplyFn():
          case _ApplyArg():
          case _BuildLam():
          case _BuildPi():
          case _BuildData():
          case _BuildConstr():
          case _QuoteAt():
          case _ConvPairLeft():
          case _ConvPairRight():
          case _ConvThen():
          case _ConvThenOpen():
          case _ConvMergePending():
          case _InferPiHaveDomType():
          case _InferPiHaveDomV():
          case _InferPiHaveCodType():
          case _InferAppHaveFnType():
          case _InferAppHaveCheck():
          case _InferAppHaveArgV():
          case _InferLamHaveDomType():
          case _InferLamHaveDomV():
          case _InferLamHaveBodyType():
          case _LetHaveDomType():
          case _LetHaveDomV():
          case _LetHaveCheck():
          case _LetHaveBoundV():
          case _InferIndAfterCheck():
          case _InferIndAfterEval():
          case _ApplyChain():
          case _EvalLetBody():
          case _MatchAfterScrutinee():
          case _MatchDispatch():
          case _CheckLamAnnotDone():
          case _CheckLamAnnotV():
          case _CheckLamAnnotSubtype():
          case _CheckLamOpenedCod():
          case _CheckFallbackGotType():
          case _CheckFallbackConvResult():
          case _CheckSuccessYield():
          case _CheckMatchScrutineeType():
          case _CheckMatchArm():
          case _InferMatchAfterMotive():
          case _InferMatchNullScrutineeType():
          case _InferMatchFirstArmType():
          case _QMatchArmAfterEval():
          case _RecCollectIH():
          case _EvalProj():
          case _InferProjFieldType():
          case _EvalQuot():
          case _EvalQuotMk():
          case _EvalQuotLift():
          case _EvalQuotInd():
          case _EvalQuotSound():
          case _InferQuotHaveCarrierType():
          case _InferQuotHaveCarrierV():
          case _InferQuotAfterRelationCheck():
            throw StateError(
              'internal: _YieldT on value/conv-expecting frame '
              '${frame.runtimeType}. This indicates a bug in the '
              'driver, a term has been produced where a value or '
              'conv-result was expected.',
            );
        }

      // -----------------------------------------------------------------
      // _YieldC: a ConvResult has been produced; dispatch on the top frame.
      //
      // Conv frames implement sequential AND: if the delivered result is
      // a mismatch, they propagate it unchanged (short-circuiting any
      // further comparisons in the chain). If it is Ok, they run their
      // next comparison step.
      // -----------------------------------------------------------------
      case _YieldC(:final result):
        if (stack.isEmpty) {
          return result;
        }
        final frame = stack.removeLast();
        switch (frame) {
          case _ConvThen(:final then):
            if (result is ConvMismatch) {
              step = _YieldC(result);
            } else {
              if (result is ConvPostponed) {
                stack.add(_ConvMergePending(result));
              }
              step = then;
            }

          case _ConvMergePending(:final pending):
            if (result is ConvMismatch) {
              step = _YieldC(result);
            } else {
              step = _YieldC(pending);
            }

          case _ConvThenOpen(
            :final leftV,
            :final rightV,
            :final level,
            :final asSubtype,
          ):
            if (result is ConvMismatch) {
              step = _YieldC(result);
            } else {
              // Domains matched or were postponed. Always open both sides
              // with a fresh neutral at `level` and compare the bodies at
              // `level+1`; a later mismatch must dominate the postponed
              // obligation, which is yielded only after the body
              // comparison succeeds. The asSubtype flag determines
              // whether the final body comparison is strict conv or
              // cumulativity-aware subtype.
              if (result is ConvPostponed) {
                stack.add(_ConvMergePending(result));
              }
              final fresh = VNeutral(NVar(level));
              stack.add(
                _ConvPairLeft(rightV, fresh, level + 1, asSubtype: asSubtype),
              );
              step = _Apply(leftV, fresh);
            }

          // --- check C-consuming frame ---

          case _CheckFallbackConvResult(
            :final got,
            :final expected,
            :final level,
          ):
            if (result is ConvMismatch) {
              throw TypeMismatch(got, expected, result, level: level);
            }
            // ConvOk or a recorded postponement: the term is accepted
            // under any recorded obligation. Yield expected.
            step = _YieldV(expected);

          case _CheckLamAnnotSubtype(
            :final ctx,
            :final body,
            :final piDom,
            :final piCod,
            :final annotV,
            :final expected,
          ):
            // The contravariant domain check just finished.
            if (result is ConvMismatch) {
              throw TypeMismatch(annotV, piDom, result, level: ctx.level);
            }
            // OK (or recorded postponement): descend into the body.
            // Extend ctx with piDom (NOT annotV): the body will see the
            // tighter type the caller promises, which is a subtype of
            // what the annotation claimed to accept.
            final fresh = VNeutral(NVar(ctx.level));
            final bodyCtx = ctx.extend(piDom);
            stack.add(_CheckLamOpenedCod(bodyCtx, body, expected));
            step = _Apply(VLam(piDom, piCod), fresh);

          case _EvalArg():
          case _ApplyFn():
          case _ApplyArg():
          case _BuildLam():
          case _BuildPi():
          case _BuildData():
          case _BuildConstr():
          case _QuoteAt():
          case _ConvPairLeft():
          case _ConvPairRight():
          case _QPiCod():
          case _QPiBuild():
          case _QPiBuildNormal():
          case _QLamBody():
          case _QLamBuild():
          case _QAppArg():
          case _QAppBuild():
          case _QDataArg():
          case _QConstrArg():
          case _QMatchAfterScrutinee():
          case _QMatchBuild():
          case _QQuotRelation():
          case _QQuotBuild():
          case _QQuotMk():
          case _QQuotLiftProof():
          case _QQuotLiftBuild():
          case _QMatchArmAfterEval():
          case _QMatchArmAfterQuote():
          case _RecCollectIH():
          case _EvalProj():
          case _InferProjFieldType():
          case _EvalQuot():
          case _EvalQuotMk():
          case _EvalQuotLift():
          case _EvalQuotInd():
          case _EvalQuotSound():
          case _QQuotSoundRhs():
          case _QQuotSoundProof():
          case _QQuotSoundBuild():
          case _QQuotIndProof():
          case _QQuotIndBuild():
          case _InferPiHaveDomType():
          case _InferPiHaveDomV():
          case _InferPiHaveCodType():
          case _InferAppHaveFnType():
          case _InferAppHaveCheck():
          case _InferAppHaveArgV():
          case _InferLamHaveDomType():
          case _InferLamHaveDomV():
          case _InferLamHaveBodyType():
          case _InferLamHaveBodyTerm():
          case _LetHaveDomType():
          case _LetHaveDomV():
          case _LetHaveCheck():
          case _LetHaveBoundV():
          case _InferIndAfterCheck():
          case _InferIndAfterEval():
          case _ApplyChain():
          case _EvalLetBody():
          case _MatchAfterScrutinee():
          case _MatchDispatch():
          case _CheckLamAnnotDone():
          case _CheckLamAnnotV():
          case _CheckLamOpenedCod():
          case _CheckFallbackGotType():
          case _CheckSuccessYield():
          case _CheckMatchScrutineeType():
          case _CheckMatchArm():
          case _InferMatchAfterMotive():
          case _InferMatchNullScrutineeType():
          case _InferMatchFirstArmType():
          case _InferQuotHaveCarrierType():
          case _InferQuotHaveCarrierV():
          case _InferQuotAfterCarrierQuote():
          case _InferQuotAfterRelationCheck():
            throw StateError(
              'internal: _YieldC on non-conv frame '
              '${frame.runtimeType}. This indicates a bug in the '
              'driver, a conv-result has been produced where a value '
              'or term was expected.',
            );
        }
    }
  }
}

// ===========================================================================
// Level normalization and comparison (universe polymorphism).
// ===========================================================================

/// Normalize a level expression to its canonical max-plus form.
Level _normalizeLevel(Level l) => normalizeLevel(l);

/// Structural `a >= b` on normalized levels. For cumulativity in _Subtype.
bool _levelGte(Level a, Level b) => levelLeq(b, a);

/// Strict `l1 == l2` on normalized levels. For strict equality in _Conv.
bool _levelEq(Level a, Level b) => levelEq(a, b);

// ===========================================================================
// Sort helpers (internal).
//
// In CIC with Prop, a "sort" is either Prop or Type n. A sealed
// [_Sort] type makes dispatch explicit and prevents accidental
// arithmetic on the Prop case (which an integer-level encoding would
// admit).
// ===========================================================================

/// A universe sort: [_Prop], [_SProp], or [_TypeN].
sealed class _Sort {
  const _Sort();
}

final class _Prop extends _Sort {
  const _Prop();
}

final class _SProp extends _Sort {
  const _SProp();
}

final class _TypeN extends _Sort {
  final Level level;
  const _TypeN(this.level);
}

const _Prop _propSort = _Prop();
const _SProp _sPropSort = _SProp();

/// Read a sort from a Value, or null if it isn't one.
///
/// Returns a [_Sort] for [VSProp], [VProp] or [VType(n)]; null for
/// any other shape (a user-facing `NotAType` condition).
_Sort? _asSort(Value v) => switch (v) {
  VSProp() => _sPropSort,
  VProp() => _propSort,
  VType(:final level) => _TypeN(level),
  _ => null,
};

/// Convert a [_Sort] to its [Value] representation.
Value _sortToValue(_Sort s) => switch (s) {
  _SProp() => const VSProp(),
  _Prop() => const VProp(),
  _TypeN(:final level) => VType(level),
};

/// Evaluate a stored quotient sort term to its value.
Value _quotSortValue(Term sort, MetaContext? metas) => switch (sort) {
  TType(:final level) => VType(_materializeLevel(level, metas)),
  TProp() => const VProp(),
  TSProp() => const VSProp(),
  _ => throw StateError('quotient sort is not a sort: $sort'),
};

/// Materialize the level in a quotient sort value.
Value _materializeSortValue(Value sort, MetaContext? metas) => switch (sort) {
  VType(:final level) => VType(_materializeLevel(level, metas)),
  VProp() || VSProp() => sort,
  _ => sort,
};

/// Whether two quotient sort values are the same sort at the same level.
bool _sortValuesEqual(Value a, Value b, MetaContext? metas) {
  final left = _materializeSortValue(a, metas);
  final right = _materializeSortValue(b, metas);
  return switch ((left, right)) {
    (VType(level: final l1), VType(level: final l2)) => levelEq(l1, l2),
    (VProp(), VProp()) => true,
    (VSProp(), VSProp()) => true,
    _ => false,
  };
}

/// Quote a quotient sort value back to its term form.
Term quotSortValueTerm(Value sort, {MetaContext? metas}) => switch (sort) {
  VType(:final level) => TType(_materializeLevel(level, metas)),
  VProp() => const TProp(),
  VSProp() => const TSProp(),
  _ => throw StateError('quotient sort value is not a sort: $sort'),
};

/// Classify whether a [Term] that sits as a type in a given `env`
/// resolves to a `Prop`-sorted type. Used by Prop-irrelevance: when
/// both values at a conv mismatch have types whose sort is `Prop`,
/// SPEC §8.2 admits the conversion.
///
/// Walks the term structurally without re-entering the driver, pure
/// classification, no `eval` / `apply` / `quote` calls. On unresolved
/// or unclassifiable shapes (free variables, stuck terms, top-level
/// refs we can't resolve), returns false conservatively. Irrelevance
/// declining just means structural mismatch is returned as before;
/// no soundness loss.
///
///   * `TProp` → false. Prop itself is a Type-1 sort, not a Prop-
///     sorted type, if a value has type `Prop`, it IS a proposition,
///     and irrelevance must not fire on proposition equality.
///   * `TData(name, _)` → true iff the registered data's sort is TProp.
///   * `TPi(_, body)` → recurse on `body`. A Pi's sort is Prop iff
///     its codomain's sort is Prop (impredicative-Prop PTS rule).
///   * Everything else (TApp, TBound, TTop, TRec, TMatch, TLam, TLet,
///     TType, TConstr) → false. These either aren't well-formed types
///     at the classification site, or need context we don't thread.
bool _isPropSortedTerm(Term t, List<DataDecl> dataDecls) {
  while (true) {
    switch (t) {
      case TPi(:final codomain):
        t = codomain;
        continue;
      case TData(:final name):
        for (final d in dataDecls) {
          if (d.name == name) return d.sort is TProp;
        }
        return false;
      case TQuot(:final sort):
        return sort is TProp;
      default:
        return false;
    }
  }
}

/// Convert a declared data sort (always `TType(n)` or `TProp`) to its
/// `Value` form without re-entering the driver. The registry records
/// only these two shapes; anything else is a registry-construction
/// bug caught at decl time.
Value _sortTermToValue(Term sort) => switch (sort) {
  TType(:final level) => VType(level),
  TProp() => const VProp(),
  TSProp() => const VSProp(),
  _ => throw StateError('data sort is neither TType, TProp, nor TSProp: $sort'),
};

/// Infer the type of a `Value` well enough to classify its sort,
/// without re-entering the driver. Returns a Value representing the
/// type, or `null` when the type cannot be determined from the value
/// and the provided [dataDecls] alone.
///
/// Used by the Prop-irrelevance check at conv mismatch sites. The
/// returned Value only needs to be a suitable input to
/// [_isPropSorted]; any value shape outside {VProp, VType, VPi, VData,
/// VProofType} is "unclassifiable" for irrelevance purposes and returns null.
///
/// - `VType(n) → VType(n+1)`.
/// - `VProp → VType(1)` (Prop : Type 1, SPEC §8.2).
/// - `VSProp → VType(1)` (SProp : Type 1).
/// - `VPi` → computed from codomain-Term classification (we don't
///   need the type's exact value, only its Prop-/SProp-ness; callers
///   test that directly via [_isPropSorted] / [_isSPropSorted]).
/// - `VData(name, _) → dataDecl.sort` resolved against the registry.
/// - `VConstr(dataName, …) → dataDecl.sort` of the parent data
///   (ctors live in the data's sort; params/indices don't matter
///   for sort classification).
/// - `VQuotSound → VProofType`, the `Prop`-sorted sentinel for the equality
///   proposition it inhabits.
/// - `VRec`, `VLam`, `VMatch`, `VNeutral` → null. These either need
///   ctx (for binder / topBinding resolution) or don't admit a
///   direct classification at the registry level.
Value? _inferValueType(Value v, List<DataDecl> dataDecls) {
  switch (v) {
    case VLazy():
      return _inferValueType(v.force(), dataDecls);
    case VType(:final level):
      return VType(_normalizeLevel(LSucc(level)));
    case VUnknown():
      // The type of an unknown value is unknown; irrelevance below
      // treats it conservatively.
      return const VUnknown();
    case VProp():
      return _vType1;
    case VSProp():
      return _vType1;
    case VPi():
      // For irrelevance, we don't need the Pi's exact sort as a value,
      // we only need to know whether the Pi is Prop- or SProp-sorted.
      // Return a sentinel Value whose classification mirrors the Pi's:
      // we walk the body as a Term.
      //
      // Rather than compute `_piSort(...)` here (which would require
      // re-entering the driver to evaluate sub-terms), we pre-classify
      // via the term walker. If the body is Prop-sorted, return VProp
      // (sentinel); if SProp-sorted, return VSProp; otherwise Type 0.
      //
      // See `_vSortTypeSentinel`: the level is irrelevant here, both
      // callers only ask whether the value is Prop- or SProp-sorted.
      final codBody = v.codomain.body;
      final codDecls = v.codomain.env.dataDecls;
      if (_isPropSortedTerm(codBody, codDecls)) return const VProp();
      if (_isSPropSortedTerm(codBody, codDecls)) return const VSProp();
      return _vSortTypeSentinel;
    case VData(:final name):
      // The type of a VData (an inductive type applied to its args) is
      // the inductive's declared SORT, VProp or VType(n). This is
      // correct: if we're asked "what type inhabits this type?", it's
      // the sort the inductive was declared at.
      for (final d in dataDecls) {
        if (d.name == name) return _sortTermToValue(d.sort);
      }
      return null;
    case VConstr(:final dataName, :final args, :final levels):
      // The type of a VConstr is the VData its ctor produces, i.e.,
      // `D[params] indices...`. For irrelevance, `_isPropSorted` on
      // that VData resolves by looking up D's sort. We carry the args
      // faithfully so downstream consumers get a well-formed VData
      // even though only the head name matters for the irrelevance
      // check.
      for (final d in dataDecls) {
        if (d.name == dataName) {
          final paramCount = d.params.length;
          final dataArgs =
              args.length >= paramCount ? args.sublist(0, paramCount) : args;
          return VData(dataName, dataArgs, levels: levels);
        }
      }
      return null;
    case VQuot(:final sort):
      return sort;
    case VLam():
    case VRec():
    case VMutualRec():
    case VFun():
    case VMatch():
    case VNeutral():
    case VDelayed():
    case VQuotMk():
    case VQuotLift():
    case VProofType():
      return null;
    case VQuotInd():
      return null;
    case VQuotSound():
      // `Quot.sound p` inhabits `Eq (Quot A R) (mk a) (mk b)`, which is
      // Prop-sorted. The classifier only needs that sort, not the equality's
      // operands.
      return const VProofType();
  }
}

/// True iff [type] is a `Prop`-sorted type, i.e., a value of type
/// [type] is a *proof*, which triggers definitional proof irrelevance
/// (SPEC §8.2).
///
/// Note the careful level-off: `_isPropSorted(VProp) = false`. If a
/// value's type is `VProp`, the value IS a proposition (not a proof),
/// and irrelevance must NOT admit equality between two distinct
/// propositions.
bool _isPropSorted(Value type, List<DataDecl> dataDecls) {
  switch (type) {
    case VLazy():
      return _isPropSorted(type.force(), dataDecls);
    case VProp():
      // The value's type is Prop → the value is a proposition, not a
      // proof. Irrelevance does not fire.
      return false;
    case VSProp():
      return false;
    case VType():
      // Value lives in Type n, not Prop.
      return false;
    case VProofType():
      // The classifier's sentinel for a Prop-sorted proof type.
      return true;
    case VData(:final name):
      // The inductive's declared sort decides it.
      for (final d in dataDecls) {
        if (d.name == name) return d.sort is TProp;
      }
      return false;
    case VQuot(:final sort):
      return sort is VProp;
    case VPi():
      // PTS: a Pi is Prop-sorted iff its codomain is. Delegate to the
      // term walker.
      return _isPropSortedTerm(type.codomain.body, type.codomain.env.dataDecls);
    case VLam():
    case VConstr():
    case VRec():
    case VMutualRec():
    case VFun():
    case VMatch():
    case VNeutral():
    case VDelayed():
    case VQuotMk():
    case VQuotLift():
    case VQuotInd():
    case VQuotSound():
    case VUnknown():
      // Not a type-value; conservative decline.
      return false;
  }
}

/// True iff [type] is an `SProp`-sorted type. SProp values are
/// definitionally equal — no registry needed.
bool _isSPropSorted(Value type, List<DataDecl> dataDecls) {
  switch (type) {
    case VLazy():
      return _isSPropSorted(type.force(), dataDecls);
    case VSProp():
      return true;
    case VProp():
    case VType():
    case VProofType():
      return false;
    case VData(:final name):
      for (final d in dataDecls) {
        if (d.name == name) return d.sort is TSProp;
      }
      return false;
    case VQuot(:final sort):
      return sort is VSProp;
    case VPi():
      return _isSPropSortedTerm(
        type.codomain.body,
        type.codomain.env.dataDecls,
      );
    case VLam():
    case VConstr():
    case VRec():
    case VMutualRec():
    case VFun():
    case VMatch():
    case VNeutral():
    case VDelayed():
    case VQuotMk():
    case VQuotLift():
    case VQuotInd():
    case VQuotSound():
    case VUnknown():
      return false;
  }
}

/// True iff [type] is proof-sorted: `Prop`, `SProp`, an inductive whose
/// declared sort is `Prop` or `SProp`, or a Pi whose codomain is
/// proof-sorted.
///
/// The conversion classifiers return false for `VProp`/`VSProp` themselves
/// because a value whose type is `Prop` is a proposition, not a proof. The
/// normal-form display uses the broader rule: a declaration whose type is
/// `Prop`- or `SProp`-sorted has a proof or a proposition as its value, so
/// its normal form is not a computation.
///
/// Unclassifiable types return false, and the caller falls back to
/// computing the normal form.
bool isProofSortedType(Value type, List<DataDecl> dataDecls) =>
    type is VProp ||
    type is VSProp ||
    _isPropSorted(type, dataDecls) ||
    _isSPropSorted(type, dataDecls);

/// Classify whether a [Term] resolves to an `SProp`-sorted type.
/// Mirrors [_isPropSortedTerm] but checks for [TSProp].
bool _isSPropSortedTerm(Term t, List<DataDecl> dataDecls) {
  while (true) {
    switch (t) {
      case TPi(:final codomain):
        t = codomain;
        continue;
      case TData(:final name):
        for (final d in dataDecls) {
          if (d.name == name) return d.sort is TSProp;
        }
        return false;
      case TQuot(:final sort):
        return sort is TSProp;
      default:
        return false;
    }
  }
}

/// Try to admit [a] ≡ [b] by SPEC §8.2 Prop-irrelevance or SProp
/// strict irrelevance. If both values have types whose sort is `Prop`,
/// they are definitionally equal by the calculus's proof-irrelevance
/// rule. If both have types whose sort is `SProp`, they are
/// definitionally equal by strict proof irrelevance. Otherwise return
/// [ConvMismatch] as before.
///
/// Called from every conv-mismatch site in `_Conv`. When the loop-
/// local registry is null (caller didn't pass dataDecls), irrelevance
/// declines and the original mismatch is returned. This makes the
/// rule strictly additive, no existing program regresses.
ConvResult _mismatchOrIrrelevance(Value a, Value b, List<DataDecl>? dataDecls) {
  if (dataDecls == null) return ConvMismatch(a, b);
  final ta = _inferValueType(a, dataDecls);
  // Existing Prop check:
  if (ta != null && _isPropSorted(ta, dataDecls)) {
    final tb = _inferValueType(b, dataDecls);
    if (tb != null && _isPropSorted(tb, dataDecls)) return const ConvOk();
  }
  // New SProp check:
  if (ta != null && _isSPropSorted(ta, dataDecls)) {
    final tb = _inferValueType(b, dataDecls);
    if (tb != null && _isSPropSorted(tb, dataDecls)) return const ConvOk();
  }
  return ConvMismatch(a, b);
}

// ===========================================================================
// Pattern unification.
// ===========================================================================
//
// Miller's pattern fragment (1991, Abel & Pientka 2011) says: a
// unification problem `?m σ ≡ t` is solvable by `?m := λσ. t` when
//   * σ is a list of DISTINCT bound variables (the "pattern" restriction);
//   * t has no unsolved meta heads outside σ (occurs check);
//   * t mentions no bound variable outside σ (scope check / pruning).
//
// This fragment is decidable and admits most-general unifiers, which is
// what keeps Doxa's linear-time kernel invariant intact.
//
// The checks below transcribe the pattern-unification algorithm as
// presented in Kovács's elaboration-zoo.
//
// Public entry point: [_tryUnify] is called from `_Conv`'s VNeutral×*
// arm when the meta-context is populated. On success, the meta is
// solved and [ConvOk] is returned. On failure (non-pattern spine,
// failed occurs/scope check, or different-meta flex-flex), the helper
// returns `null`; the caller falls back to irrelevance + mismatch.

/// A metavariable's expected type decomposed into its Pi telescope.
final class _TelescopeTerms {
  /// Pi domains, outermost-first. `domains[k]` is a term valid at
  /// binder depth `k` (its free indices refer to earlier Pi binders).
  final List<Term> domains;

  /// The result type after all Pi layers, valid at depth `domains.length`.
  final Term result;

  const _TelescopeTerms(this.domains, this.result);
}

/// Decompose [typeExpected] into a closed Pi telescope term.
_TelescopeTerms? _telescopeOf(Value typeExpected) {
  try {
    var cur = quote(0, typeExpected);
    final domains = <Term>[];
    while (cur is TPi) {
      domains.add(cur.domain);
      cur = cur.codomain;
    }
    return _TelescopeTerms(domains, cur);
  } on Object {
    return null;
  }
}

/// Force solved metavariables at the heads of spine entries in place.
void _forceSpineSolvedMetas(List<Value> spine, MetaContext metas) {
  for (var i = 0; i < spine.length; i++) {
    final s = spine[i];
    if (s is VNeutral) {
      final forced = _forceMetaHead(s, metas, null);
      if (!identical(forced, s)) spine[i] = forced;
    }
  }
}

/// True when [v] could become a distinct variable after solving an
/// unsolved metavariable at its head.
bool _couldBecomePatternVar(Value v, MetaContext metas) {
  final forced = v is VNeutral ? _forceMetaHead(v, metas, null) : v;
  if (forced is! VNeutral) return false;
  Neutral? n = forced.neutral;
  while (n is NApp) {
    n = n.fn;
  }
  if (n is NMeta) {
    final entry = metas.lookup(n.id);
    return entry is TermMetaUnsolved;
  }
  return false;
}

/// Analysis of a meta application spine.
final class _SpineShape {
  /// Distinct variable levels when the spine is a pattern; null otherwise.
  final List<int>? vars;

  /// True when the non-pattern spine can become a pattern after later
  /// metavariable solutions.
  final bool canBecomePattern;

  /// Why the spine is not a pattern, when it is not.
  final String reason;

  const _SpineShape({
    required this.vars,
    required this.canBecomePattern,
    required this.reason,
  });
}

/// Analyse [spine] for the Miller distinct-variable pattern restriction.
_SpineShape _analyzeSpine(List<Value> spine, MetaContext metas) {
  final vars = <int>[];
  final seen = <int>{};
  var hasBad = false;
  var allFixable = true;
  var reason = '';
  for (var i = 0; i < spine.length; i++) {
    final s = spine[i];
    int? level;
    if (s is VNeutral && s.neutral is NVar) {
      level = (s.neutral as NVar).level;
    }
    if (level != null) {
      if (seen.contains(level)) {
        hasBad = true;
        allFixable = false;
        if (reason.isEmpty) {
          reason = 'duplicate spine variable at index $i';
        }
      } else {
        seen.add(level);
        vars.add(level);
      }
    } else {
      hasBad = true;
      if (!_couldBecomePatternVar(s, metas)) {
        allFixable = false;
        if (reason.isEmpty) {
          reason = 'spine argument $i is not a variable';
        }
      } else if (reason.isEmpty) {
        reason = 'spine argument $i is an unsolved metavariable';
      }
    }
  }
  if (hasBad) {
    return _SpineShape(
      vars: null,
      canBecomePattern: allFixable,
      reason: reason,
    );
  }
  return _SpineShape(vars: vars, canBecomePattern: false, reason: '');
}

/// Collect every metavariable id mentioned in [terms] that is currently
/// unsolved, sorted ascending for deterministic diagnostics.
List<int> _collectUnsolvedMetaIds(Iterable<Term> terms, MetaContext metas) {
  final ids = <int>{};
  final stack = <Term>[...terms];
  while (stack.isNotEmpty) {
    final cur = stack.removeLast();
    switch (cur) {
      case TMeta(:final id):
        ids.add(id);
      case TType() ||
          TUnknown() ||
          TProp() ||
          TSProp() ||
          TBound() ||
          TFree() ||
          TTop() ||
          TRec() ||
          TMutualRec():
        break;
      case TApp(:final fn, :final arg):
        stack.add(fn);
        stack.add(arg);
      case TLam(:final domain, :final body):
        stack.add(domain);
        stack.add(body);
      case TPi(:final domain, :final codomain):
        stack.add(domain);
        stack.add(codomain);
      case TLet(:final domain, :final bound, :final body):
        stack.add(domain);
        stack.add(bound);
        stack.add(body);
      case TData(:final args):
        stack.addAll(args);
      case TConstr(:final args):
        stack.addAll(args);
      case TMatch(:final scrutinee, :final motive, :final cases):
        stack.add(scrutinee);
        if (motive != null) stack.add(motive);
        for (final c in cases) {
          stack.add(c.body);
        }
      case TQuot(:final carrier, :final relation):
        stack.add(carrier);
        stack.add(relation);
      case TQuotMk(:final arg):
        stack.add(arg);
      case TQuotLift(:final fn, :final proof):
        stack.add(fn);
        stack.add(proof);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        stack.add(lhs);
        stack.add(rhs);
        stack.add(proof);
      case TQuotInd(:final motive, :final proof):
        stack.add(motive);
        stack.add(proof);
      case TProj(:final expr):
        stack.add(expr);
    }
  }
  final unsolved = <int>[];
  for (final id in ids) {
    try {
      if (!metas.isSolved(id)) unsolved.add(id);
    } on StateError {
      // An out-of-range id is not a live unsolved meta.
    }
  }
  unsolved.sort();
  return unsolved;
}

Term _quoteForConstraint(int level, Value value) {
  try {
    return quote(level, value);
  } on Object {
    return const TUnknown();
  }
}

/// Translate a term from a Pi telescope written under [sourceDepth]
/// binders into a context with [targetScope] binders.
///
/// The telescope binder at level `j` (0 = outermost) is mapped to the
/// target binder position `levelToPos[j]`. Returns null when the term
/// mentions a binder that is unavailable in the target scope.
Term? _translateTelescopeTerm(
  Term term, {
  required int sourceDepth,
  required int targetScope,
  required Map<int, int> levelToPos,
}) {
  Term? walk(Term t, int depth) {
    switch (t) {
      case TBound(:final index):
        if (index < depth) return t;
        final rootIndex = index - depth;
        final level = sourceDepth - 1 - rootIndex;
        final pos = levelToPos[level];
        if (pos == null || pos < 0 || pos >= targetScope) return null;
        return TBound(targetScope - 1 - pos + depth);
      case TType() ||
          TUnknown() ||
          TSProp() ||
          TProp() ||
          TFree() ||
          TTop() ||
          TRec() ||
          TMutualRec() ||
          TMeta():
        return t;
      case TApp(:final fn, :final arg):
        final f = walk(fn, depth);
        if (f == null) return null;
        final a = walk(arg, depth);
        if (a == null) return null;
        return TApp(f, a);
      case TPi(:final domain, :final codomain, :final name, :final icit):
        final d = walk(domain, depth);
        if (d == null) return null;
        final c = walk(codomain, depth + 1);
        if (c == null) return null;
        return TPi(d, c, name: name, icit: icit);
      case TLam(:final domain, :final body, :final name, :final icit):
        final d = walk(domain, depth);
        if (d == null) return null;
        final b = walk(body, depth + 1);
        if (b == null) return null;
        return TLam(d, b, name: name, icit: icit);
      case TLet(:final domain, :final bound, :final body, :final name):
        final d = walk(domain, depth);
        if (d == null) return null;
        final b = walk(bound, depth);
        if (b == null) return null;
        final bodyTerm = walk(body, depth + 1);
        if (bodyTerm == null) return null;
        return TLet(d, b, bodyTerm, name: name);
      case TData(:final name, :final args, :final levels):
        final out = <Term>[];
        for (final a in args) {
          final w = walk(a, depth);
          if (w == null) return null;
          out.add(w);
        }
        return TData(name, out, levels: levels);
      case TConstr(
        :final dataName,
        :final ctorName,
        :final args,
        :final levels,
      ):
        final out = <Term>[];
        for (final a in args) {
          final w = walk(a, depth);
          if (w == null) return null;
          out.add(w);
        }
        return TConstr(dataName, ctorName, out, levels: levels);
      case TMatch(:final scrutinee, :final motive, :final cases):
        final sc = walk(scrutinee, depth);
        if (sc == null) return null;
        final mo = motive == null ? null : walk(motive, depth);
        if (motive != null && mo == null) return null;
        final out = <TMatchCase>[];
        for (final c in cases) {
          final body = walk(c.body, depth + c.nBinders);
          if (body == null) return null;
          out.add(
            TMatchCase(
              c.ctorName,
              c.nBinders,
              body,
              c.binderNames,
              span: c.span,
            ),
          );
        }
        return TMatch(sc, mo, out);
      case TQuot(:final carrier, :final relation, :final sort):
        final c = walk(carrier, depth);
        if (c == null) return null;
        final r = walk(relation, depth);
        if (r == null) return null;
        return TQuot(c, r, sort);
      case TQuotMk(:final arg, :final sort):
        final a = walk(arg, depth);
        return a == null ? null : TQuotMk(a, sort);
      case TQuotLift(:final fn, :final proof):
        final f = walk(fn, depth);
        if (f == null) return null;
        final p = walk(proof, depth);
        if (p == null) return null;
        return TQuotLift(f, p);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        final l = walk(lhs, depth);
        if (l == null) return null;
        final r = walk(rhs, depth);
        if (r == null) return null;
        final p = walk(proof, depth);
        if (p == null) return null;
        return TQuotSound(l, r, p);
      case TQuotInd(:final motive, :final proof):
        final m = walk(motive, depth);
        if (m == null) return null;
        final p = walk(proof, depth);
        if (p == null) return null;
        return TQuotInd(m, p);
      case TProj(:final expr, :final fieldName):
        final e = walk(expr, depth);
        return e == null ? null : TProj(e, fieldName);
    }
  }

  return walk(term, 0);
}

/// Rename free ambient variables in [term] (quoted at [level]) into the
/// λ-binders of a solution with [targetScope] binders.
Term? _renameBodyForSolution(
  Term term, {
  required int level,
  required int targetScope,
  required Map<int, int> levelToPos,
}) {
  Term? walk(Term t, int depth) {
    switch (t) {
      case TBound(:final index):
        if (index < depth) return t;
        final absLevel = level - 1 - (index - depth);
        final pos = levelToPos[absLevel];
        if (pos == null || pos < 0 || pos >= targetScope) return null;
        return TBound(targetScope - 1 - pos + depth);
      case TType() ||
          TUnknown() ||
          TSProp() ||
          TProp() ||
          TFree() ||
          TTop() ||
          TRec() ||
          TMutualRec() ||
          TMeta():
        return t;
      case TApp(:final fn, :final arg):
        final f = walk(fn, depth);
        if (f == null) return null;
        final a = walk(arg, depth);
        if (a == null) return null;
        return TApp(f, a);
      case TPi(:final domain, :final codomain, :final name, :final icit):
        final d = walk(domain, depth);
        if (d == null) return null;
        final c = walk(codomain, depth + 1);
        if (c == null) return null;
        return TPi(d, c, name: name, icit: icit);
      case TLam(:final domain, :final body, :final name, :final icit):
        final d = walk(domain, depth);
        if (d == null) return null;
        final b = walk(body, depth + 1);
        if (b == null) return null;
        return TLam(d, b, name: name, icit: icit);
      case TLet(:final domain, :final bound, :final body, :final name):
        final d = walk(domain, depth);
        if (d == null) return null;
        final b = walk(bound, depth);
        if (b == null) return null;
        final bt = walk(body, depth + 1);
        if (bt == null) return null;
        return TLet(d, b, bt, name: name);
      case TData(:final name, :final args, :final levels):
        final out = <Term>[];
        for (final a in args) {
          final w = walk(a, depth);
          if (w == null) return null;
          out.add(w);
        }
        return TData(name, out, levels: levels);
      case TConstr(
        :final dataName,
        :final ctorName,
        :final args,
        :final levels,
      ):
        final out = <Term>[];
        for (final a in args) {
          final w = walk(a, depth);
          if (w == null) return null;
          out.add(w);
        }
        return TConstr(dataName, ctorName, out, levels: levels);
      case TMatch(:final scrutinee, :final motive, :final cases):
        final sc = walk(scrutinee, depth);
        if (sc == null) return null;
        final mo = motive == null ? null : walk(motive, depth);
        if (motive != null && mo == null) return null;
        final out = <TMatchCase>[];
        for (final c in cases) {
          final body = walk(c.body, depth + c.nBinders);
          if (body == null) return null;
          out.add(
            TMatchCase(
              c.ctorName,
              c.nBinders,
              body,
              c.binderNames,
              span: c.span,
            ),
          );
        }
        return TMatch(sc, mo, out);
      case TQuot(:final carrier, :final relation, :final sort):
        final c = walk(carrier, depth);
        if (c == null) return null;
        final r = walk(relation, depth);
        if (r == null) return null;
        return TQuot(c, r, sort);
      case TQuotMk(:final arg, :final sort):
        final a = walk(arg, depth);
        return a == null ? null : TQuotMk(a, sort);
      case TQuotLift(:final fn, :final proof):
        final f = walk(fn, depth);
        if (f == null) return null;
        final p = walk(proof, depth);
        if (p == null) return null;
        return TQuotLift(f, p);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        final l = walk(lhs, depth);
        if (l == null) return null;
        final r = walk(rhs, depth);
        if (r == null) return null;
        final p = walk(proof, depth);
        if (p == null) return null;
        return TQuotSound(l, r, p);
      case TQuotInd(:final motive, :final proof):
        final m = walk(motive, depth);
        if (m == null) return null;
        final p = walk(proof, depth);
        if (p == null) return null;
        return TQuotInd(m, p);
      case TProj(:final expr, :final fieldName):
        final e = walk(expr, depth);
        return e == null ? null : TProj(e, fieldName);
    }
  }

  return walk(term, 0);
}

/// Build the λ-domain terms for a solution over [vars] from the meta's
/// real Pi telescope. Each spine variable's level selects its binder
/// position in the telescope; dependencies must point to earlier spine
/// variables.
List<Term>? _solutionDomainsForSpine(
  _TelescopeTerms telescope,
  List<int> vars,
) {
  final posByLevel = <int, int>{
    for (var i = 0; i < vars.length; i++) vars[i]: i,
  };
  final domains = <Term>[];
  for (var i = 0; i < vars.length; i++) {
    final v = vars[i];
    if (v < 0 || v >= telescope.domains.length) return null;
    final dom = _translateTelescopeTerm(
      telescope.domains[v],
      sourceDepth: v,
      targetScope: i,
      levelToPos: posByLevel,
    );
    if (dom == null) return null;
    domains.add(dom);
  }
  return domains;
}

Term _wrapLambdas(List<Term> domains, Term body) {
  var solution = body;
  for (var i = domains.length - 1; i >= 0; i--) {
    solution = TLam(domains[i], solution);
  }
  return solution;
}

Value _metaApplicationValue(int id, List<Value> spine) {
  Neutral neutral = NMeta(id);
  for (final arg in spine) {
    neutral = NApp(neutral, arg);
  }
  return VNeutral(neutral);
}

Value? _resultTypeAfterSpine(Value typeExpected, List<Value> spine) {
  var current = typeExpected;
  for (final arg in spine) {
    if (current is! VPi) return null;
    try {
      current = eval(current.codomain.body, current.codomain.env.extend(arg));
    } on Object {
      return null;
    }
  }
  return current;
}

PostponedConstraint? _buildPostponedConstraint({
  required MetaContext metas,
  required int level,
  required Value leftValue,
  required Value rightValue,
  required DoxaSpan? span,
  required String reason,
  required Ctx localCtx,
  required List<DataDecl>? dataDecls,
  required Map<String, TopBindingEntry>? topBindings,
  required bool patternProblem,
  int? metaId,
  List<Value>? spine,
  List<Term>? spineTerms,
  required Term leftTerm,
  required Term rightTerm,
}) {
  if (metas.isDrainingConstraints) return null;
  final id = metas.allocateConstraintId();
  final unsolved = _collectUnsolvedMetaIds([
    leftTerm,
    rightTerm,
    ...?spineTerms,
  ], metas);
  final TermPostponedConstraint constraint;
  if (patternProblem) {
    constraint = DeferredPatternProblem(
      id: id,
      origin: span,
      reason: reason,
      level: level,
      localCtx: localCtx,
      unsolvedMetaIds: unsolved,
      leftTerm: leftTerm,
      rightTerm: rightTerm,
      leftValue: leftValue,
      rightValue: rightValue,
      metaId: metaId!,
      spine: List<Value>.unmodifiable(spine ?? const <Value>[]),
      spineTerms: List<Term>.unmodifiable(spineTerms ?? const <Term>[]),
    );
  } else {
    constraint = DeferredUnificationEquation(
      id: id,
      origin: span,
      reason: reason,
      level: level,
      localCtx: localCtx,
      unsolvedMetaIds: unsolved,
      leftTerm: leftTerm,
      rightTerm: rightTerm,
      leftValue: leftValue,
      rightValue: rightValue,
    );
  }
  constraint.retry = () {
    try {
      final r = conv(
        level,
        leftValue,
        rightValue,
        dataDecls: dataDecls,
        metas: metas,
        topBindings: topBindings,
        span: span,
      );
      if (r is ConvOk) return ConstraintRetryOutcome.solved;
      if (r is ConvMismatch) {
        constraint.failureGot = r.got;
        constraint.failureExpected = r.expected;
        return ConstraintRetryOutcome.failed;
      }
      return ConstraintRetryOutcome.pending;
    } on TypeMismatch catch (e) {
      constraint.failureGot = e.got;
      constraint.failureExpected = e.expected;
      return ConstraintRetryOutcome.failed;
    }
  };
  metas.addConstraint(constraint);
  return constraint;
}

ConvPostponed _postponePatternProblem({
  required MetaContext metas,
  required int level,
  required Value leftValue,
  required Value rightValue,
  required int metaId,
  required List<Value> spine,
  required DoxaSpan? span,
  required String reason,
  required Ctx localCtx,
  required List<DataDecl>? dataDecls,
  required Map<String, TopBindingEntry>? topBindings,
}) {
  final leftTerm = _quoteForConstraint(level, leftValue);
  final rightTerm = _quoteForConstraint(level, rightValue);
  final spineTerms = <Term>[
    for (final s in spine) _quoteForConstraint(level, s),
  ];
  final constraint = _buildPostponedConstraint(
    metas: metas,
    level: level,
    leftValue: leftValue,
    rightValue: rightValue,
    span: span,
    reason: reason,
    localCtx: localCtx,
    dataDecls: dataDecls,
    topBindings: topBindings,
    patternProblem: true,
    metaId: metaId,
    spine: spine,
    spineTerms: spineTerms,
    leftTerm: leftTerm,
    rightTerm: rightTerm,
  );
  return ConvPostponed(constraint?.id ?? -1);
}

ConvPostponed _postponeEquation({
  required MetaContext metas,
  required int level,
  required Value leftValue,
  required Value rightValue,
  required DoxaSpan? span,
  required String reason,
  required Ctx localCtx,
  required List<DataDecl>? dataDecls,
  required Map<String, TopBindingEntry>? topBindings,
}) {
  final leftTerm = _quoteForConstraint(level, leftValue);
  final rightTerm = _quoteForConstraint(level, rightValue);
  final constraint = _buildPostponedConstraint(
    metas: metas,
    level: level,
    leftValue: leftValue,
    rightValue: rightValue,
    span: span,
    reason: reason,
    localCtx: localCtx,
    dataDecls: dataDecls,
    topBindings: topBindings,
    patternProblem: false,
    leftTerm: leftTerm,
    rightTerm: rightTerm,
  );
  return ConvPostponed(constraint?.id ?? -1);
}

/// Attempt to unify `a ≡ b` by Miller pattern unification.
///
/// Accepts arbitrary distinct-variable spines over the metavariable's
/// local context (subsets, permutations, and spines more general than the
/// old canonical and reversed-canonical shapes). Solution λ-domains come
/// from the metavariable's real Pi telescope, mapped by each spine
/// variable's level. A non-pattern spine whose offending arguments are
/// unsolved metavariables that can later become variables is postponed as
/// a [DeferredPatternProblem]; a permanent non-pattern problem is a
/// definite mismatch.
ConvResult? _tryUnify(
  Value a,
  Value b,
  int level,
  MetaContext metas, {
  List<DataDecl>? dataDecls,
  Map<String, TopBindingEntry>? topBindings,
  DoxaSpan? span,
}) {
  final metaA = _metaHeadAndSpine(a);
  final metaB = _metaHeadAndSpine(b);
  if (metaA == null && metaB == null) return null;
  if (metaA != null && metaB != null) return null;
  final int idM;
  final List<Value> spineM;
  final Value t;
  if (metaA != null) {
    idM = metaA.$1;
    spineM = List<Value>.of(metaA.$2);
    t = b;
  } else {
    idM = metaB!.$1;
    spineM = List<Value>.of(metaB.$2);
    t = a;
  }
  final entry = metas.lookup(idM);
  if (entry is! TermMetaUnsolved) return null;
  _forceSpineSolvedMetas(spineM, metas);
  final shape = _analyzeSpine(spineM, metas);
  if (shape.vars == null) {
    if (shape.canBecomePattern) {
      return _postponePatternProblem(
        metas: metas,
        level: level,
        leftValue: a,
        rightValue: b,
        metaId: idM,
        spine: spineM,
        span: span,
        reason: 'non-pattern spine: ${shape.reason}',
        localCtx: entry.localCtx,
        dataDecls: dataDecls,
        topBindings: topBindings,
      );
    }
    return null;
  }
  final vars = shape.vars!;
  for (final v in vars) {
    if (v < 0 || v >= level) return null;
  }
  final Term tTerm;
  try {
    tTerm = quote(level, t);
  } on StateError {
    return null;
  }
  final allowedBound = <int>{for (final v in vars) level - v - 1};
  if (!_solutionWellScoped(tTerm, idM, allowedBound, 0)) {
    return null;
  }
  final telescope = _telescopeOf(entry.typeExpected);
  if (telescope == null) return null;
  final domains = _solutionDomainsForSpine(telescope, vars);
  if (domains == null) return null;
  final posByLevel = <int, int>{
    for (var i = 0; i < vars.length; i++) vars[i]: i,
  };
  final body = _renameBodyForSolution(
    tTerm,
    level: level,
    targetScope: vars.length,
    levelToPos: posByLevel,
  );
  if (body == null) return null;
  final solution = _wrapLambdas(domains, body);
  final inlinedSolution = inlineSolvedMetas(solution, metas, outerDepth: 0);
  if (!_solutionWellScopedUnderCtx(inlinedSolution, entry.localCtx)) {
    return null;
  }
  final validationSnap = metas.snapshot();
  bool validated;
  try {
    validated = checkMetaSolution(
      installMetaContext(entry.localCtx, metas),
      inlinedSolution,
      entry.typeExpected,
    );
  } on Object {
    metas.restore(validationSnap);
    rethrow;
  }
  if (!validated) {
    metas.restore(validationSnap);
    return _postponeEquation(
      metas: metas,
      level: level,
      leftValue: a,
      rightValue: b,
      span: span,
      reason: 'solution validation postponed',
      localCtx: entry.localCtx,
      dataDecls: dataDecls,
      topBindings: topBindings,
    );
  }
  metas.solve(idM, inlinedSolution);
  return const ConvOk();
}

/// Build the fresh intersection meta type for the shared levels [shared].
///
/// Domains are read from the real telescope of [entryA] (falling back to
/// [entryB] when a domain dependency is only representable there), and the
/// result type is the unification-site result type after each meta's
/// spine. Returns null when a domain or result mentions a variable that is
/// not available in the fresh meta's shared-variable scope.
({Value type, Ctx localCtx})? _buildIntersectionMetaType({
  required TermMetaUnsolved entryA,
  required List<Value> spineA,
  required TermMetaUnsolved entryB,
  required List<Value> spineB,
  required List<int> shared,
  required int level,
  required MetaContext metas,
  required Ctx registryCtx,
}) {
  final telA = _telescopeOf(entryA.typeExpected);
  final telB = _telescopeOf(entryB.typeExpected);
  final gammaPos = <int, int>{
    for (var j = 0; j < shared.length; j++) shared[j]: j,
  };
  final domains = <Term>[];
  for (var j = 0; j < shared.length; j++) {
    final s = shared[j];
    Term? dom;
    if (telA != null && s >= 0 && s < telA.domains.length) {
      dom = _translateTelescopeTerm(
        telA.domains[s],
        sourceDepth: s,
        targetScope: j,
        levelToPos: gammaPos,
      );
    }
    if (dom == null && telB != null && s >= 0 && s < telB.domains.length) {
      dom = _translateTelescopeTerm(
        telB.domains[s],
        sourceDepth: s,
        targetScope: j,
        levelToPos: gammaPos,
      );
    }
    if (dom == null) return null;
    domains.add(dom);
  }
  final resultV =
      _resultTypeAfterSpine(entryA.typeExpected, spineA) ??
      _resultTypeAfterSpine(entryB.typeExpected, spineB);
  if (resultV == null) return null;
  final Term resultRaw;
  try {
    resultRaw = quote(level, resultV);
  } on Object {
    return null;
  }
  final resultTerm = _translateTelescopeTerm(
    resultRaw,
    sourceDepth: level,
    targetScope: shared.length,
    levelToPos: gammaPos,
  );
  if (resultTerm == null) return null;
  var piTerm = resultTerm;
  for (var j = domains.length - 1; j >= 0; j--) {
    piTerm = TPi(domains[j], piTerm);
  }
  Value gammaType;
  try {
    gammaType = eval(piTerm, _registryEnvOf(registryCtx));
  } on Object {
    return null;
  }
  final freshCtx = CNil.withRegistries(
    dataDecls: registryCtx.dataDecls,
    topBindings: registryCtx.env.topBindings,
    metas: metas,
  );
  return (type: gammaType, localCtx: freshCtx);
}

Term? _projectionSolutionForMeta({
  required TermMetaUnsolved entry,
  required List<int> vars,
  required List<int> shared,
  required int gammaId,
  required int level,
}) {
  final telescope = _telescopeOf(entry.typeExpected);
  if (telescope == null) return null;
  for (final v in vars) {
    if (v < 0 || v >= level || v >= telescope.domains.length) return null;
  }
  final domains = _solutionDomainsForSpine(telescope, vars);
  if (domains == null) return null;
  final pos = <int, int>{for (var i = 0; i < vars.length; i++) vars[i]: i};
  Term body = TMeta(gammaId);
  for (final s in shared) {
    final p = pos[s];
    if (p == null) return null;
    body = TApp(body, TBound(vars.length - 1 - p));
  }
  return _wrapLambdas(domains, body);
}

/// General Miller / Abel-Pientka flex-flex intersection.
///
/// Handles different metas with arbitrary distinct-variable spines,
/// including different spine lengths, shared variables in non-prefix
/// order, and the empty shared-variable case. A fresh intersection meta is
/// allocated over the shared variables' real telescope domains; both
/// metas are solved by projecting through those variables. Both candidate
/// solutions are validated before either is committed.
ConvResult? _tryFlexFlexIntersect(
  int idA,
  List<Value> args1,
  int idB,
  List<Value> args2,
  int level,
  MetaContext metas, {
  List<DataDecl>? dataDecls,
  Map<String, TopBindingEntry>? topBindings,
  DoxaSpan? span,
}) {
  final entryA = metas.lookup(idA);
  final entryB = metas.lookup(idB);
  if (entryA is! TermMetaUnsolved) return null;
  if (entryB is! TermMetaUnsolved) return null;
  final spineA = args1.reversed.toList();
  final spineB = args2.reversed.toList();
  _forceSpineSolvedMetas(spineA, metas);
  _forceSpineSolvedMetas(spineB, metas);
  final shapeA = _analyzeSpine(spineA, metas);
  final shapeB = _analyzeSpine(spineB, metas);
  if (shapeA.vars == null || shapeB.vars == null) {
    if ((shapeA.vars != null || shapeA.canBecomePattern) &&
        (shapeB.vars != null || shapeB.canBecomePattern)) {
      final patternMeta = shapeA.vars == null ? idA : idB;
      final patternSpine = shapeA.vars == null ? spineA : spineB;
      final reason =
          shapeA.vars == null
              ? 'non-pattern spine: ${shapeA.reason}'
              : 'non-pattern spine: ${shapeB.reason}';
      return _postponePatternProblem(
        metas: metas,
        level: level,
        leftValue: _metaApplicationValue(idA, spineA),
        rightValue: _metaApplicationValue(idB, spineB),
        metaId: patternMeta,
        spine: patternSpine,
        span: span,
        reason: reason,
        localCtx: patternMeta == idA ? entryA.localCtx : entryB.localCtx,
        dataDecls: dataDecls,
        topBindings: topBindings,
      );
    }
    return null;
  }
  final varsA = shapeA.vars!;
  final varsB = shapeB.vars!;
  for (final v in varsA) {
    if (v < 0 || v >= level) return null;
  }
  for (final v in varsB) {
    if (v < 0 || v >= level) return null;
  }
  final setB = varsB.toSet();
  final shared = <int>[
    for (final v in varsA)
      if (setB.contains(v)) v,
  ];
  // Two bare metas with no spine and no shared variable have no
  // application site to define an intersection result type for; keep the
  // old deferral so an undetermined bare meta is not silently swapped for
  // a fresh unresolved one. Non-empty disjoint spines take the fresh
  // constant-meta path below.
  if (shared.isEmpty && spineA.isEmpty && spineB.isEmpty) return null;
  final snapshot = metas.snapshot();
  final builtType = _buildIntersectionMetaType(
    entryA: entryA,
    spineA: spineA,
    entryB: entryB,
    spineB: spineB,
    shared: shared,
    level: level,
    metas: metas,
    registryCtx: entryA.localCtx,
  );
  if (builtType == null) return null;
  final gammaId = metas.freshTermMeta(builtType.type, builtType.localCtx);
  final solutionA = _projectionSolutionForMeta(
    entry: entryA,
    vars: varsA,
    shared: shared,
    gammaId: gammaId,
    level: level,
  );
  final solutionB = _projectionSolutionForMeta(
    entry: entryB,
    vars: varsB,
    shared: shared,
    gammaId: gammaId,
    level: level,
  );
  if (solutionA == null || solutionB == null) {
    metas.restore(snapshot);
    return null;
  }
  final inlinedA = inlineSolvedMetas(solutionA, metas, outerDepth: 0);
  final inlinedB = inlineSolvedMetas(solutionB, metas, outerDepth: 0);
  if (!_solutionWellScopedUnderCtx(inlinedA, entryA.localCtx) ||
      !_solutionWellScopedUnderCtx(inlinedB, entryB.localCtx)) {
    metas.restore(snapshot);
    return null;
  }
  bool okA;
  bool okB;
  try {
    okA = checkMetaSolution(
      installMetaContext(entryA.localCtx, metas),
      inlinedA,
      entryA.typeExpected,
    );
    okB = checkMetaSolution(
      installMetaContext(entryB.localCtx, metas),
      inlinedB,
      entryB.typeExpected,
    );
  } on Object {
    metas.restore(snapshot);
    return null;
  }
  if (!okA || !okB) {
    metas.restore(snapshot);
    return _postponeEquation(
      metas: metas,
      level: level,
      leftValue: _metaApplicationValue(idA, spineA),
      rightValue: _metaApplicationValue(idB, spineB),
      span: span,
      reason: 'intersection solution validation postponed',
      localCtx: entryA.localCtx,
      dataDecls: dataDecls,
      topBindings: topBindings,
    );
  }
  metas.solveAll({idA: inlinedA, idB: inlinedB});
  return const ConvOk();
}

/// Same-meta flex-flex with diverging spines.
///
/// The general solution selects the parameter positions where both spines
/// carry the same variable and projects through a fresh intersection meta
/// over those aligned variables. When no aligned variable exists, the
/// caller's constant-approximation fallback applies.
ConvResult? _trySameMetaFlexFlex(
  int id,
  List<Value> args1,
  List<Value> args2,
  int level,
  MetaContext metas, {
  List<DataDecl>? dataDecls,
  Map<String, TopBindingEntry>? topBindings,
  DoxaSpan? span,
}) {
  final entry = metas.lookup(id);
  if (entry is! TermMetaUnsolved) return null;
  final spineA = args1.reversed.toList();
  final spineB = args2.reversed.toList();
  _forceSpineSolvedMetas(spineA, metas);
  _forceSpineSolvedMetas(spineB, metas);
  final shapeA = _analyzeSpine(spineA, metas);
  final shapeB = _analyzeSpine(spineB, metas);
  if (shapeA.vars == null || shapeB.vars == null) {
    if ((shapeA.vars != null || shapeA.canBecomePattern) &&
        (shapeB.vars != null || shapeB.canBecomePattern)) {
      final patternSpine = shapeA.vars == null ? spineA : spineB;
      final reason =
          shapeA.vars == null
              ? 'non-pattern spine: ${shapeA.reason}'
              : 'non-pattern spine: ${shapeB.reason}';
      return _postponePatternProblem(
        metas: metas,
        level: level,
        leftValue: _metaApplicationValue(id, spineA),
        rightValue: _metaApplicationValue(id, spineB),
        metaId: id,
        spine: patternSpine,
        span: span,
        reason: reason,
        localCtx: entry.localCtx,
        dataDecls: dataDecls,
        topBindings: topBindings,
      );
    }
    return null;
  }
  final varsA = shapeA.vars!;
  final varsB = shapeB.vars!;
  if (varsA.length != varsB.length) return null;
  var sameSpine = true;
  for (var i = 0; i < varsA.length; i++) {
    if (varsA[i] != varsB[i]) {
      sameSpine = false;
      break;
    }
  }
  if (sameSpine) return const ConvOk();
  for (final v in varsA) {
    if (v < 0 || v >= level) return null;
  }
  for (final v in varsB) {
    if (v < 0 || v >= level) return null;
  }
  final aligned = <int>[
    for (var i = 0; i < varsA.length; i++)
      if (varsA[i] == varsB[i]) i,
  ];
  if (aligned.isEmpty) return null;
  final shared = <int>[for (final p in aligned) varsA[p]];
  final snapshot = metas.snapshot();
  final builtType = _buildIntersectionMetaType(
    entryA: entry,
    spineA: spineA,
    entryB: entry,
    spineB: spineB,
    shared: shared,
    level: level,
    metas: metas,
    registryCtx: entry.localCtx,
  );
  if (builtType == null) return null;
  final gammaId = metas.freshTermMeta(builtType.type, builtType.localCtx);
  final telescope = _telescopeOf(entry.typeExpected);
  if (telescope == null) {
    metas.restore(snapshot);
    return null;
  }
  for (final v in varsA) {
    if (v < 0 || v >= level || v >= telescope.domains.length) {
      metas.restore(snapshot);
      return null;
    }
  }
  final domains = _solutionDomainsForSpine(telescope, varsA);
  if (domains == null) {
    metas.restore(snapshot);
    return null;
  }
  Term body = TMeta(gammaId);
  for (final p in aligned) {
    body = TApp(body, TBound(varsA.length - 1 - p));
  }
  final solution = _wrapLambdas(domains, body);
  final inlined = inlineSolvedMetas(solution, metas, outerDepth: 0);
  if (!_solutionWellScopedUnderCtx(inlined, entry.localCtx)) {
    metas.restore(snapshot);
    return null;
  }
  bool ok;
  try {
    ok = checkMetaSolution(
      installMetaContext(entry.localCtx, metas),
      inlined,
      entry.typeExpected,
    );
  } on Object {
    metas.restore(snapshot);
    return null;
  }
  if (!ok) {
    metas.restore(snapshot);
    return _postponeEquation(
      metas: metas,
      level: level,
      leftValue: _metaApplicationValue(id, spineA),
      rightValue: _metaApplicationValue(id, spineB),
      span: span,
      reason: 'same-meta solution validation postponed',
      localCtx: entry.localCtx,
      dataDecls: dataDecls,
      topBindings: topBindings,
    );
  }
  metas.solve(id, inlined);
  return const ConvOk();
}

/// const-approximation at flex-flex same-id when there is no aligned
/// shared variable. Allocates a fresh constant meta at the unification-site
/// result type; the constant solution discards the spine entirely.
ConvResult? _tryConstApproxAtSameMeta(
  int id,
  List<Value> args1,
  List<Value> args2,
  int level,
  MetaContext metas, {
  List<DataDecl>? dataDecls,
  Map<String, TopBindingEntry>? topBindings,
  DoxaSpan? span,
}) {
  final entry = metas.lookup(id);
  if (entry is! TermMetaUnsolved) return null;
  final spineA = args1.reversed.toList();
  final spineB = args2.reversed.toList();
  if (spineA.length != spineB.length) return null;
  for (final s in spineA) {
    if (s is! VNeutral) return null;
    if (s.neutral is! NVar) return null;
  }
  final n = spineA.length;
  final telescope = _telescopeOf(entry.typeExpected);
  if (telescope == null) return null;
  if (n > telescope.domains.length) return null;
  final domainTerms = telescope.domains.sublist(0, n);
  // Result type after n Pi layers, in the telescope's own scope.
  Value? cursor = entry.typeExpected;
  for (var i = 0; i < n; i++) {
    if (cursor is! VPi) return null;
    try {
      cursor = eval(
        cursor.codomain.body,
        cursor.codomain.env.extend(VNeutral(NVar(i))),
      );
    } on Object {
      return null;
    }
  }
  if (cursor == null) return null;
  Value auxType;
  try {
    auxType = eval(quote(n, cursor), _registryEnvOf(entry.localCtx));
  } on Object {
    return null;
  }
  final snapshot = metas.snapshot();
  final auxId = metas.freshTermMeta(auxType, entry.localCtx);
  final solution = _wrapLambdas(domainTerms, TMeta(auxId));
  if (!_solutionWellScopedUnderCtx(solution, entry.localCtx)) {
    metas.restore(snapshot);
    return null;
  }
  bool ok;
  try {
    ok = checkMetaSolution(
      installMetaContext(entry.localCtx, metas),
      solution,
      entry.typeExpected,
    );
  } on Object {
    metas.restore(snapshot);
    return null;
  }
  if (!ok) {
    metas.restore(snapshot);
    return _postponeEquation(
      metas: metas,
      level: level,
      leftValue: _metaApplicationValue(id, spineA),
      rightValue: _metaApplicationValue(id, spineB),
      span: span,
      reason: 'constant approximation solution validation postponed',
      localCtx: entry.localCtx,
      dataDecls: dataDecls,
      topBindings: topBindings,
    );
  }
  metas.solve(id, solution);
  return const ConvOk();
}

/// True iff every binding in [env] is
/// True iff every binding in [env] is
/// a fresh NVar whose level matches its own position (innermost-
/// first: env.lookup(0) = NVar(env.depth - 1), env.lookup(1) =
/// NVar(env.depth - 2), ...).
///
/// This is the shape produced by driver frames that bind arm
/// binders to fresh neutrals in order. When env has this shape, a
/// body term's free TBound references correspond uniformly to
/// outer-scope binders at a fixed shift, no per-ref substitution
/// needed.
///
/// The β-reduction that builds stuck VMatches for things like
/// `plus n_outer m_outer` produces a NON-trivial env: env entries
/// come from arg values passed in, which may be NVars at outer
/// levels or non-NVar Values. Those cases need full substitution.
/// Walk [env] forcing solved metas at the head of each entry.
/// Unsolved metas pass through unchanged; solved metas unfold via
/// `_forceMetaHead`. Returns the same `Env` instance when no entry
/// changed (identity sharing).
///
/// Needed for VMatch-vs-VMatch conv: when pattern unification
/// solves a meta that was captured in a VMatch's env at build time,
/// the env entry still points at the NMeta neutral. Arm-body
/// normalization must see the solved form, otherwise two VMatches
/// whose arm bodies differ only via a solved-meta-bound entry
/// compare unequal even though they're semantically identical.
Env _forceEnvMetas(Env env, MetaContext metas) {
  if (env is ENil) return env;
  final entries = <Value>[];
  var changed = false;
  var e = env;
  while (e is ECons) {
    final original = e.head;
    final forced = _forceMetaHead(original, metas, env.topBindings);
    if (!identical(forced, original)) changed = true;
    entries.add(forced);
    e = e.tail;
  }
  if (!changed) return env;
  // Rebuild ENil + ECons in original outer-first order. `entries`
  // is innermost-first (matching the ECons walk); to reconstruct
  // outer-to-inner via extend() we reverse. Inherit the dataDecls
  // and topBindings registries from the source env, the force
  // pass only changes values, not the surrounding registries.
  Env rebuilt = ENil.withRegistries(
    dataDecls: env.dataDecls,
    topBindings: env.topBindings,
  );
  for (final v in entries.reversed) {
    rebuilt = rebuilt.extend(v);
  }
  return rebuilt;
}

/// Extend [base] by [nBinders] fresh-NVar neutrals starting at
/// [startLevel]. Used by tier 3 of the VMatch × VMatch conv
/// branch: each side evaluates its arm body under its own
/// captured forced env (preserving outer-scope bindings at the
/// levels they were originally captured) extended with symbolic
/// NVars for the arm-local binders.
///
/// When [topBindings] is supplied, the returned env's topBindings
/// map is augmented with its entries (outer conv's snapshot wins
/// on key collisions). This lets the inner eval see the outer
/// conv's complete registry even when [base] was captured during
/// an earlier incremental build that had only prior bindings
///.
/// Build the env that correctly resolves the output of
/// `_substArmBody(_, level, nBinders)`.
///
/// `_substArmBody` normalizes outer-scope TBounds into LEVEL-
/// relative coordinates: an outer NVar(L) becomes
/// `TBound(level + depth - 1 - L)` (see its fast-path branch).
/// Arm-local TBounds `0..nBinders-1` are preserved.
///
/// Matching env, at total depth `level + nBinders`:
///
///   * `lookup(k)` for `k ∈ [0, nBinders)` → fresh arm-local
///     NVars `[NVar(level + nBinders - 1), …, NVar(level)]`
///     innermost-first (so TBound(0) = NVar(level+nBinders-1)).
///   * `lookup(nBinders + k)` for `k ∈ [0, level)` →
///     `NVar(level - 1 - k)`. I.e. TBound(nBinders + level - 1)
///     resolves to NVar(0), TBound(nBinders) resolves to
///     NVar(level - 1), the level-scope identity shifted past
///     the arm binders.
///
/// Used by VMatch × VMatch tier-3 conv to eval the env-
/// normalized arm bodies consistently across both sides. Two
/// VMatches captured at differently-populated same-depth envs
/// (the list-proof case: motive-β vs user-expression
/// reduction paths yielded different captured-env entries)
/// produce identical tier-3 values when eval'd under this
/// shared env.
Env _armIdentityEnv({
  required int level,
  required int nBinders,
  Map<String, TopBindingEntry>? topBindings,
  List<DataDecl>? dataDecls,
}) {
  var e =
      ENil.withRegistries(
            dataDecls: dataDecls ?? const <DataDecl>[],
            topBindings: topBindings ?? const <String, TopBindingEntry>{},
          )
          as Env;
  // Outer binders, extended outermost-first: NVar(0), NVar(1),
  // ..., NVar(level-1). After this phase, lookup(level-1-k) =
  // NVar(k) for k in [0, level).
  for (var i = 0; i < level; i++) {
    e = e.extend(VNeutral(NVar(i)));
  }
  // Arm binders on top: NVar(level), ..., NVar(level+nBinders-1).
  // After this phase, lookup(0) = NVar(level+nBinders-1)
  // (innermost), ..., lookup(nBinders-1) = NVar(level).
  for (var i = 0; i < nBinders; i++) {
    e = e.extend(VNeutral(NVar(level + i)));
  }
  return e;
}

bool _envIsTrivialIdentity(Env env) {
  var e = env;
  final d = env.depth;
  var pos = 0;
  while (e is ECons) {
    final h = e.head;
    if (h is! VNeutral) return false;
    final n = h.neutral;
    if (n is! NVar) return false;
    if (n.level != d - 1 - pos) return false;
    pos++;
    e = e.tail;
  }
  return true;
}

/// Substitution-based quote for a
/// VMatch arm body.
///
/// Walks [term] structurally, replacing each free TBound(k) (where
/// k >= nBinders + walkDepth, i.e. it points outside the arm-local
/// binders) with the outer-scope term form of `env.lookup(k -
/// nBinders - walkDepth)`. Arm-local and internal-lambda binders
/// are preserved.
///
/// Fast path: when the env entry is a fresh NVar neutral (the
/// typical case for binders introduced during β-reduction), we
/// compute its outer-scope TBound index directly without re-entering
/// the driver. This keeps deep-nested stuck matches (e.g. the
/// 10k-VMatch stack-safety stress case) from recursing into
/// `quote`.
///
/// Fallback: for compound env values, `quote(level + depth, v)`
/// re-enters the driver. This is the rare case (functions,
/// constructors, or further stuck computations passed as binder
/// values); acceptable trade-off for correctness.
///
/// True when the free variables [body] reads from its captured environment
/// hold the same values in [env1] and [env2].
///
/// The arm body binds the innermost [nBinders] indices; a free index
/// `nBinders + k` reads `env.lookup(k)`. The two bodies are structurally
/// equal, so one free-index walk covers both sides. Identity of the entries
/// is sufficient: the body then denotes the same value under both
/// environments. Entries that are only convertible, not identical, fall
/// through to the environment-substituting tiers.
bool _sameCapturedEntries(Term body, int nBinders, Env env1, Env env2) {
  final free = <int>{};
  _collectFreeIndices(body, nBinders, free);
  for (final k in free) {
    if (k >= env1.depth || k >= env2.depth) return false;
    if (!identical(env1.lookup(k), env2.lookup(k))) return false;
  }
  return true;
}

/// Collects the free de Bruijn indices of [term] into [out].
///
/// [binders] is the number of local binders crossed so far; an index at or
/// above it is free relative to the term's captured environment, recorded by
/// its environment position `index - binders`.
void _collectFreeIndices(Term term, int binders, Set<int> out) {
  switch (term) {
    case TBound(:final index):
      if (index >= binders) out.add(index - binders);
    case TApp(:final fn, :final arg):
      _collectFreeIndices(fn, binders, out);
      _collectFreeIndices(arg, binders, out);
    case TProj(:final expr):
      _collectFreeIndices(expr, binders, out);
    case TLam(:final domain, :final body):
      _collectFreeIndices(domain, binders, out);
      _collectFreeIndices(body, binders + 1, out);
    case TPi(:final domain, :final codomain):
      _collectFreeIndices(domain, binders, out);
      _collectFreeIndices(codomain, binders + 1, out);
    case TLet(:final domain, :final bound, :final body):
      _collectFreeIndices(domain, binders, out);
      _collectFreeIndices(bound, binders, out);
      _collectFreeIndices(body, binders + 1, out);
    case TData(:final args) || TConstr(:final args):
      for (final arg in args) {
        _collectFreeIndices(arg, binders, out);
      }
    case TRec(:final motiveSort):
      if (motiveSort != null) _collectFreeIndices(motiveSort, binders, out);
    case TMutualRec(:final motiveSorts):
      for (final sort in motiveSorts) {
        if (sort != null) _collectFreeIndices(sort, binders, out);
      }
    case TMatch(:final scrutinee, :final motive, :final cases):
      _collectFreeIndices(scrutinee, binders, out);
      if (motive != null) _collectFreeIndices(motive, binders, out);
      for (final c in cases) {
        _collectFreeIndices(c.body, binders + c.nBinders, out);
      }
    case TQuot(:final carrier, :final relation):
      _collectFreeIndices(carrier, binders, out);
      _collectFreeIndices(relation, binders, out);
    case TQuotMk(:final arg):
      _collectFreeIndices(arg, binders, out);
    case TQuotLift(:final fn, :final proof):
      _collectFreeIndices(fn, binders, out);
      _collectFreeIndices(proof, binders, out);
    case TQuotSound(:final lhs, :final rhs, :final proof):
      _collectFreeIndices(lhs, binders, out);
      _collectFreeIndices(rhs, binders, out);
      _collectFreeIndices(proof, binders, out);
    case TQuotInd(:final motive, :final proof):
      _collectFreeIndices(motive, binders, out);
      _collectFreeIndices(proof, binders, out);
    case TType() ||
        TUnknown() ||
        TProp() ||
        TSProp() ||
        TFree() ||
        TTop() ||
        TMeta():
      break;
  }
}

/// ## TMeta spine scope-aware substitution
///
/// When [metas] is supplied and the walker encounters a
/// `TApp*(TMeta(id), arg_1, …, arg_n)` subterm, the spine args'
/// TBound indices are interpreted at the meta's **emission
/// scope** (`entry.localCtx.level`), NOT at the arm body's
/// current re-interpretation scope. The enclosing arm body may
/// have been captured inside a larger context than the meta's
/// emission scope, so a spine TBound(k) that looks like an
/// arm-local reference in the arm scope was actually an env
/// reference at emission time.
///
/// Correction: when walking a spine arg, use an env-lookup
/// threshold of `walker-depth` (i.e. 0 ignoring inner λ/Π
/// binders inside the arg), not `nBinders + walker-depth`.
/// That is: every TBound(k) in a spine arg with `k >= arg-walk-
/// depth` is an env lookup, bypassing the arm-binder threshold
/// check that the main walker uses.
Term _substArmBody(
  Term term, {
  required Env env,
  required int level,
  required int nBinders,
  MetaContext? metas,
}) {
  // Resolve a free TBound(k) (k >= threshold) as an env lookup.
  // Returns the outer-scope TBound/TTop/quoted term.
  // [envIdxAdj] adjusts the env index: use `nBinders + depth` for
  // arm-body positions (main walker) or `depth` for TMeta-spine
  // arg positions (scope-aware).
  // The quote level for the resolved binder uses [envIdxAdj] (which
  // includes nBinders for the main walker) so that the arm-local
  // binder depth is reflected in the TBound index — necessary when
  // `level > env.depth` and the main-walk vs meta-spine regimes
  // need independent shifts.
  Term resolveViaEnv(int index, int depth, int envIdxAdj) {
    final envIdx = index - envIdxAdj;
    final envValue = env.lookup(envIdx);
    if (envValue is VNeutral) {
      final n = envValue.neutral;
      if (n is NVar) {
        return TBound(level + envIdxAdj - 1 - n.level);
      }
      if (n is NTop) {
        return TTop(n.name);
      }
    }
    return quote(level + envIdxAdj, envValue);
  }

  late final Term Function(Term, int) walk;
  late final Term Function(Term, int) walkSpineArg;

  walkSpineArg = (t, argDepth) {
    // Scope-aware for nested TMeta spines inside a spine arg.
    if (metas != null) {
      final nestedSpine = _termHeadTMetaAndSpine(t);
      if (nestedSpine != null) {
        final id = nestedSpine.$1;
        final args = nestedSpine.$2;
        Term rebuilt = TMeta(id);
        for (final a in args) {
          rebuilt = TApp(rebuilt, walkSpineArg(a, argDepth));
        }
        return rebuilt;
      }
    }
    return switch (t) {
      // Scope-aware: threshold is `argDepth`, not `nBinders +
      // argDepth`. A TBound that looks arm-local here was in fact
      // an env reference at emission scope.
      TBound(:final index) when index >= argDepth => resolveViaEnv(
        index,
        argDepth,
        argDepth,
      ),
      TBound() => t,
      TType() ||
      TUnknown() ||
      TSProp() ||
      TProp() ||
      TFree() ||
      TTop() ||
      TRec() ||
      TMutualRec() ||
      TMeta() => t,
      TApp(:final fn, :final arg) => TApp(
        walkSpineArg(fn, argDepth),
        walkSpineArg(arg, argDepth),
      ),
      TPi(:final domain, :final codomain, :final name, :final icit) => TPi(
        walkSpineArg(domain, argDepth),
        walkSpineArg(codomain, argDepth + 1),
        name: name,
        icit: icit,
      ),
      TLam(:final domain, :final body, :final name, :final icit) => TLam(
        walkSpineArg(domain, argDepth),
        walkSpineArg(body, argDepth + 1),
        name: name,
        icit: icit,
      ),
      TLet(:final domain, :final bound, :final body, :final name) => TLet(
        walkSpineArg(domain, argDepth),
        walkSpineArg(bound, argDepth),
        walkSpineArg(body, argDepth + 1),
        name: name,
      ),
      TData(:final name, :final args, :final levels) => TData(name, [
        for (final a in args) walkSpineArg(a, argDepth),
      ], levels: levels),
      TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
        TConstr(dataName, ctorName, [
          for (final a in args) walkSpineArg(a, argDepth),
        ], levels: levels),
      TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
        walkSpineArg(scrutinee, argDepth),
        motive == null ? null : walkSpineArg(motive, argDepth),
        [
          for (final c in cases)
            TMatchCase(
              c.ctorName,
              c.nBinders,
              walkSpineArg(c.body, argDepth + c.nBinders),
              c.binderNames,
              span: c.span,
            ),
        ],
      ),
      TQuot(:final carrier, :final relation, :final sort) => TQuot(
        walkSpineArg(carrier, argDepth),
        walkSpineArg(relation, argDepth),
        sort,
      ),
      TQuotMk(:final arg, :final sort) => TQuotMk(
        walkSpineArg(arg, argDepth),
        sort,
      ),
      TQuotLift(:final fn, :final proof) => TQuotLift(
        walkSpineArg(fn, argDepth),
        walkSpineArg(proof, argDepth),
      ),
      TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
        walkSpineArg(lhs, argDepth),
        walkSpineArg(rhs, argDepth),
        walkSpineArg(proof, argDepth),
      ),
      TQuotInd(:final motive, :final proof) => TQuotInd(
        walkSpineArg(motive, argDepth),
        walkSpineArg(proof, argDepth),
      ),
      TProj(:final expr, :final fieldName) => TProj(
        walkSpineArg(expr, argDepth),
        fieldName,
      ),
    };
  };

  walk = (t, depth) {
    // Detect a TMeta-headed spine subterm. Its spine
    // args' TBound references were emitted relative to the
    // meta's emission scope, so arm-binder indices (k < nBinders)
    // that look local in the arm scope are actually env
    // references. Walk spine args with `threshold = argDepth`
    // instead of `threshold = nBinders + argDepth`.
    if (metas != null) {
      final headSpine = _termHeadTMetaAndSpine(t);
      if (headSpine != null) {
        final id = headSpine.$1;
        final args = headSpine.$2;
        Term rebuilt = TMeta(id);
        for (final a in args) {
          rebuilt = TApp(rebuilt, walkSpineArg(a, depth));
        }
        return rebuilt;
      }
    }
    return switch (t) {
      TBound(:final index) when index >= nBinders + depth => resolveViaEnv(
        index,
        depth,
        nBinders + depth,
      ),
      TBound() => t,
      TType() ||
      TUnknown() ||
      TSProp() ||
      TProp() ||
      TFree() ||
      TTop() ||
      TRec() ||
      TMutualRec() ||
      TMeta() => t,
      TApp(:final fn, :final arg) => TApp(walk(fn, depth), walk(arg, depth)),
      TPi(:final domain, :final codomain, :final name, :final icit) => TPi(
        walk(domain, depth),
        walk(codomain, depth + 1),
        name: name,
        icit: icit,
      ),
      TLam(:final domain, :final body, :final name, :final icit) => TLam(
        walk(domain, depth),
        walk(body, depth + 1),
        name: name,
        icit: icit,
      ),
      TLet(:final domain, :final bound, :final body, :final name) => TLet(
        walk(domain, depth),
        walk(bound, depth),
        walk(body, depth + 1),
        name: name,
      ),
      TData(:final name, :final args, :final levels) => TData(name, [
        for (final a in args) walk(a, depth),
      ], levels: levels),
      TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
        TConstr(dataName, ctorName, [
          for (final a in args) walk(a, depth),
        ], levels: levels),
      TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
        walk(scrutinee, depth),
        motive == null ? null : walk(motive, depth),
        [
          for (final c in cases)
            TMatchCase(
              c.ctorName,
              c.nBinders,
              walk(c.body, depth + c.nBinders),
              c.binderNames,
              span: c.span,
            ),
        ],
      ),
      TQuot(:final carrier, :final relation, :final sort) => TQuot(
        walk(carrier, depth),
        walk(relation, depth),
        sort,
      ),
      TQuotMk(:final arg, :final sort) => TQuotMk(walk(arg, depth), sort),
      TQuotLift(:final fn, :final proof) => TQuotLift(
        walk(fn, depth),
        walk(proof, depth),
      ),
      TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
        walk(lhs, depth),
        walk(rhs, depth),
        walk(proof, depth),
      ),
      TQuotInd(:final motive, :final proof) => TQuotInd(
        walk(motive, depth),
        walk(proof, depth),
      ),
      TProj(:final expr, :final fieldName) => TProj(
        walk(expr, depth),
        fieldName,
      ),
    };
  };

  return walk(term, 0);
}

/// Force a meta-headed neutral with a solved meta to its fully-
/// applied form. If [v] is `VNeutral(NMeta(id) spine)` and `id` is
/// solved, evaluate the solution term and apply the spine (leftmost
/// arg first), returning the resulting Value. Otherwise return [v]
/// unchanged.
///
/// Matches Kovács's `force` operation: drives an unsolved neutral
/// to its solution one layer at a time. Structural conv cases below
/// never see solved metas; the force-at-top pattern keeps them
/// meta-agnostic.
///
/// The optional [topBindings] argument supplies the top-binding
/// registry used to eval the solution. Solutions produced by
/// `_tryUnify` are closed terms modulo TTop references (the quoted
/// rhs may name top-level bindings that were in scope at solve
/// time). Without a topBindings map, such solutions error at
/// eval-time when they reach a `TTop(name)` lookup, because the
/// closure built by `eval(..., ENil)` has no registry to resolve
/// against. Callers thread the outer scope's topBindings so that
/// forced-value closures carry a valid map through any subsequent
/// application or traversal. When omitted we fall back to the bare
/// ENil, safe only when the caller knows all solutions involved
/// are closed ground terms with no TTop references; any caller whose
/// solutions may reference top-level bindings must thread the
/// registry.
Value _forceMetaHead(
  Value v,
  MetaContext metas, [
  Map<String, TopBindingEntry>? topBindings,
]) {
  final spine = _metaHeadAndSpine(v);
  if (spine == null) return v;
  final entry = metas.lookup(spine.$1);
  if (entry is! TermMetaSolved) return v;
  // Evaluate the solution at its declaration site, not under an empty
  // env. `_solutionWellScopedUnderCtx` permits free indices that point
  // into [entry.localCtx], so an open solution (for example a tactic
  // proof committed under the goal's binders) is legal and must resolve
  // those indices against the binders that were in scope when the meta
  // was allocated. The current MetaContext is installed so nested
  // solved metas force as usual. The caller's top-binding registry is
  // merged when it has entries the decl-site env lacks (a meta declared
  // with a bare CNil); `withTopBindings` preserves the binder chain.
  final declEnv = installMetaContext(entry.localCtx, metas).env;
  final Env evalEnv =
      topBindings == null ? declEnv : declEnv.withTopBindings(topBindings);
  var result = eval(entry.solution, evalEnv);
  for (final arg in spine.$2) {
    result = apply(result, arg);
  }
  return result;
}

/// Force a solved metavariable at [value]'s head.
///
/// The quotient check rules dispatch on the *shape* of the expected type (a
/// `VQuot`, a function from one, an equality of injections). An expected type
/// recorded before its head meta was solved is syntactically a neutral, so it
/// is forced here first. Unsolved heads are returned unchanged: no rule can
/// guess the quotient from them.
Value forceHeadMeta(Ctx ctx, Value value) {
  final metas = ctx.metas;
  if (metas == null) return value;
  return _forceMetaHead(value, metas, ctx.env.topBindings);
}

/// Force solved metavariable heads on every entry of [env].
///
/// A closure captures the environment its body was elaborated under. When
/// that environment holds an inserted implicit argument as a metavariable,
/// a later argument's type check can solve the meta while the captured entry
/// still points at the neutral. Evaluation does not consult the meta-context,
/// so a body evaluated under the stale entry gets stuck where the solution
/// would have reduced. The elaborator's application path forces the codomain
/// environment before evaluating the result type for the same reason the
/// kernel's `_Infer(TApp)` does.
Env forceEnvMetaHeads(Env env, MetaContext metas) => _forceEnvMetas(env, metas);

/// If [v] is `VNeutral` whose spine ends in an `NMeta` head, return
/// `(id, spine)` where spine is in leftmost-first order (first-applied
/// first). Otherwise `null`.
(int, List<Value>)? _metaHeadAndSpine(Value v) {
  if (v is! VNeutral) return null;
  final args = <Value>[];
  var n = v.neutral;
  while (n is NApp) {
    args.add(n.arg);
    n = n.fn;
  }
  if (n is! NMeta) return null;
  // Reverse so spine[0] is the leftmost (first-applied) arg: a
  // metavariable applied to its argument spine.
  return (n.id, args.reversed.toList());
}

/// Walk [t] enforcing:
///   * no `TMeta(forbiddenId)` appears (occurs check);
///   * every `TBound(i)` with `i >= depth` points at an index in
///     [allowedAtDepth0] after shifting by `depth` (scope check).
///
/// [depth] counts binders we've descended into since the solution
/// root. References with index `< depth` are locally bound and always
/// fine; references with index `>= depth` must, after subtracting
/// `depth`, lie in the allowed set.
bool _solutionWellScoped(
  Term t,
  int forbiddenId,
  Set<int> allowedAtDepth0,
  int depth,
) {
  switch (t) {
    case TType() ||
        TUnknown() ||
        TSProp() ||
        TProp() ||
        TFree() ||
        TTop() ||
        TRec() ||
        TMutualRec():
      return true;
    case TMeta(:final id):
      return id != forbiddenId;
    case TBound(:final index):
      if (index < depth) return true;
      return allowedAtDepth0.contains(index - depth);
    case TApp(:final fn, :final arg):
      return _solutionWellScoped(fn, forbiddenId, allowedAtDepth0, depth) &&
          _solutionWellScoped(arg, forbiddenId, allowedAtDepth0, depth);
    case TPi(:final domain, :final codomain):
      return _solutionWellScoped(domain, forbiddenId, allowedAtDepth0, depth) &&
          _solutionWellScoped(
            codomain,
            forbiddenId,
            allowedAtDepth0,
            depth + 1,
          );
    case TLam(:final domain, :final body):
      return _solutionWellScoped(domain, forbiddenId, allowedAtDepth0, depth) &&
          _solutionWellScoped(body, forbiddenId, allowedAtDepth0, depth + 1);
    case TLet(:final domain, :final bound, :final body):
      return _solutionWellScoped(domain, forbiddenId, allowedAtDepth0, depth) &&
          _solutionWellScoped(bound, forbiddenId, allowedAtDepth0, depth) &&
          _solutionWellScoped(body, forbiddenId, allowedAtDepth0, depth + 1);
    case TData(:final args):
      for (final a in args) {
        if (!_solutionWellScoped(a, forbiddenId, allowedAtDepth0, depth)) {
          return false;
        }
      }
      return true;
    case TConstr(:final args):
      for (final a in args) {
        if (!_solutionWellScoped(a, forbiddenId, allowedAtDepth0, depth)) {
          return false;
        }
      }
      return true;
    case TQuot(:final carrier, :final relation):
      return _solutionWellScoped(
            carrier,
            forbiddenId,
            allowedAtDepth0,
            depth,
          ) &&
          _solutionWellScoped(relation, forbiddenId, allowedAtDepth0, depth);
    case TQuotMk(:final arg):
      return _solutionWellScoped(arg, forbiddenId, allowedAtDepth0, depth);
    case TQuotLift(:final fn, :final proof):
      return _solutionWellScoped(fn, forbiddenId, allowedAtDepth0, depth) &&
          _solutionWellScoped(proof, forbiddenId, allowedAtDepth0, depth);
    case TQuotSound(:final lhs, :final rhs, :final proof):
      return _solutionWellScoped(lhs, forbiddenId, allowedAtDepth0, depth) &&
          _solutionWellScoped(rhs, forbiddenId, allowedAtDepth0, depth) &&
          _solutionWellScoped(proof, forbiddenId, allowedAtDepth0, depth);
    case TQuotInd(:final motive, :final proof):
      return _solutionWellScoped(motive, forbiddenId, allowedAtDepth0, depth) &&
          _solutionWellScoped(proof, forbiddenId, allowedAtDepth0, depth);
    case TProj(:final expr):
      return _solutionWellScoped(expr, forbiddenId, allowedAtDepth0, depth);
    case TMatch(:final scrutinee, :final motive, :final cases):
      if (!_solutionWellScoped(
        scrutinee,
        forbiddenId,
        allowedAtDepth0,
        depth,
      )) {
        return false;
      }
      if (motive != null &&
          !_solutionWellScoped(motive, forbiddenId, allowedAtDepth0, depth)) {
        return false;
      }
      for (final c in cases) {
        if (!_solutionWellScoped(
          c.body,
          forbiddenId,
          allowedAtDepth0,
          depth + c.nBinders,
        )) {
          return false;
        }
      }
      return true;
  }
}

/// Close a [Value] over all binders in [ctx], producing the Value
/// of type `(outer-binders) → original-type`.
///
/// The elaborator uses this to give inserted implicit metas a closed
/// type that admits solutions referencing outer binders; the tactic
/// engine uses it for `apply`'s implicit arguments, which are solved
/// by conversion against the goal.
///
/// Builds a VPi chain outermost-first. The domains come from the
/// ctx's binder types; the codomain at each layer is a closure over
/// the extended env. We quote the original type into a Term at
/// ctx.level, wrap that term in the Pi chain, then eval once under
/// an empty env to produce the Value.
Value closeValueOverCtx(Value type, Ctx ctx) {
  if (ctx is CNil) return type;
  // Collect binder types innermost-first by walking the Ctx.
  final binderTypes = <Value>[];
  var c = ctx;
  while (c is CCons) {
    binderTypes.add(c.type);
    c = c.rest;
  }
  // Quote the body type at ctx.level so TBound references in it
  // are valid under the same depth as the Pi chain we're about
  // to build.
  final Term body = quote(ctx.level, type);
  // Wrap in Pi chain: innermost binder (at TBound(0)) has its type
  // quoted at the corresponding earlier depth.
  //
  // binderTypes[0] is the innermost binder (current depth - 1);
  // binderTypes.last is the outermost (depth 0). To build the Pi
  // outermost-first, iterate binderTypes in reverse so the
  // outermost wraps last.
  //
  // Each binder's type at its binding depth: binder at level k was
  // bound when the depth was k; quoting its type at depth k gives
  // a term valid in the outer scope up to level k. Which is what
  // we want.
  var curBody = body;
  // Iterate innermost-first: wrap Pi(binderType, curBody) with
  // binderType quoted at its own depth.
  var depth = ctx.level;
  for (var i = 0; i < binderTypes.length; i++) {
    depth -= 1;
    final domT = quote(depth, binderTypes[i]);
    curBody = TPi(domT, curBody);
  }
  // Eval under an env carrying the ctx's registries (NOT a bare ENil):
  // the closed Pi's codomain closures may now reference `TTop(name)`
  // for a guarded recursive `fun`, and forcing
  // such a closure later (e.g. in `_tryUnify`'s domain walk) must
  // resolve the top binding. A bare ENil has no registry and throws
  // "TTop(map) with no matching entry". The Pi chain is closed (its
  // body's free TBounds are bound by its own λ-binders), so the env
  // contributes only the dataDecls/topBindings registries, never stray
  // bound values.
  final closingEnv = ENil.withRegistries(
    dataDecls: ctx.env.dataDecls,
    topBindings: ctx.env.topBindings,
  );
  return eval(curBody, closingEnv);
}

/// The registries an evaluated closed type needs: `TTop` references inside
/// its closures must resolve, so a bare [ENil] is not enough.
Env _registryEnvOf(Ctx ctx) => ENil.withRegistries(
  dataDecls: ctx.env.dataDecls,
  topBindings: ctx.env.topBindings,
);

/// The value of `(x : domain) -> body`, for a [body] that does not mention
/// the binder.
///
/// Both parts are quoted at their binding depths and the closed Pi chain is
/// evaluated once, the shape [closeValueOverCtx] uses.
Value arrowType(Ctx ctx, Value domain, Value body) {
  final level = ctx.level;
  return eval(
    TPi(quote(level, domain), quote(level + 1, body)),
    _registryEnvOf(ctx),
  );
}

/// The value of `(x : A) -> (y : A) -> Prop`: the type a quotient relation
/// must inhabit.
Value quotRelationType(Ctx ctx, Value carrier) {
  final level = ctx.level;
  return eval(
    TPi(quote(level, carrier), TPi(quote(level + 1, carrier), const TProp())),
    _registryEnvOf(ctx),
  );
}

/// The value of `(x : A) -> (y : A) -> R x y -> Eq B (f x) (f y)`: the type a
/// `lift` compatibility proof must inhabit.
///
/// [fn] is the function being lifted and [body] the result type; both are
/// values that may mention the context's binders, so each part is quoted at
/// the depth of the Pi chain segment it sits under.
Value quotLiftCompatibilityType(
  Ctx ctx, {
  required Value carrier,
  required Value relation,
  required Value fn,
  required Value body,
  required Level resultLevel,
}) {
  final level = ctx.level;
  final x = VNeutral(NVar(level));
  final y = VNeutral(NVar(level + 1));
  final relationXY = apply(apply(relation, x, ctx.dataDecls), y, ctx.dataDecls);
  final equation = VData(
    'Eq',
    [body, apply(fn, x, ctx.dataDecls), apply(fn, y, ctx.dataDecls)],
    levels: [resultLevel],
  );
  return eval(
    TPi(
      quote(level, carrier),
      TPi(
        quote(level + 1, carrier),
        TPi(quote(level + 2, relationXY), quote(level + 3, equation)),
      ),
    ),
    _registryEnvOf(ctx),
  );
}

/// True when [outer]'s binders are the same values as the outermost
/// `outer.depth` binders of [env].
///
/// A value built in a shallower context closes over the outer binders of
/// the deeper context, so the match is a suffix in the innermost-first
/// environment.
bool _envSuffixMatches(Env outer, Env env) {
  final d = outer.depth;
  final depth = env.depth;
  if (d > depth) return false;
  final offset = depth - d;
  for (var i = 0; i < d; i++) {
    if (!identical(outer.lookup(i), env.lookup(i + offset))) return false;
  }
  return true;
}

/// Drop the innermost binders of [ctx] until its level equals [depth].
Ctx _ctxToDepth(Ctx ctx, int depth) {
  var c = ctx;
  while (c.level > depth) {
    c = switch (c) {
      CCons(:final rest) => rest,
      CNil() => c,
    };
  }
  return c;
}

/// The sort of the result family at a fresh quotient element.
///
/// Shared by `Quot.lift` (whose codomain must not depend on the binder)
/// and `Quot.ind` (whose codomain is the motive's result).
Value _quotCodomainResultSort(Ctx ctx, Value binderType, Closure codomain) {
  // Infer the codomain term in the closure's own context, extended with a
  // fresh quotient element. Inferring the quoted value instead would
  // unfold a stuck lift into a `TQuotLift`, which has no infer rule.
  if (_envSuffixMatches(codomain.env, ctx.env)) {
    final prefix = _ctxToDepth(ctx, codomain.env.depth);
    return infer(prefix.extend(binderType), codomain.body);
  }
  // A closure from a different environment: classify the evaluated
  // codomain conservatively. A shape that cannot be classified is not a
  // proven proposition, so the caller rejects it rather than accepting a
  // possible Type-sorted family.
  final q = VNeutral(NVar(ctx.level));
  final pq = eval(codomain.body, codomain.env.extend(q));
  return _inferValueType(pq, ctx.dataDecls) ?? const VUnknown();
}

/// The sort of `Quot.lift`'s result type `B`.
Value quotLiftResultSort(Ctx ctx, VQuot quot, Closure codomain) =>
    _quotCodomainResultSort(ctx, quot, codomain);

/// The sort of the motive's result `P q` under a fresh quotient element.
///
/// `Quot.ind` eliminates into `Prop`; a `Type`- or `SProp`-sorted family
/// is rejected with `QuotIndNeedsPropResult`.
Value quotIndResultSort(Ctx ctx, VQuot quot, Closure codomain) =>
    _quotCodomainResultSort(ctx, quot, codomain);

/// The motive term and the injection-proof type for `Quot.ind`.
///
/// The motive is `(q : Quot A R) => P q`, built from the expected codomain.
/// The proof type is `(a : A) -> P (Quot.mk a)`.
({Term motive, Value proofType}) quotIndParts(
  Ctx ctx,
  VQuot quot,
  Closure codomain,
) {
  final level = ctx.level;
  final q = VNeutral(NVar(level));
  final pq = eval(codomain.body, codomain.env.extend(q));
  final motive = TLam(quote(level, quot), quote(level + 1, pq));
  final a = VNeutral(NVar(level));
  final pMkA = eval(codomain.body, codomain.env.extend(VQuotMk(a, quot.sort)));
  final proofType = eval(
    TPi(quote(level, quot.carrier), quote(level + 1, pMkA)),
    _registryEnvOf(ctx),
  );
  return (motive: motive, proofType: proofType);
}

/// The expected motive `P` as a value, for converting a stored motive
/// against the family the expected function type names.
Value quotIndMotiveValue(Ctx ctx, VQuot quot, Closure codomain) =>
    VLam(quot, codomain);

/// Decompose an expected `Eq (Quot A R) (Quot.mk a) (Quot.mk b)`, the shape
/// `Quot.sound` needs. Returns null when [expected] is not that shape, the
/// quotient is not `Type`-sorted, or the equality's level argument does not
/// match the quotient's `Type` level.
({VQuot quot, Value lhs, Value rhs})? quotSoundShape(
  Value expected, {
  MetaContext? metas,
}) {
  if (expected is! VData ||
      expected.name != 'Eq' ||
      expected.args.length != 3 ||
      expected.levels.length != 1) {
    return null;
  }
  final quot = expected.args[0];
  final lhs = expected.args[1];
  final rhs = expected.args[2];
  if (quot is! VQuot) return null;
  if (lhs is! VQuotMk || rhs is! VQuotMk) return null;
  final quotSort = quot.sort;
  if (quotSort is! VType) return null;
  if (!_sortValuesEqual(lhs.sort, quotSort, metas) ||
      !_sortValuesEqual(rhs.sort, quotSort, metas)) {
    return null;
  }
  var eqLevel = _materializeLevel(expected.levels.single, metas);
  var quotLevel = _materializeLevel(quotSort.level, metas);
  if (!levelEq(eqLevel, quotLevel)) {
    final pending = _maybePostponeLevel(
      eqLevel,
      quotLevel,
      LevelConstraintRelation.eq,
      metas,
      null,
    );
    eqLevel = _materializeLevel(expected.levels.single, metas);
    quotLevel = _materializeLevel(quotSort.level, metas);
    if (!levelEq(eqLevel, quotLevel) && pending == null) return null;
  }
  return (quot: quot, lhs: lhs.arg, rhs: rhs.arg);
}

/// Wrap [body], open at [ctx]'s level, in a λ-chain over the context.
///
/// The inverse shape of [closeValueOverCtx]: binder `i`'s domain is
/// quoted at its binding depth, and the final body sits under the whole
/// chain. The body's free de Bruijn indices refer to the same binders in
/// the same order, so they need no shifting. Used to commit an open
/// proof term to a meta declared with the closed `Π ctx. T` type.
Term closeTermOverCtx(Term body, Ctx ctx) {
  if (ctx is CNil) return body;
  final binderTypes = <Value>[];
  var c = ctx;
  while (c is CCons) {
    binderTypes.add(c.type);
    c = c.rest;
  }
  var term = body;
  var depth = ctx.level;
  for (var i = 0; i < binderTypes.length; i++) {
    depth -= 1;
    term = TLam(quote(depth, binderTypes[i]), term);
  }
  return term;
}

/// Install [metas] on an arbitrary [ctx], rebuilding the chain when the
/// context was created without one. Meta contexts are usually threaded
/// through the root `CNil`, but a context captured for a meta may predate
/// the install; the audit and the solve-time check both need it.
Ctx installMetaContext(Ctx ctx, MetaContext metas) {
  if (identical(ctx.metas, metas)) return ctx;
  if (ctx is CNil) {
    return CNil.withRegistries(
      dataDecls: ctx.dataDecls,
      topBindings: ctx.topBindings,
      metas: metas,
    );
  }
  final c = ctx as CCons;
  return CCons(
    c.type,
    c.value,
    c.neutral,
    c.env,
    c.level,
    installMetaContext(c.rest, metas),
  );
}

/// Check a candidate meta solution against the type recorded when the
/// meta was created, in its creation context. Throws a [DoxaCheckError]
/// on mismatch.
///
/// When the expected type is a Pi and the solution a λ-chain, peel both
/// in lockstep: the solution was built against those domains, so the
/// annotations are compared by conversion and only the final body is
/// checked. Re-inferring the annotations standalone rejects legitimate
/// pattern-unification solutions whose quoted stuck forms (a `TMatch`
/// with a null motive) are well-typed only under the expected type.
/// This is the check-mode λ rule without that re-inference.
///
/// Used by the unifier before committing a solution (so an unsound
/// candidate is rejected at the application that triggered it) and by
/// `checkDeclResult`'s audit (the backstop for solutions committed
/// directly through the API).
bool checkMetaSolution(Ctx ctx, Term solution, Value expected) {
  final beforeConstraints = ctx.metas?.nextConstraintId ?? 0;
  bool levelOnlyAdded() {
    final metas = ctx.metas;
    if (metas == null) return true;
    for (final c in metas.constraints) {
      if (c.id >= beforeConstraints && c is! DeferredLevelConstraint) {
        return false;
      }
    }
    return true;
  }

  bool isLevelPostponement(ConvPostponed pending) {
    final metas = ctx.metas;
    if (metas == null) return false;
    for (final c in metas.constraints) {
      if (c.id == pending.constraintId) return c is DeferredLevelConstraint;
    }
    return false;
  }

  var c = ctx;
  var t = solution;
  var e = expected;
  while (e is VPi && t is TLam) {
    final annotV = eval(t.domain, c.env);
    final domainResult = subtype(
      c.level,
      e.domain,
      annotV,
      dataDecls: c.dataDecls,
      metas: c.metas,
      topBindings: c.env.topBindings,
    );
    if (domainResult is ConvMismatch) {
      throw TypeMismatch(e.domain, annotV, domainResult, level: c.level);
    }
    if (domainResult is ConvPostponed) {
      if (!isLevelPostponement(domainResult)) return false;
    }
    c = c.extend(e.domain);
    final fresh = VNeutral(NVar(c.level - 1));
    e = eval(e.codomain.body, e.codomain.env.extend(fresh));
    t = t.body;
  }
  check(c, t, e);
  final afterConstraints = ctx.metas?.nextConstraintId ?? 0;
  if (afterConstraints != beforeConstraints && !levelOnlyAdded()) {
    return false;
  }
  return true;
}

/// verify the candidate solution [t] is
/// well-scoped under the meta's declaration-site [localCtx].
///
/// A free de-Bruijn index in [t] (one with index `>= depth`, where
/// `depth` is the number of binders entered since the root) is
/// interpreted as a reference to a binder in the enclosing
/// declaration context. That reference is **valid** iff the
/// corresponding binder was already in scope when the meta was
/// allocated, i.e. its depth-adjusted index falls within
/// `[0, localCtx.level)`. An index that points past the
/// declaration-site context's depth would escape the meta's
/// scope; Lean 4's assignment check rejects exactly that case.
///
/// Iterative structure (explicit work list) preserves Doxa's
/// SPEC §4.5 no-Dart-stack-per-syntax-layer invariant: the
/// 10k-VMatch pin exercises solve-time paths at
/// depth 10 000, so the walker must not grow the Dart stack
/// per `TMatch` or `TLam` arm.
bool _solutionWellScopedUnderCtx(Term t, Ctx localCtx) {
  final allowedOuter = localCtx.level;
  // Work list of (term, walker depth). depth = count of binders
  // entered since the solution root.
  final stack = <(Term, int)>[(t, 0)];
  while (stack.isNotEmpty) {
    final (cur, depth) = stack.removeLast();
    switch (cur) {
      case TType() ||
          TUnknown() ||
          TSProp() ||
          TProp() ||
          TFree() ||
          TTop() ||
          TRec() ||
          TMutualRec() ||
          TMeta():
        // TType/TUnknown/TProp/TFree/TTop/TRec: no indices.
        // TMeta: own indices are interpreted via the nested meta's
        // own localCtx; an unsolved TMeta here is legal, the
        // delayed records handle spine-sensitive cases. The
        // occurs check already ran at solve time.
        break;
      case TBound(:final index):
        if (index < depth) break;
        final outerIdx = index - depth;
        if (outerIdx >= allowedOuter) return false;
      case TApp(:final fn, :final arg):
        stack.add((fn, depth));
        stack.add((arg, depth));
      case TPi(:final domain, :final codomain):
        stack.add((domain, depth));
        stack.add((codomain, depth + 1));
      case TLam(:final domain, :final body):
        stack.add((domain, depth));
        stack.add((body, depth + 1));
      case TLet(:final domain, :final bound, :final body):
        stack.add((domain, depth));
        stack.add((bound, depth));
        stack.add((body, depth + 1));
      case TData(:final args):
        for (final a in args) {
          stack.add((a, depth));
        }
      case TConstr(:final args):
        for (final a in args) {
          stack.add((a, depth));
        }
      case TQuot(:final carrier, :final relation):
        stack.add((carrier, depth));
        stack.add((relation, depth));
      case TQuotMk(:final arg):
        stack.add((arg, depth));
      case TQuotLift(:final fn, :final proof):
        stack.add((fn, depth));
        stack.add((proof, depth));
      case TQuotSound(:final lhs, :final rhs, :final proof):
        stack.add((lhs, depth));
        stack.add((rhs, depth));
        stack.add((proof, depth));
      case TQuotInd(:final motive, :final proof):
        stack.add((motive, depth));
        stack.add((proof, depth));
      case TProj(:final expr):
        stack.add((expr, depth));
      case TMatch(:final scrutinee, :final motive, :final cases):
        stack.add((scrutinee, depth));
        if (motive != null) stack.add((motive, depth));
        for (final c in cases) {
          stack.add((c.body, depth + c.nBinders));
        }
    }
  }
  return true;
}

/// True iff `dataDecl` admits SPEC §8.2 singleton elimination into Type:
/// the inductive has at most one constructor, and that constructor has
/// no "informative" args.
///
/// An arg is "informative" when its value carries runtime-data content.
/// An arg is non-informative when it's either (a) Prop-sorted
/// (proof-irrelevant, no content) or (b) index-determined (its value
/// is forced by the ctor's resultIndices via pattern-refinement
/// unification, no runtime content leaks).
///
/// The (b) clause is what lets `Eq.refl : (x: A) -> Eq[A] x x` admit
/// singleton elim: `x` is Type-sorted, but its value is uniquely
/// determined by the scrutinee's indices (both `Eq`'s indices equal
/// `x`), so the pattern `refl x` on a scrutinee of type `Eq[A] a b`
/// forces `x = a = b`, no additional runtime information beyond what
/// the scrutinee already carries.
///
/// Implementation: an arg at ctor-arg-depth `j` counts as index-
/// determined iff its TBound index (from inside the ctor's arg
/// telescope) appears as the HEAD of at least one `resultIndices`
/// entry. We walk each resultIndex term and collect the set of TBound
/// indices mentioned at non-param positions; an arg is forced iff its
/// own binder is in that set.
///
/// Note: we intentionally keep this check first-order (appears-as-head
/// in resultIndices). More elaborate determinism analysis (e.g. an arg
/// forced through a non-invertible function in resultIndices) is Phase
/// 13's pattern-unification territory. The first-order rule is what
/// Lean 4 and Coq ship and what covers every stdlib proof.
///
/// Examples:
///   * `data Eq[A] : A -> A -> Prop { refl : (x: A) -> Eq[A] x x }`,
///     refl's one arg `x` is mentioned as a resultIndex head → index-
///     determined → admits. Matches Lean 4's `Eq.rec` singleton-elim.
///   * `data And[A: Prop, B: Prop] : Prop { conj : A -> B -> And[A,B] }`,
///     conj's args have Prop-sorted types → non-informative →
///     admits.
///   * `data Or[A: Prop, B: Prop] : Prop { inl : A -> Or; inr : B -> Or }`,
///     2 ctors → rejects (large-elim is unsound for Or).
///   * `data Box : Prop { box : Nat -> Box }`, box's arg is
///     Type-sorted AND doesn't appear in resultIndices → informative
///     → rejects.
///
/// Runs at match-check time. Cost is one `infer` per ctor arg + a
/// small term walk per resultIndex, bounded by the ctor's arity.
/// Public entry to [_admitsSingletonElimImpl]. Used by the elab site
/// to decide whether a data decl needs a `T.rect`
/// large-elim variant alongside the default `T.rec`.
bool admitsSingletonElim(DataDecl dataDecl, Ctx baseCtx) =>
    _admitsSingletonElim(dataDecl, baseCtx);

bool _admitsSingletonElim(DataDecl dataDecl, Ctx baseCtx) {
  // Only meaningful for Prop-sorted data.
  if (dataDecl.sort is! TProp) return false;
  // Zero ctors (e.g. a `False : Prop {}` absurdity type): vacuously
  // admits, the match is unreachable, any motive sort is fine.
  if (dataDecl.ctors.isEmpty) return true;
  // More than one ctor: never admits. Accepting would let the user
  // case-split on a proof into different runtime values, violating
  // proof-irrelevance.
  if (dataDecl.ctors.length > 1) return false;

  final ctor = dataDecl.ctors.first;
  final argCount = ctor.args.length;

  // Collect the set of TBound indices (from INSIDE the ctor's arg
  // telescope) mentioned as heads of resultIndices. These args are
  // index-determined and therefore non-informative.
  final indexDetermined = <int>{};
  for (final idx in ctor.resultIndices) {
    _collectHeadBounds(idx, indexDetermined);
  }

  // Build a telescope Ctx with the data's params bound as fresh
  // neutrals. Arg types are closed under params + preceding args,
  // so we extend incrementally as we walk.
  var ctx = baseCtx;
  for (final p in dataDecl.params) {
    final domV = eval(p.type, ctx.env);
    ctx = ctx.extend(domV);
  }

  // Classify each arg. An arg is non-informative iff either:
  //   (a) its type's sort is Prop, OR
  //   (b) its TBound index (from innermost = last-arg) is in the
  //       index-determined set.
  for (var j = 0; j < argCount; j++) {
    final arg = ctor.args[j];
    // Innermost arg has TBound index 0; arg[j] has index argCount-1-j.
    final argDeBruijn = argCount - 1 - j;
    final indexForced = indexDetermined.contains(argDeBruijn);
    if (!indexForced) {
      final argSort = infer(ctx, arg.type);
      if (argSort is! VProp) return false;
    }
    // Extend ctx for the next arg's type (closed under this binder).
    final argTypeV = eval(arg.type, ctx.env);
    ctx = ctx.extend(argTypeV);
  }
  return true;
}

/// Shift every `TBound(j)` in [term] where `j >= threshold` by
/// [shiftBy]. Used by `synthRecursorType` to relocate TBound
/// references to outer binders (e.g. data-type params) when the
/// recursor-type construction inserts new binders between the
/// index telescope and the params (methods + motive).
///
/// Binders introduced INSIDE [term] (under TPi/TLam/TLet) bump the
/// threshold accordingly so inner binders stay unshifted.
///
/// `TApp*(TMeta(id), σ)` subterms receive a uniform
/// shift. A σ argument was emitted against the meta's declaration
/// ctx by `_insertImplicits` (as `TApp(_, TBound(k))` for
/// k ∈ [0, ctx.level)), and the meta's declaration ctx contains no
/// arm-local binders from an enclosing walker. Every `TBound` in σ
/// is therefore an outer-scope
/// reference from σ's viewpoint; the threshold rule used for the
/// enclosing term's own arm-local-vs-outer discipline does not
/// apply. [uniShift] shifts all σ TBounds uniformly by [shiftBy]
/// past any binders introduced inside σ itself, preserving σ's
/// semantic reference to emission-site binders across the
/// enclosing wrap.
Term _shiftTBoundPastThreshold(
  Term term, {
  required int threshold,
  required int shiftBy,
}) {
  Term uniShift(Term t, int depth) => switch (t) {
    TBound(:final index) when index >= depth => TBound(index + shiftBy),
    TBound() => t,
    TType() ||
    TUnknown() ||
    TSProp() ||
    TProp() ||
    TFree() ||
    TTop() ||
    TRec() ||
    TMutualRec() ||
    TMeta() => t,
    TApp(:final fn, :final arg) => TApp(
      uniShift(fn, depth),
      uniShift(arg, depth),
    ),
    TPi(:final domain, :final codomain, :final name, :final icit) => TPi(
      uniShift(domain, depth),
      uniShift(codomain, depth + 1),
      name: name,
      icit: icit,
    ),
    TLam(:final domain, :final body, :final name, :final icit) => TLam(
      uniShift(domain, depth),
      uniShift(body, depth + 1),
      name: name,
      icit: icit,
    ),
    TLet(:final domain, :final bound, :final body, :final name) => TLet(
      uniShift(domain, depth),
      uniShift(bound, depth),
      uniShift(body, depth + 1),
      name: name,
    ),
    TData(:final name, :final args, :final levels) => TData(name, [
      for (final a in args) uniShift(a, depth),
    ], levels: levels),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [
        for (final a in args) uniShift(a, depth),
      ], levels: levels),
    TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
      uniShift(scrutinee, depth),
      motive == null ? null : uniShift(motive, depth),
      [
        for (final c in cases)
          TMatchCase(
            c.ctorName,
            c.nBinders,
            uniShift(c.body, depth + c.nBinders),
            c.binderNames,
            span: c.span,
          ),
      ],
    ),
    TQuot(:final carrier, :final relation, :final sort) => TQuot(
      uniShift(carrier, depth),
      uniShift(relation, depth),
      sort,
    ),
    TQuotMk(:final arg, :final sort) => TQuotMk(uniShift(arg, depth), sort),
    TQuotLift(:final fn, :final proof) => TQuotLift(
      uniShift(fn, depth),
      uniShift(proof, depth),
    ),
    TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
      uniShift(lhs, depth),
      uniShift(rhs, depth),
      uniShift(proof, depth),
    ),
    TQuotInd(:final motive, :final proof) => TQuotInd(
      uniShift(motive, depth),
      uniShift(proof, depth),
    ),
    TProj(:final expr, :final fieldName) => TProj(
      uniShift(expr, depth),
      fieldName,
    ),
  };

  Term walk(Term t, int depth) => switch (t) {
    TBound(:final index) when index >= threshold + depth => TBound(
      index + shiftBy,
    ),
    TBound() => t,
    TType() ||
    TUnknown() ||
    TSProp() ||
    TProp() ||
    TFree() ||
    TTop() ||
    TRec() ||
    TMutualRec() ||
    TMeta() => t,
    TApp(:final fn, :final arg) =>
      (() {
        final hs = _termHeadTMetaAndSpine(t);
        if (hs != null) {
          Term rebuilt = TMeta(hs.$1);
          for (final a in hs.$2) {
            rebuilt = TApp(rebuilt, uniShift(a, depth));
          }
          return rebuilt;
        }
        return TApp(walk(fn, depth), walk(arg, depth));
      })(),
    TPi(:final domain, :final codomain, :final name, :final icit) => TPi(
      walk(domain, depth),
      walk(codomain, depth + 1),
      name: name,
      icit: icit,
    ),
    TLam(:final domain, :final body, :final name, :final icit) => TLam(
      walk(domain, depth),
      walk(body, depth + 1),
      name: name,
      icit: icit,
    ),
    TLet(:final domain, :final bound, :final body, :final name) => TLet(
      walk(domain, depth),
      walk(bound, depth),
      walk(body, depth + 1),
      name: name,
    ),
    TData(:final name, :final args, :final levels) => TData(name, [
      for (final a in args) walk(a, depth),
    ], levels: levels),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [
        for (final a in args) walk(a, depth),
      ], levels: levels),
    TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
      walk(scrutinee, depth),
      motive == null ? null : walk(motive, depth),
      [
        for (final c in cases)
          TMatchCase(
            c.ctorName,
            c.nBinders,
            walk(c.body, depth + c.nBinders),
            c.binderNames,
            span: c.span,
          ),
      ],
    ),
    TQuot(:final carrier, :final relation, :final sort) => TQuot(
      walk(carrier, depth),
      walk(relation, depth),
      sort,
    ),
    TQuotMk(:final arg, :final sort) => TQuotMk(walk(arg, depth), sort),
    TQuotLift(:final fn, :final proof) => TQuotLift(
      walk(fn, depth),
      walk(proof, depth),
    ),
    TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
      walk(lhs, depth),
      walk(rhs, depth),
      walk(proof, depth),
    ),
    TQuotInd(:final motive, :final proof) => TQuotInd(
      walk(motive, depth),
      walk(proof, depth),
    ),
    TProj(:final expr, :final fieldName) => TProj(walk(expr, depth), fieldName),
  };
  return walk(term, 0);
}

/// Walk [term] collecting every [TBound] index whose binder is within
/// the ctor-arg telescope (i.e. index < argCount) that appears as a
/// HEAD position in the resultIndex expression.
///
/// We conservatively treat any TBound reached by the walk as
/// "mentioned", more aggressive analysis (distinguishing head vs.
/// argument positions) would let in a few more singleton admissions
/// but is not needed for `Eq` or any stdlib inductive we target.
void _collectHeadBounds(Term term, Set<int> acc) {
  switch (term) {
    case TBound(:final index):
      acc.add(index);
    case TApp(:final fn, :final arg):
      _collectHeadBounds(fn, acc);
      _collectHeadBounds(arg, acc);
    case TConstr(:final args):
      for (final a in args) {
        _collectHeadBounds(a, acc);
      }
    case TData(:final args):
      for (final a in args) {
        _collectHeadBounds(a, acc);
      }
    // Other term shapes (TPi, TLam, TLet, TMatch, TType, TProp, TFree,
    // TTop, TRec) don't appear in a well-typed ctor resultIndex for
    // inductives. Conservative no-op on unsupported shapes.
    default:
      return;
  }
}

/// Compute the sort of a Pi type from its domain and codomain sorts,
/// per the PTS rules in SPEC §8.2.
///
///   cod = Prop                  => Pi : Prop     (impredicative Prop)
///   cod = Type m, dom = Prop    => Pi : Type m
///   cod = Type m, dom = Type n  => Pi : Type (max n m)
Value _piSort(_Sort domSort, _Sort codSort) {
  // Impredicative: codomain in Prop or SProp means Pi is in the same
  // impredicative sort, regardless of the domain's sort.
  if (codSort is _Prop) return const VProp();
  if (codSort is _SProp) return const VSProp();
  // Otherwise codSort is Type m.
  final codLevel = (codSort as _TypeN).level;
  // Domain contributes its level; Prop and SProp are treated as level
  // 0 here (Prop/SProp -> Type m) : Type m.
  final domLevel =
      (domSort is _Prop || domSort is _SProp) ? _l0 : (domSort as _TypeN).level;
  return VType(_normalizeLevel(LMax(domLevel, codLevel)));
}

// ---------------------------------------------------------------------------
// Inductive-type telescope helpers
// ---------------------------------------------------------------------------

/// Seed a telescope environment with the registries carried by [ctx].
///
/// Constructor argument types and result indices were elaborated in the
/// full top-level environment, so evaluating them needs the same
/// registries: an index expression headed by a top-level binding (for
/// example `D (plus n m)`) resolves through `TTop`, and without the
/// registry `eval` aborts on a missing entry. The returned env has depth
/// zero, so it seeds a telescope exactly like a bare `ENil`.
Env _teleEnvFor(Ctx ctx) => ENil.withRegistries(
  dataDecls: ctx.dataDecls,
  topBindings: ctx.env.topBindings,
);

/// Return the telescope entry at position [index] of the combined
/// telescope for an inductive-type inference.
///
/// For a TData head inference, the combined telescope is
/// `dataDecl.params ++ dataDecl.indices` (length
/// `params.length + indices.length`).
///
/// For a TConstr head inference, the combined telescope is
/// `dataDecl.params ++ ctorDecl.args` (length
/// `params.length + ctorDecl.args.length`).
///
/// In both cases the entries' types are closed under the telescope's
/// own preceding binders, which is exactly what eval expects when the
/// telescope is walked under an accumulating env.
TelescopeEntry _indexTelescope(
  DataDecl dataDecl,
  CtorDecl? ctorDecl,
  int index,
) {
  final paramsLen = dataDecl.params.length;
  if (index < paramsLen) return dataDecl.params[index];
  final after = index - paramsLen;
  if (ctorDecl == null) {
    return dataDecl.indices[after];
  }
  return ctorDecl.args[after];
}

/// Compute the next `_Step` for checking match arm at [armIndex].
///
/// Extends the ctx with the arm's binder types (for ctor arms) and
/// schedules `_Check(armCtx, body, expected)`, preceded by a
/// `_CheckMatchArm` frame that advances to the next arm once the
/// check finishes.
///
/// Ctor arg types are evaluated under a telescope env made of
/// `paramsV` (the scrutinee's type's params). Per-arm index refinement and
/// scrutinee substitution are applied by [refineMatchArmExpected] below.
_Step _checkMatchArmStep(
  Ctx ctx,
  TMatch matchTerm,
  DataDecl dataDecl,
  List<Value> paramsV,
  List<Value> indicesV,
  int armIndex,
  Value expected,
  List<_Frame> stack,
) {
  final arm = matchTerm.cases[armIndex];
  stack.add(
    _CheckMatchArm(
      ctx: ctx,
      matchTerm: matchTerm,
      dataDecl: dataDecl,
      paramsV: paramsV,
      indicesV: indicesV,
      armIndex: armIndex,
      expected: expected,
    ),
  );
  if (arm.isWildcard) {
    // Wildcard arm: ctx unchanged; check body against expected.
    return _Check(ctx, arm.body, expected);
  }
  // Ctor arm: find the ctor, extend ctx with its arg types.
  CtorDecl? ctorDecl;
  for (final c in dataDecl.ctors) {
    if (c.name == arm.ctorName) {
      ctorDecl = c;
      break;
    }
  }
  if (ctorDecl == null) {
    // Elaborator should have rejected this via UnknownCtorInMatch.
    throw StateError(
      'match: arm ctor "${arm.ctorName}" not registered in '
      '${dataDecl.name}, elaborator invariant violation.',
    );
  }
  // Evaluate each arg's type under the telescope env. The telescope
  // env at arg[j] sees [params..., args[0], ..., args[j-1]]. Params
  // come from paramsV (already Values); prior args are fresh neutrals
  // placed at the caller's ctx levels since we're about to extend ctx
  // with them.
  // Seed with the ctx's registries: the ctor's arg types and result
  // indices may reference top-level bindings (an index expression like
  // `plus n m`), which `eval` resolves through `TTop`.
  var teleEnv = _teleEnvFor(ctx);
  // Inject params into teleEnv (innermost-first: params[p-1] at
  // TBound(0), params[0] at TBound(p-1)).
  for (var i = 0; i < paramsV.length; i++) {
    teleEnv = teleEnv.extend(paramsV[i]);
  }
  var armCtx = ctx;
  for (var j = 0; j < ctorDecl.args.length; j++) {
    final argTypeV = eval(ctorDecl.args[j].type, teleEnv);
    armCtx = armCtx.extend(argTypeV);
    // Extend teleEnv with a fresh neutral for this arg (the arg
    // binder is now in scope for subsequent arg types).
    teleEnv = teleEnv.extend(VNeutral(NVar(armCtx.level - 1)));
  }
  // Check whether this ctor arm is unreachable: if any
  // scrutinee-index / ctor-result-index pair has a telescope-
  // fresh neutral on one side and a VConstr on the other, the
  // arm can never fire.  In that case skip the body check;
  // the arm is dead code and any body is valid.
  var armReachable = true;
  if (indicesV.isNotEmpty && ctorDecl.resultIndices.isNotEmpty) {
    checkReach:
    for (
      var i = 0;
      i < ctorDecl.resultIndices.length && i < indicesV.length;
      i++
    ) {
      final ctorIdxV = eval(ctorDecl.resultIndices[i], teleEnv);
      if ((indicesV[i] is VConstr &&
              _isTelescopeNeutral(ctorIdxV, ctx.level)) ||
          (ctorIdxV is VConstr &&
              _isTelescopeNeutral(indicesV[i], ctx.level))) {
        armReachable = false;
        break checkReach;
      }
    }
  }
  if (!armReachable) {
    // Unreachable arm: body is dead code, yield expected.
    return _YieldV(expected);
  }

  // Per-arm refinement: first-order index refinement and the scrutinee
  // substitution apply together for indexed and non-indexed data.
  //
  // The substitution replaces outer scrutinee index variables with the
  // constructor's result indices, refines the data parameter values and arm
  // binder types under that index-only map, and replaces the scrutinee
  // variable with the constructor value carrying the refined parameters.
  // The simultaneous refinement rebuilds outer binder types, so a local
  // hypothesis that mentions the scrutinee or a refined index is usable at
  // the arm's refined type, and a Pi-returning expected type has its body
  // refined at the arm's binder.
  final scrutineeV = eval(matchTerm.scrutinee, ctx.env);
  final refined = refineMatchArmExpected(
    ctx: ctx,
    armCtx: armCtx,
    expected: expected,
    dataName: dataDecl.name,
    ctorName: arm.ctorName,
    nBinders: arm.nBinders,
    binderNames: arm.binderNames,
    paramsV: paramsV,
    scrutineeValue: scrutineeV,
    scrutineeIndicesV: indicesV,
    ctorResultIndexTerms: ctorDecl.resultIndices,
    teleEnv: teleEnv,
  );
  return _Check(refined.armCtx, arm.body, refined.expected!);
}

/// Public entry to the kernel's per-arm first-order refinement.
///
/// The elaborator uses this to compute the refined expected type and arm
/// context for a match arm, so the arm body elaborates against the SAME
/// types the kernel will demand at post-elab check time. The elaborator
/// must build [armCtx] and [teleEnv] exactly as `_checkMatchArmStep`
/// does, params injected innermost-first, then one fresh neutral per ctor
/// arg at the extending ctx levels. Soundness does not rest on this: the
/// kernel re-runs the identical refinement when it checks the produced
/// TMatch.
///
/// Returns the refined expected type (null when [expected] is null) and
/// the refined arm context. The substitution is simultaneous: outer
/// scrutinee index variables map to [ctorResultIndexTerms] evaluated
/// under [teleEnv], the data parameter values and arm binder types refine
/// under that index-only map, and a variable scrutinee maps to
/// `VConstr(dataName, ctorName, [...refinedParamsV, ...ctorArgNeutrals])`.
/// The scrutinee replacement is not applied to the parameter values or arm
/// binder types.
({Value? expected, Ctx armCtx}) refineMatchArmExpected({
  required Ctx ctx,
  required Ctx armCtx,
  required Value? expected,
  required String dataName,
  required String ctorName,
  required int nBinders,
  required List<String?> binderNames,
  required List<Value> paramsV,
  required Value scrutineeValue,
  required List<Value> scrutineeIndicesV,
  required List<Term> ctorResultIndexTerms,
  required Env teleEnv,
}) {
  final level = armCtx.level;
  final env = armCtx.env;
  final indexMap = <int, Value>{};
  final ctorResultIndicesV = <Value>[
    for (final t in ctorResultIndexTerms) eval(t, teleEnv),
  ];
  final pairs =
      scrutineeIndicesV.length < ctorResultIndicesV.length
          ? scrutineeIndicesV.length
          : ctorResultIndicesV.length;
  for (var i = 0; i < pairs; i++) {
    _firstOrderRefineV(
      scrutIdx: scrutineeIndicesV[i],
      ctorIdx: ctorResultIndicesV[i],
      outerLevel: ctx.level,
      substMap: indexMap,
    );
  }
  // Refine the data parameters under the index substitution, without the
  // scrutinee entry, so the arm's constructor value and arm binder types
  // agree with the refined expected type when a parameter mentions a refined
  // index.
  final refinedParamsV =
      indexMap.isEmpty
          ? paramsV
          : <Value>[
            for (final p in paramsV) substNVarsAt(p, indexMap, level, env),
          ];
  // An unnamed pattern binder is not accessible from the arm body, so it
  // must not be substituted directly into binder types: the elaborator's
  // telescope enrichment already rewrites wildcard index binders to the
  // scrutinee's actual indices, and rewriting an outer index variable to the
  // unnamed neutral would disagree with direct uses of that outer variable
  // (for example a guard match's proof argument). Nested replacements such
  // as `succ _` keep the expected type and binder types aligned, so only a
  // direct neutral replacement is kept out of the binder maps.
  final wildcardLevels = <int>{
    for (var k = 0; k < nBinders; k++)
      if (k >= binderNames.length ||
          binderNames[k] == null ||
          binderNames[k] == '_')
        armCtx.level - nBinders + k,
  };
  final binderIndexMap = <int, Value>{...indexMap};
  if (wildcardLevels.isNotEmpty) {
    binderIndexMap.removeWhere(
      (_, replacement) =>
          replacement is VNeutral &&
          replacement.neutral is NVar &&
          wildcardLevels.contains((replacement.neutral as NVar).level),
    );
  }
  final contextMap = <int, Value>{...binderIndexMap};
  final substMap = <int, Value>{...indexMap};
  if (scrutineeValue is VNeutral && scrutineeValue.neutral is NVar) {
    final scrutLevel = (scrutineeValue.neutral as NVar).level;
    final ctorArgNeutrals = <Value>[
      for (var k = 0; k < nBinders; k++)
        VNeutral(NVar(armCtx.level - nBinders + k)),
    ];
    final ctorValue = VConstr(dataName, ctorName, [
      ...refinedParamsV,
      ...ctorArgNeutrals,
    ]);
    substMap[scrutLevel] = ctorValue;
    contextMap[scrutLevel] = ctorValue;
  }
  if (substMap.isEmpty && indexMap.isEmpty) {
    return (expected: expected, armCtx: armCtx);
  }
  return (
    expected:
        expected == null || substMap.isEmpty
            ? expected
            : substNVarsAt(expected, substMap, level, env),
    armCtx: _substNVarsInCtx(
      armCtx,
      contextMap,
      binderIndexMap,
      level,
      env,
      ctx.level,
    ),
  );
}

/// Walk a (scrutIdx, ctorIdx) pair first-order; record refinements.
void _firstOrderRefineV({
  required Value scrutIdx,
  required Value ctorIdx,
  required int outerLevel,
  required Map<int, Value> substMap,
}) {
  // Case 1: scrutIdx is an outer-bound neutral NVar.
  if (scrutIdx is VNeutral && scrutIdx.neutral is NVar) {
    final nvar = scrutIdx.neutral as NVar;
    if (nvar.level < outerLevel) {
      substMap.putIfAbsent(nvar.level, () => ctorIdx);
    }
    return;
  }
  // Case 2: both VConstr, same ctor, descend pairwise.
  if (scrutIdx is VConstr && ctorIdx is VConstr) {
    if (scrutIdx.dataName != ctorIdx.dataName ||
        scrutIdx.ctorName != ctorIdx.ctorName ||
        scrutIdx.args.length != ctorIdx.args.length) {
      return;
    }
    for (var i = 0; i < scrutIdx.args.length; i++) {
      _firstOrderRefineV(
        scrutIdx: scrutIdx.args[i],
        ctorIdx: ctorIdx.args[i],
        outerLevel: outerLevel,
        substMap: substMap,
      );
    }
    return;
  }
  // Case 3: both VData, same name, descend pairwise.
  if (scrutIdx is VData && ctorIdx is VData) {
    if (scrutIdx.name != ctorIdx.name ||
        scrutIdx.args.length != ctorIdx.args.length) {
      return;
    }
    for (var i = 0; i < scrutIdx.args.length; i++) {
      _firstOrderRefineV(
        scrutIdx: scrutIdx.args[i],
        ctorIdx: ctorIdx.args[i],
        outerLevel: outerLevel,
        substMap: substMap,
      );
    }
    return;
  }
  // Case 4: otherwise, first-order refinement can't help.
}

/// [level]-parameterised substitution by absolute level, for callers that
/// hold the arm level but not the [Ctx] (the value-substitution path in
/// [substNVarsAt]).
Term _substByLevelAt(Term term, Map<int, Value> substMap, int level) {
  if (substMap.isEmpty) return term;
  Term walk(Term t, int depth) => switch (t) {
    TBound(:final index) when index >= depth => () {
      final absoluteLevel = level - 1 - (index - depth);
      final solution = substMap[absoluteLevel];
      if (solution == null) return t;
      final solutionT = quote(level, solution);
      return _shiftTBoundPastThreshold(solutionT, threshold: 0, shiftBy: depth);
    }(),
    TBound() => t,
    TType() ||
    TUnknown() ||
    TSProp() ||
    TProp() ||
    TFree() ||
    TTop() ||
    TRec() ||
    TMutualRec() ||
    TMeta() => t,
    TApp(:final fn, :final arg) => TApp(walk(fn, depth), walk(arg, depth)),
    TPi(:final domain, :final codomain, :final name, :final icit) => TPi(
      walk(domain, depth),
      walk(codomain, depth + 1),
      name: name,
      icit: icit,
    ),
    TLam(:final domain, :final body, :final name, :final icit) => TLam(
      walk(domain, depth),
      walk(body, depth + 1),
      name: name,
      icit: icit,
    ),
    TLet(:final domain, :final bound, :final body, :final name) => TLet(
      walk(domain, depth),
      walk(bound, depth),
      walk(body, depth + 1),
      name: name,
    ),
    TData(:final name, :final args, :final levels) => TData(name, [
      for (final a in args) walk(a, depth),
    ], levels: levels),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [
        for (final a in args) walk(a, depth),
      ], levels: levels),
    TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
      walk(scrutinee, depth),
      motive == null ? null : walk(motive, depth),
      [
        for (final c in cases)
          TMatchCase(
            c.ctorName,
            c.nBinders,
            walk(c.body, depth + c.nBinders),
            c.binderNames,
            span: c.span,
          ),
      ],
    ),
    TQuot(:final carrier, :final relation, :final sort) => TQuot(
      walk(carrier, depth),
      walk(relation, depth),
      sort,
    ),
    TQuotMk(:final arg, :final sort) => TQuotMk(walk(arg, depth), sort),
    TQuotLift(:final fn, :final proof) => TQuotLift(
      walk(fn, depth),
      walk(proof, depth),
    ),
    TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
      walk(lhs, depth),
      walk(rhs, depth),
      walk(proof, depth),
    ),
    TQuotInd(:final motive, :final proof) => TQuotInd(
      walk(motive, depth),
      walk(proof, depth),
    ),
    TProj(:final expr, :final fieldName) => TProj(walk(expr, depth), fieldName),
  };
  return walk(term, 0);
}

/// Look up the parameter count for inductive [dataName] in [env]'s
/// registry. Kernel invariant: the elaborator only emits a
/// [VConstr] whose [dataName] is a registered inductive.
int _dataParamCount(Env env, String dataName) {
  final d = env.lookupData(dataName);
  if (d == null) {
    throw StateError(
      'match: scrutinee VConstr(dataName=$dataName) references an '
      'unregistered inductive. Kernel invariant violation.',
    );
  }
  return d.params.length;
}

/// True if [type] is a syntactic recursive occurrence of the inductive
/// [dataName]: i.e. the head of the type (after peeling Pi) is
/// `TData(dataName, ...)`.
///
/// Used by ι-reduction to decide, for each ctor arg, whether to
/// produce a recursive-call value after it. This is a conservative
/// head-check: an arg type whose outer shape is `Vec[A] n` matches;
/// `Nat -> Vec[A] n` (Pi) also matches after peeling, but that's an
/// arrow shape we reject during positivity checking anyway, so this
/// simpler check suffices here.
bool _isRecursiveOccurrence(String dataName, Term type) {
  var t = type;
  while (t is TPi) {
    t = t.codomain;
  }
  return t is TData && t.name == dataName;
}

/// Block-aware recursion test: returns the index in [block] whose name
/// matches the head of [type] after peeling Pi binders, or null when
/// the head is not a block member.
///
/// A direct argument at member `l` gets one induction hypothesis at
/// `M_l`; a Pi-typed argument repeats its chain and applies `M_l` at
/// the codomain, mirroring `_synthMethodType`. The member is the
/// codomain head's member, which may be the sibling of the eliminated
/// member.
int? _mutualRecursiveArgMember(List<DataDecl> block, Term type) {
  var t = type;
  while (t is TPi) {
    t = t.codomain;
  }
  if (t is! TData) return null;
  for (var i = 0; i < block.length; i++) {
    if (block[i].name == t.name) return i;
  }
  return null;
}

/// The index of the first block-recursive argument of [ctor], or -1.
int _mutualFirstRecursiveArg(List<DataDecl> block, CtorDecl ctor) {
  for (var j = 0; j < ctor.args.length; j++) {
    if (_mutualRecursiveArgMember(block, ctor.args[j].type) != null) {
      return j;
    }
  }
  return -1;
}

/// Total constructor count across [block] in declaration order.
int _mutualCtorCount(List<DataDecl> block) {
  var count = 0;
  for (final d in block) {
    count += d.ctors.length;
  }
  return count;
}

/// The saturated spine length of a block recursor. Shared-telescope
/// blocks keep `[params, motives, indices, methods, scrutinee]`; per-member
/// blocks use `[motives, methods, eliminated params, eliminated indices,
/// scrutinee]`.
int _mutualRecursorArity(List<DataDecl> block, int memberIndex) {
  if (_hasSharedMutualParams(block)) {
    return block.first.params.length +
        block.length +
        block[memberIndex].indices.length +
        _mutualCtorCount(block) +
        1;
  }
  final eliminated = block[memberIndex];
  return block.length +
      _mutualCtorCount(block) +
      eliminated.params.length +
      eliminated.indices.length +
      1;
}

/// The peeled base data type of a recursive argument, or null.
TData? _mutualBaseType(Term type) {
  var t = type;
  while (t is TPi) {
    t = t.codomain;
  }
  return t is TData ? t : null;
}

/// Evaluate the index arguments of [baseType] under a constructor
/// telescope.
///
/// [params] are the shared parameter values and [priorArgs] the
/// constructor arguments before the recursive position. The raw index
/// terms are elaborated under params ++ prior args, prior args innermost;
/// extending the environment in that order gives TBound(0) the last prior
/// argument.
List<Value> _mutualSubIndices(
  DataDecl baseDecl,
  TData baseType,
  List<Value> params,
  List<Value> priorArgs,
  List<DataDecl>? dataDecls,
  Map<String, TopBindingEntry>? topBindings,
) {
  final indexTerms = baseType.args.skip(baseDecl.params.length).toList();
  return _mutualEvalBaseTerms(
    indexTerms,
    params,
    priorArgs,
    dataDecls,
    topBindings,
  );
}

/// Evaluate base parameter and index terms under the owner's parameter
/// telescope followed by the constructor arguments before the recursive
/// position. The per-member shape uses every entry of the base type; the
/// shared shape calls [_mutualSubIndices] with only its index suffix.
List<Value> _mutualEvalBaseTerms(
  Iterable<Term> terms,
  List<Value> params,
  List<Value> priorArgs,
  List<DataDecl>? dataDecls,
  Map<String, TopBindingEntry>? topBindings,
) {
  if (terms.isEmpty) return const <Value>[];
  Env env = ENil.withRegistries(
    dataDecls: dataDecls ?? const <DataDecl>[],
    topBindings: topBindings ?? const <String, TopBindingEntry>{},
  );
  for (final value in params) {
    env = env.extend(value);
  }
  for (final value in priorArgs) {
    env = env.extend(value);
  }
  return [for (final term in terms) eval(term, env)];
}

/// Block member names in declaration order.
List<String> _mutualMemberNames(List<DataDecl> block) => <String>[
  for (final d in block) d.name,
];

/// Every constructor name across [block] in declaration order.
List<String> _mutualBranches(List<DataDecl> block) => <String>[
  for (final d in block)
    for (final c in d.ctors) c.name,
];

/// Validate that a [TMutualRec]'s `branches` field is exactly the
/// block's constructor list in declaration order.
///
/// The term carries the branch list denormalized. The evaluator and the
/// inferencer resolve the block from `members` and index the methods by
/// constructor position, so a wrong list would evaluate and type with a
/// silent mismatch that only equality, hashing, and the export/checker
/// would see. This check closes that gap: a mismatch is a kernel
/// invariant violation, reported the same way as a missing member.
///
/// [context] names the caller (`eval` or `infer`).
void _checkMutualRecBranches(
  String context,
  List<String> members,
  String member,
  List<String> branches,
  List<DataDecl> block,
) {
  final expected = _mutualBranches(block);
  var matches = branches.length == expected.length;
  if (matches) {
    for (var i = 0; i < branches.length; i++) {
      if (branches[i] != expected[i]) {
        matches = false;
        break;
      }
    }
  }
  if (!matches) {
    throw StateError(
      '$context reached TMutualRec(${members.join(", ")}, $member) with '
      'branches [${branches.join(", ")}], but the block constructors are '
      '[${expected.join(", ")}]. Kernel invariant violation: branches '
      'must list every constructor of every member in block order.',
    );
  }
}

/// True iff [dataDecl] is a record: single constructor, non-recursive,
/// no indices.
bool _isRecordData(DataDecl dataDecl) =>
    dataDecl.ctors.length == 1 && dataDecl.indices.isEmpty;

/// Look up a [DataDecl] by [name] in [dataDecls].
DataDecl? _lookupData(String name, List<DataDecl>? dataDecls) {
  if (dataDecls == null) return null;
  for (final d in dataDecls) {
    if (d.name == name) return d;
  }
  return null;
}

/// Look up the constructor [name] in [dataDecl].
CtorDecl? _lookupCtor(DataDecl dataDecl, String name) {
  for (final c in dataDecl.ctors) {
    if (c.name == name) return c;
  }
  return null;
}

/// Adds delayed proof arguments to [collected], starting at [index].
///
/// A data parameter stays strict. A constructor argument is delayed when its
/// telescope type is `Prop`- or `SProp`-sorted under the preceding actual
/// arguments, which is the same classification the conversion mask uses.
/// Returns the index of the first argument that must be evaluated, or
/// [args.length] when every remaining argument is delayed.
int _delayProofArguments(
  Env env,
  DataDecl? data,
  CtorDecl? ctor,
  List<Term> args,
  List<Value> collected,
  int index,
  Map<String, TopBindingEntry>? topBindings,
) {
  if (data == null || ctor == null) return index;
  final paramCount = data.params.length;
  var i = index;
  while (i < args.length) {
    if (i < paramCount) break;
    if (_constrArgProofSorted(env, data, ctor, i, collected) != true) break;
    final term = args[i];
    collected.add(VLazy(() => _evalDelayed(term, env, topBindings)));
    i++;
  }
  return i;
}

/// Whether constructor argument [index] is proof-sorted under [values].
///
/// [values] are the actual parameter and constructor argument values before
/// [index]. The declared type's head decides the sort without evaluating its
/// arguments when it can, matching the value classifier: a data type uses its
/// declared sort, and a Pi uses its codomain's sort. Other heads are
/// evaluated in the telescope environment. Returns null when the index is
/// outside the telescope or the type cannot be classified, so the caller
/// keeps strict evaluation.
bool? _constrArgProofSorted(
  Env env,
  DataDecl data,
  CtorDecl ctor,
  int index,
  List<Value> values,
) {
  if (values.length != index) return null;
  final Term type;
  if (index < data.params.length) {
    type = data.params[index].type;
  } else {
    final argIndex = index - data.params.length;
    if (argIndex >= ctor.args.length) return null;
    type = ctor.args[argIndex].type;
  }
  final syntactic = _termProofSorted(type, env.dataDecls);
  if (syntactic != null) return syntactic;
  Env telescope = ENil.withRegistries(
    dataDecls: env.dataDecls,
    topBindings: env.topBindings,
  );
  for (final value in values) {
    telescope = telescope.extend(value);
  }
  try {
    final typeValue = eval(type, telescope);
    return _isPropSorted(typeValue, env.dataDecls) ||
        _isSPropSorted(typeValue, env.dataDecls);
  } on StateError {
    return null;
  }
}

/// The proof-sortedness of [term] when its head determines it.
///
/// Mirrors the value classifier's delegation. A Pi's sort is its codomain's
/// sort, and a data type's sort is the declaration's. `Prop` itself is not a
/// proof type: a value whose type is `Prop` is a proposition. `SProp` is
/// proof-irrelevant as a type. Returns null when the head needs evaluation.
bool? _termProofSorted(Term term, List<DataDecl> dataDecls) {
  switch (term) {
    case TProp():
      return false;
    case TSProp():
      return true;
    case TType():
      return false;
    case TData(:final name):
      return _dataSortProofSorted(name, dataDecls);
    case TQuot(:final sort):
      return sort is TProp || sort is TSProp;
    case TPi(:final codomain):
      // The value classifier delegates a Pi to the term classifiers, which
      // walk the codomain and accept only a data type there. A literal
      // `Prop` or `SProp` codomain is declined, so mirror that.
      var t = codomain;
      while (true) {
        switch (t) {
          case TPi(:final codomain):
            t = codomain;
            continue;
          case TData(:final name):
            return _dataSortProofSorted(name, dataDecls);
          default:
            return false;
        }
      }
    default:
      return null;
  }
}

/// Whether data type [name] is declared `Prop`- or `SProp`-sorted.
bool _dataSortProofSorted(String name, List<DataDecl> dataDecls) {
  for (final d in dataDecls) {
    if (d.name == name) return d.sort is TProp || d.sort is TSProp;
  }
  return false;
}

/// The proof-irrelevance mask for the argument list of a constructor
/// application.
///
/// A `VConstr`'s [args] are `[params..., ctor args...]`. Position `i` is
/// proof-irrelevant when its declared telescope type is `Prop`- or
/// `SProp`-sorted. The telescope is closed under the preceding entries,
/// so the environment is built from the first application's actual
/// arguments in order: the parameters, then the preceding constructor
/// arguments. This is the same environment shape the projection path
/// uses for dependent field types.
///
/// Returns `null` when the argument count does not match the telescope,
/// so the caller can fall back to strict comparison.
List<bool>? _constrArgIrrelevance(
  DataDecl dataDecl,
  CtorDecl ctorDecl,
  List<Value> args,
  List<DataDecl> dataDecls,
  Map<String, TopBindingEntry>? topBindings,
) {
  final paramCount = dataDecl.params.length;
  if (args.length != paramCount + ctorDecl.args.length) return null;
  final mask = List<bool>.filled(args.length, false);
  Env env = ENil.withRegistries(
    dataDecls: dataDecls,
    topBindings: topBindings ?? const <String, TopBindingEntry>{},
  );
  for (var i = 0; i < args.length; i++) {
    final type =
        i < paramCount
            ? dataDecl.params[i].type
            : ctorDecl.args[i - paramCount].type;
    final Value typeValue;
    try {
      typeValue = eval(type, env);
    } on StateError {
      // Direct `conv` callers may omit the top-binding registry. A
      // telescope type that mentions a top-level name then cannot be
      // evaluated. Treat the whole telescope as unclassifiable and fall
      // back to strict comparison; a populated registry with a missing
      // name is a kernel invariant violation and is rethrown.
      if (topBindings == null) return null;
      rethrow;
    }
    mask[i] =
        _isPropSorted(typeValue, dataDecls) ||
        _isSPropSorted(typeValue, dataDecls);
    env = env.extend(args[i]);
  }
  return mask;
}

/// Extract field [fieldName] from a [VConstr] by looking up the field
/// index in the constructor's args.
Value _projectField(VConstr v, String fieldName, List<DataDecl>? dataDecls) {
  final dDecl = _lookupData(v.dataName, dataDecls);
  if (dDecl == null || dDecl.ctors.isEmpty) {
    throw StateError(
      'projectField: VConstr(${v.dataName}) has no matching DataDecl.',
    );
  }
  final ctor = dDecl.ctors.first;
  final paramCount = dDecl.params.length;
  for (var i = 0; i < ctor.args.length; i++) {
    if (ctor.args[i].name == fieldName) {
      final field = v.args[paramCount + i];
      return field is VLazy ? field.force() : field;
    }
  }
  throw StateError(
    'projectField: VConstr(${v.dataName}.${v.ctorName}) '
    'has no field named $fieldName.',
  );
}

/// Synthesize the kernel [Term] representing the recursor's type for
/// inductive [d].
///
/// The formula (dependent eliminator, CIC standard):
///
/// ```
/// T.rec : forall (params...) ,
///         forall (P : (indices...) -> T[params] indices... -> Sort) ,
///         (for each ctor C with args (a1: A1, ..., ak: Ak) producing
///          T[params] resultIndices...:
///           (a1: A1) -> ... -> (ak: Ak) ->
///             (for each recursive arg ai: P (sub-indices) ai ->) ...
///             P resultIndices (C params args))
///         -> forall (indices...) , forall (t: T[params] indices...) ,
///         P indices t
/// ```
///
/// For non-indexed inductives (List, Nat), the indices block is empty.
/// For Vec, there is one index `n: Nat`, and the motive takes both
/// the index and the scrutinee.
///
/// The synthesized Term is closed (no TFree) and uses TBound to
/// reference params, methods, indices, and scrutinee positionally.
/// This matches the existing telescope-building conventions in
/// elab.dart (`_buildFunType`).
///
/// Non-indexed cases are fully correct. Indexed cases
/// (Vec and friends) are correct for the simple uniform pattern where
/// every ctor's `resultIndices` contains only TBound references to
/// ctor args. The general case (arbitrary index expressions) is
/// deferred, positivity already ensures nothing pathological, but
/// fully-general motive-building remains an extension.
/// Synthesize the recursor's type as a closed kernel term.
///
/// When [motiveSort] is provided, it overrides the motive's target
/// sort. Default is `d.sort` (the data's declared sort, giving the
/// standard recursor). Supplying `TType(n)` produces a *large-
/// elimination* variant, valid only when [d] admits SPEC §8.2
/// singleton elimination, the elab site auto-emits these as
/// `T.rect` bindings alongside the default `T.rec`.
///
/// v2's multi-recursor approach (Coq-historical `eq_ind`/`eq_rect`
/// pattern): without universe polymorphism (v3), a sort-polymorphic
/// recursor can't be expressed as a single typed term, so we emit
/// one per motive sort we need. v3's universe poly collapses the
/// pair into a single sort-polymorphic recursor.
Term synthRecursorType(DataDecl d, {Term? motiveSort}) {
  // Quick escape for the simplest case (Nat-like: no params, no indices).
  // We build the full formula bottom-up. The algorithm:
  //
  // 1. Start with the motive-application `P indices... t` as the result
  //    type. Since we're at the innermost point, indices are TBound
  //    pointing at the index binders, and `t` is the scrutinee.
  // 2. Wrap with Pi for the scrutinee: `(t: T[params] indices...) -> ...`.
  // 3. Wrap with Pi for each index (outermost-first... no, innermost-
  //    first when unwinding): actually iterate innermost to outermost.
  // 4. Wrap with Pi for each method, in reverse order.
  // 5. Wrap with Pi for the motive.
  // 6. Wrap with Pi for each param in reverse.
  //
  // At each wrap, de Bruijn indices on the inner term are already
  // correct because we built inside-out.

  // The inner-most reference shapes:
  //   At the innermost position, the bound variables (innermost-first) are:
  //     scrutinee @ depth 0
  //     method_{last} @ depth 1
  //     ...
  //     method_0 @ depth ctors.length
  //     index_{last} @ depth ctors.length + 1
  //     ...
  //     index_0 @ depth ctors.length + indices.length
  //     motive @ depth ctors.length + indices.length + 1 (= depth of motive)
  //     param_{last} @ depth ctors.length + indices.length + 2
  //     ...
  //     param_0 @ depth ctors.length + indices.length + 1 + params.length
  //
  // Building the innermost result: P applied to indices (TBound 1..indices.length)
  // applied to scrutinee (TBound 0).

  final paramCount = d.params.length;
  final indexCount = d.indices.length;
  final ctorCount = d.ctors.length;
  final dataLevels = <Level>[
    for (var i = 0; i < d.levelParams.length; i++) LVar(i),
  ];

  // Step 1: motive-applied-to-all-indices-and-scrutinee at the inner-
  // most point.
  // motive depth from innermost = ctors.length + indices.length + 1
  final motiveDepthInner = ctorCount + indexCount + 1;
  Term result = TBound(motiveDepthInner);
  // Apply to each index (outermost-first-in-result).
  // At the innermost point, index_0 is at depth ctorCount + indices.length
  // (furthest), index_{last} is at depth ctorCount + 1.
  for (var k = 0; k < indexCount; k++) {
    // index_k is at depth ctorCount + (indices.length - k) from the
    // innermost binder (the scrutinee at depth 0).
    result = TApp(result, TBound(ctorCount + indexCount - k));
  }
  // Apply to scrutinee.
  result = TApp(result, const TBound(0));

  // Step 2: Pi-wrap for the scrutinee. Its type is T[params] indices...
  // At the point where we wrap this Pi, we're one level outer than
  // the current `result`, so all TBound references in the scrutinee's
  // type must be shifted by "the number of binders between us and
  // them." Specifically: the scrutinee's type is built at a point
  // where the `result` has not yet been wrapped, so references from
  // the scrutinee type downward see the same outer binders but not
  // the scrutinee itself.
  //
  // Scrutinee type: TData(d.name, [param_0, ..., param_{pc-1},
  //                                index_0, ..., index_{ic-1}])
  // At the pre-scrutinee-wrap depth:
  //   methods (ctorCount) are between scrutinee and indices
  //   index_{last} @ ctorCount (innermost index, just outside methods)
  //   index_0 @ ctorCount + ic - 1 (outermost index)
  //   motive @ ctorCount + ic
  //   param_{last} @ ctorCount + ic + 1
  //   param_0 @ ctorCount + ic + paramCount
  final scrutTypeDataArgs = <Term>[];
  // Params:
  for (var i = 0; i < paramCount; i++) {
    scrutTypeDataArgs.add(
      TBound(ctorCount + indexCount + 1 + paramCount - 1 - i),
    );
  }
  // Indices:
  for (var j = 0; j < indexCount; j++) {
    scrutTypeDataArgs.add(TBound(ctorCount + indexCount - 1 - j));
  }
  final scrutType = TData(d.name, scrutTypeDataArgs, levels: dataLevels);
  result = TPi(scrutType, result, name: null);

  // Step 3: Wrap with Pi for each method, in reverse ctor order.
  // Methods now sit INSIDE indices (indices wrap outside methods).
  // Each method's type is computed from the ctor's telescope (after
  // params) plus a final motive-application for the resulting ctor
  // instance.
  //
  // The method for ctor C_i has type:
  //   (a_1 : A_1) -> ... -> (a_k : A_k) ->
  //     (for each recursive a_j: P resultIndices-of-subarg a_j ->) ...
  //     P resultIndices (C_i params args)
  //
  // For non-indexed / simple-indexed families, the recursive-
  // arg wrapping inside each method works out of the simple formula
  // above because resultIndices only reference the scrutinee's own
  // args.
  //
  // Building each method: inside-out again, from the final motive-app
  // back out through each ctor arg, wrapping recursive-arg IH
  // hypotheses as we go.
  //
  // To avoid drowning here, we support a simplified form: we
  // include each method as "it takes the ctor's non-param args, and
  // for each recursive arg adds one IH arg, then returns P applied
  // to the scrutinee." This is the standard dependent eliminator
  // for strictly-positive inductives.
  for (var i = ctorCount - 1; i >= 0; i--) {
    final methodType = _synthMethodType(d, i, levels: dataLevels);
    result = TPi(methodType, result, name: null);
  }

  // Step 4: Wrap with Pi for each index, innermost-first (so the
  // outermost wrap lands on index_0). Indices wrap OUTSIDE methods.
  // Each index's type was elaborated under the data's telescope
  // [params ++ prior-indices], ordered innermost-first. In that scope,
  // `TBound(j)` for
  //   * j < k: refers to prior index `index_{k-1-j}`.
  //   * j >= k: refers to param `param_{paramCount - 1 - (j - k)}`.
  //
  // In the recursor's scope, at the point of wrapping index_k's Pi:
  //   * prior indices (index_0..index_{k-1}) stay at their original
  //     depths (0 .. k-1 from this wrap point, innermost-first)
  //     no shift.
  //   * params are further out: remaining indices (k more wraps), then
  //     motive (1). So the param at original depth k lands at recursor
  //     depth k + 1, i.e. shifted by 1 (the motive).
  //
  // This shift is load-bearing whenever an index type is itself a
  // TBound referring to a param (e.g. the prelude's Eq, whose index
  // type `A` refers to param A): without it the index's TBound points
  // at whatever binder sits at the pre-shift depth, so Eq.rec's
  // synthesized type is ill-formed and the derived library (sym,
  // trans, cong, subst) cannot be checked.
  for (var k = indexCount - 1; k >= 0; k--) {
    final shifted = _shiftTBoundPastThreshold(
      d.indices[k].type,
      threshold: k,
      shiftBy: 1,
    );
    result = TPi(shifted, result, name: d.indices[k].name);
  }

  // Step 5: Wrap with Pi for the motive.
  // Motive type: (indices...) -> T[params] indices... -> Sort
  // Built in its own context where params are in scope but
  // methods/indices/scrutinee are not.
  //
  // [motiveSort] overrides the default `d.sort`; when non-null the
  // caller is building a large-elimination variant (see
  // `synthRecursorType`'s doc, only valid for singleton-elim-
  // admitting Prop inductives).
  final motiveType = _synthMotiveType(
    d,
    motiveSort: motiveSort,
    levels: dataLevels,
  );
  result = TPi(motiveType, result, name: 'P');

  // Step 6: Wrap with Pi for each param, in reverse order.
  for (var i = paramCount - 1; i >= 0; i--) {
    result = TPi(d.params[i].type, result, name: d.params[i].name);
  }

  return result;
}

/// True when [a] and [b] have the same parameter telescope.
///
/// A combined block's members share one parameter telescope; only binder
/// names may differ. The elaborated types are de Bruijn terms, so structural
/// equality of the entries' types is alpha-equivalence.
bool _sameMutualParams(DataDecl a, DataDecl b) {
  if (a.params.length != b.params.length) return false;
  for (var i = 0; i < a.params.length; i++) {
    if (a.params[i].type != b.params[i].type) return false;
  }
  return true;
}

/// One block-wide shape predicate. Binder names and spans do not
/// participate; a differing telescope anywhere selects per-member form for
/// every head of the block.
bool _hasSharedMutualParams(List<DataDecl> block) {
  final shared = block.first;
  for (final d in block.skip(1)) {
    if (!_sameMutualParams(shared, d)) return false;
  }
  return true;
}

String _mutualMotiveName(int i) =>
    i < 26 ? String.fromCharCode('P'.codeUnitAt(0) + i) : 'M$i';

/// Synthesize a mutual-block recursor's type as a closed kernel term.
///
/// Mirrors [synthRecursorType] for a block with two or more members, one
/// shared parameter telescope, and a per-member index telescope. The binder
/// order is
///
/// ```text
/// (params) ->
/// (M_0: (indices_0) -> T_0 params indices_0 -> s_0) -> ...
/// (M_{n-1}: (indices_{n-1}) -> T_{n-1} params indices_{n-1} -> s_{n-1}) ->
/// (indices_member) ->
/// method for every constructor of every member in block order ->
/// (x: T_member params indices_member) -> M_member indices_member x
/// ```
///
/// A method for a constructor of member `i` takes the constructor's
/// arguments and then one induction hypothesis per recursive argument; the
/// hypothesis is at the argument's own member `l`, not at `i`, so a method
/// of `Even` can consume a `Q` hypothesis for an `Odd` argument. The base
/// `T_l params subIndices` of a recursive argument supplies the hypothesis'
/// index arguments. A Pi-typed argument repeats its chain and applies `M_l`
/// at the codomain's indices and at the argument applied to the chain
/// binders, the same rule [_synthMethodType] uses.
///
/// [motiveSorts] is parallel to [block]; a null entry uses that member's
/// declared sort (the `.ind`/`.rect` override mechanism). Differing
/// parameter telescopes use the per-member form below. The elaborator still
/// emits no combined heads for that form in this increment.
Term synthMutualRecursorType(
  List<DataDecl> block,
  String member,
  List<Term?> motiveSorts,
) {
  if (block.length < 2) {
    throw ArgumentError.value(
      block,
      'block',
      'a mutual block has at least two members',
    );
  }
  if (motiveSorts.length != block.length) {
    throw ArgumentError.value(
      motiveSorts,
      'motiveSorts',
      'must have one entry per block member (${block.length})',
    );
  }
  final memberIndex = block.indexWhere((d) => d.name == member);
  if (memberIndex < 0) {
    throw ArgumentError.value(
      member,
      'member',
      'must be one of ${block.map((d) => d.name).join(", ")}',
    );
  }
  final sharedParams = block.first;
  final memberCount = block.length;
  final paramCount = sharedParams.params.length;
  final eliminated = block[memberIndex];
  final levelSlices = <List<Level>>[];
  var levelCursor = 0;
  for (final d in block) {
    levelSlices.add([
      for (var i = 0; i < d.levelParams.length; i++) LVar(levelCursor + i),
    ]);
    levelCursor += d.levelParams.length;
  }
  if (!_hasSharedMutualParams(block)) {
    return _synthMutualRecursorTypePerMember(
      block,
      memberIndex,
      motiveSorts,
      levelSlices,
    );
  }
  final indexCount = eliminated.indices.length;
  final branchCount = _mutualCtorCount(block);

  // Innermost: M_member applied to the eliminated member's indices and the
  // scrutinee. The binders outside, from inside out, are the scrutinee, the
  // methods, the eliminated indices, the motives, and the shared params.
  final motiveDepthInner =
      branchCount + indexCount + 1 + (memberCount - 1 - memberIndex);
  Term result = TBound(motiveDepthInner);
  for (var k = 0; k < indexCount; k++) {
    result = TApp(result, TBound(branchCount + indexCount - k));
  }
  result = TApp(result, const TBound(0));

  // Wrap the scrutinee: T_member params indices_member.
  final scrutineeArgs = <Term>[
    for (var i = 0; i < paramCount; i++)
      TBound(branchCount + indexCount + memberCount + (paramCount - 1 - i)),
    for (var j = 0; j < indexCount; j++)
      TBound(branchCount + (indexCount - 1 - j)),
  ];
  result = TPi(
    TData(eliminated.name, scrutineeArgs, levels: levelSlices[memberIndex]),
    result,
    name: null,
  );

  // Wrap methods in reverse global order so method_0 is outermost.
  var globalIndex = branchCount - 1;
  for (var i = memberCount - 1; i >= 0; i--) {
    final owner = block[i];
    for (var c = owner.ctors.length - 1; c >= 0; c--) {
      final methodType = _synthMutualMethodType(
        block,
        i,
        c,
        globalIndex,
        memberIndex,
        levelSlices,
      );
      result = TPi(methodType, result, name: null);
      globalIndex--;
    }
  }

  // Wrap the eliminated member's indices, innermost-first. The raw index
  // types live under params and prior indices; the motives sit between the
  // indices and the params, so a free reference shifts past all motives.
  for (var k = indexCount - 1; k >= 0; k--) {
    final shifted = _shiftTBoundPastThreshold(
      eliminated.indices[k].type,
      threshold: k,
      shiftBy: memberCount,
    );
    result = TPi(shifted, result, name: eliminated.indices[k].name);
  }

  // Wrap one motive per member in reverse so M_0 is outermost. The prior
  // motives sit between a motive's own indices and the shared params, so a
  // free reference in a later motive shifts past them.
  for (var i = memberCount - 1; i >= 0; i--) {
    var motiveType = _synthMotiveType(
      block[i],
      motiveSort: motiveSorts[i],
      levels: levelSlices[i],
    );
    if (i > 0) {
      motiveType = _shiftTBoundPastThreshold(
        motiveType,
        threshold: 0,
        shiftBy: i,
      );
    }
    result = TPi(motiveType, result, name: _mutualMotiveName(i));
  }

  // Wrap the shared parameter telescope in reverse.
  for (var i = paramCount - 1; i >= 0; i--) {
    result = TPi(
      sharedParams.params[i].type,
      result,
      name: sharedParams.params[i].name,
    );
  }

  return result;
}

/// Synthesize the per-member parameter form. Every motive binds its own
/// member's parameters and indices. Methods bind their owner's parameters
/// inside the common method prefix, followed by the eliminated member's
/// parameters, indices, and scrutinee.
Term _synthMutualRecursorTypePerMember(
  List<DataDecl> block,
  int memberIndex,
  List<Term?> motiveSorts,
  List<List<Level>> levelSlices,
) {
  final memberCount = block.length;
  final branchCount = _mutualCtorCount(block);
  final eliminated = block[memberIndex];
  final paramCount = eliminated.params.length;
  final indexCount = eliminated.indices.length;

  int motiveDepth(int i) =>
      1 + indexCount + paramCount + branchCount + (memberCount - 1 - i);

  // M_m params indices z, at the innermost point.
  Term result = TBound(motiveDepth(memberIndex));
  for (var i = 0; i < paramCount; i++) {
    result = TApp(result, TBound(indexCount + paramCount - i));
  }
  for (var j = 0; j < indexCount; j++) {
    result = TApp(result, TBound(indexCount - j));
  }
  result = TApp(result, const TBound(0));

  // The scrutinee's type is outside z but inside the eliminated indices and
  // parameters. Those binders are outside methods and motives in this shape,
  // so their raw telescope terms keep their de Bruijn indices.
  final scrutineeArgs = <Term>[
    for (var i = 0; i < paramCount; i++)
      TBound(indexCount + paramCount - 1 - i),
    for (var j = 0; j < indexCount; j++) TBound(indexCount - 1 - j),
  ];
  result = TPi(
    TData(eliminated.name, scrutineeArgs, levels: levelSlices[memberIndex]),
    result,
  );
  for (var k = indexCount - 1; k >= 0; k--) {
    result = TPi(
      eliminated.indices[k].type,
      result,
      name: eliminated.indices[k].name,
    );
  }
  for (var i = paramCount - 1; i >= 0; i--) {
    result = TPi(
      eliminated.params[i].type,
      result,
      name: eliminated.params[i].name,
    );
  }

  // Methods are inside the motives and outside the eliminated suffix.
  var globalIndex = branchCount - 1;
  for (var i = memberCount - 1; i >= 0; i--) {
    final owner = block[i];
    for (var c = owner.ctors.length - 1; c >= 0; c--) {
      result = TPi(
        _synthMutualMethodTypePerMember(block, i, c, globalIndex, levelSlices),
        result,
      );
      globalIndex--;
    }
  }

  // [_synthMotiveType] leaves params in the outer scope. Bind each member's
  // own telescope inside its motive; sibling motives then need no shift.
  for (var i = memberCount - 1; i >= 0; i--) {
    final owner = block[i];
    var motiveType = _synthMotiveType(
      owner,
      motiveSort: motiveSorts[i],
      levels: levelSlices[i],
    );
    for (var p = owner.params.length - 1; p >= 0; p--) {
      motiveType = TPi(
        owner.params[p].type,
        motiveType,
        name: owner.params[p].name,
      );
    }
    result = TPi(motiveType, result, name: _mutualMotiveName(i));
  }
  return result;
}

/// Build one method type in the per-member parameter form. The owner's
/// parameters are leading binders of the method. Constructor argument and
/// result-index terms therefore need only the IH and later-argument shifts;
/// parameters and motives remain outside those raw telescope terms.
Term _synthMutualMethodTypePerMember(
  List<DataDecl> block,
  int ownerIndex,
  int ctorIndex,
  int globalMethodIndex,
  List<List<Level>> levelSlices,
) {
  final owner = block[ownerIndex];
  final ctor = owner.ctors[ctorIndex];
  final memberCount = block.length;
  final paramCount = owner.params.length;
  final argCount = ctor.args.length;

  final recursivePositions = <int>[];
  final argMembers = <int?>[];
  for (var j = 0; j < argCount; j++) {
    final m = _mutualRecursiveArgMember(block, ctor.args[j].type);
    argMembers.add(m);
    if (m != null) recursivePositions.add(j);
  }
  final ihCount = recursivePositions.length;

  int argDepthAtInner(int j) => ihCount + (argCount - 1 - j);
  int paramDepthAtInner(int p) => ihCount + argCount + (paramCount - 1 - p);
  int motiveDepthAtInner(int memberIdx) =>
      ihCount +
      argCount +
      paramCount +
      globalMethodIndex +
      (memberCount - 1 - memberIdx);

  // Apply the owner motive to its bound params, result indices, and ctor.
  // Result indices are elaborated under all constructor args and params.
  // At the innermost method point, the IHs sit before those args.
  Term inner = TBound(motiveDepthAtInner(ownerIndex));
  for (var p = 0; p < paramCount; p++) {
    inner = TApp(inner, TBound(paramDepthAtInner(p)));
  }
  for (final index in ctor.resultIndices) {
    inner = TApp(
      inner,
      _shiftTBoundPastThreshold(index, threshold: 0, shiftBy: ihCount),
    );
  }
  final ctorInstance = TConstr(owner.name, ctor.name, <Term>[
    for (var p = 0; p < paramCount; p++) TBound(paramDepthAtInner(p)),
    for (var j = 0; j < argCount; j++) TBound(argDepthAtInner(j)),
  ], levels: levelSlices[ownerIndex]);
  inner = TApp(inner, ctorInstance);

  Term buildIHDomain(int mOutward) {
    final posIdx = recursivePositions[ihCount - 1 - mOutward];
    final ihMember = argMembers[posIdx]!;
    final argType = ctor.args[posIdx].type;
    final outerCount = ihCount - 1 - mOutward;
    int argDepth(int j) => outerCount + (argCount - 1 - j);
    int motiveDepth(int memberIdx) =>
        outerCount +
        argCount +
        paramCount +
        globalMethodIndex +
        (memberCount - 1 - memberIdx);

    // At this IH domain, earlier IHs and all constructor args sit before the
    // owner's params. Raw terms at posIdx see only prior args and params, so
    // later args and earlier IHs shift every free source reference by this
    // amount. Pi-chain binders below [depth] stay fixed.
    final shift = outerCount + argCount - posIdx;
    Term rebase(Term t, int depth) =>
        _shiftTBoundPastThreshold(t, threshold: depth, shiftBy: shift);

    if (argType is TPi) {
      final piChain = <(String?, Term, Icit)>[];
      Term baseType = argType;
      while (baseType is TPi) {
        piChain.add((baseType.name, baseType.domain, baseType.icit));
        baseType = baseType.codomain;
      }
      if (baseType is TData) {
        final nPis = piChain.length;
        Term body = TBound(motiveDepth(ihMember) + nPis);
        for (final arg in baseType.args) {
          body = TApp(body, rebase(arg, nPis));
        }
        Term appliedF = TBound(argDepth(posIdx) + nPis);
        for (var i = 0; i < nPis; i++) {
          appliedF = TApp(appliedF, TBound(nPis - 1 - i));
        }
        body = TApp(body, appliedF);
        Term ih = body;
        for (var i = nPis - 1; i >= 0; i--) {
          final (name, domain, icit) = piChain[i];
          ih = TPi(rebase(domain, i), ih, name: name, icit: icit);
        }
        return ih;
      }
    }

    Term ihType = TBound(motiveDepth(ihMember));
    final baseType = _mutualBaseType(argType);
    if (baseType != null) {
      for (final arg in baseType.args) {
        ihType = TApp(ihType, rebase(arg, 0));
      }
    }
    return TApp(ihType, TBound(argDepth(posIdx)));
  }

  Term result = inner;
  for (var mOutward = 0; mOutward < ihCount; mOutward++) {
    result = TPi(buildIHDomain(mOutward), result);
  }

  // Methods and motives are outside the owner's params, so raw ctor arg and
  // param telescope types already have the required binder order.
  for (var j = argCount - 1; j >= 0; j--) {
    result = TPi(ctor.args[j].type, result, name: ctor.args[j].name);
  }
  for (var i = paramCount - 1; i >= 0; i--) {
    result = TPi(owner.params[i].type, result, name: owner.params[i].name);
  }
  return result;
}

/// Build the method type for constructor [ctorIndex] of member
/// [ownerIndex] in a mutual [block].
///
/// [globalMethodIndex] is the constructor's position in block order.
/// [eliminatedIndex] is the eliminated member's index in [block]; its index
/// telescope is in scope for every method. The method type is
///
/// ```text
/// (a_1: A_1) -> ... -> (a_k: A_k) ->
///   (for each recursive a_j: M_l subIndices a_j ->) ...
///   M_owner resultIndices (C params a_1 ... a_k)
/// ```
///
/// where `l` is the member named by the recursive argument's peeled
/// codomain head. IHs follow all constructor arguments, first recursive
/// argument outermost.
Term _synthMutualMethodType(
  List<DataDecl> block,
  int ownerIndex,
  int ctorIndex,
  int globalMethodIndex,
  int eliminatedIndex,
  List<List<Level>> levelSlices,
) {
  final owner = block[ownerIndex];
  final ctor = owner.ctors[ctorIndex];
  final memberCount = block.length;
  final paramCount = owner.params.length;
  final indexCount = block[eliminatedIndex].indices.length;
  final argCount = ctor.args.length;

  final recursivePositions = <int>[];
  final argMembers = <int?>[];
  for (var j = 0; j < argCount; j++) {
    final m = _mutualRecursiveArgMember(block, ctor.args[j].type);
    argMembers.add(m);
    if (m != null) recursivePositions.add(j);
  }
  final ihCount = recursivePositions.length;

  int argDepthAtInner(int j) => ihCount + (argCount - 1 - j);
  int paramDepthAtInner(int p) =>
      ihCount +
      argCount +
      globalMethodIndex +
      indexCount +
      memberCount +
      (paramCount - 1 - p);
  int motiveDepthAtInner(int memberIdx) =>
      ihCount +
      argCount +
      globalMethodIndex +
      indexCount +
      (memberCount - 1 - memberIdx);

  // Remap a constructor-scope term to the innermost method point. The scope
  // is the shared params followed by the constructor's prior arguments,
  // with the arguments innermost.
  Term remapAtInner(Term t) => switch (t) {
    TBound(:final index) when index < argCount => TBound(
      argDepthAtInner(argCount - 1 - index),
    ),
    TBound(:final index) when index < argCount + paramCount => TBound(
      paramDepthAtInner(paramCount - 1 - (index - argCount)),
    ),
    TBound() =>
      throw StateError(
        'synthMutualRecursorType: result index of '
        '${owner.name}.${ctor.name} references a member index; the shared '
        'parameter slice binds only constructor arguments and parameters in '
        'a method result.',
      ),
    TType() ||
    TUnknown() ||
    TSProp() ||
    TProp() ||
    TFree() ||
    TTop() ||
    TMutualRec() ||
    TMeta() => t,
    TApp(:final fn, :final arg) => TApp(remapAtInner(fn), remapAtInner(arg)),
    TLam() || TPi() || TLet() => t,
    TData(:final name, :final args, :final levels) => TData(name, [
      for (final a in args) remapAtInner(a),
    ], levels: levels),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [
        for (final a in args) remapAtInner(a),
      ], levels: levels),
    TRec() => t,
    TQuot() => t,
    TQuotMk() => t,
    TQuotLift() => t,
    TQuotSound() => t,
    TQuotInd() => t,
    TMatch() => t,
    TProj() => t,
  };

  // Innermost: M_owner resultIndices (C params args).
  Term inner = TBound(motiveDepthAtInner(ownerIndex));
  for (final index in ctor.resultIndices) {
    inner = TApp(inner, remapAtInner(index));
  }
  final ctorInstance = TConstr(owner.name, ctor.name, <Term>[
    for (var p = 0; p < paramCount; p++) TBound(paramDepthAtInner(p)),
    for (var j = 0; j < argCount; j++) TBound(argDepthAtInner(j)),
  ], levels: levelSlices[ownerIndex]);
  inner = TApp(inner, ctorInstance);

  Term buildIHDomain(int mOutward) {
    // The innermost-wrapped IH corresponds to the last recursive position;
    // IHs are applied first-recursive-argument-first after the arguments.
    final posIdx = recursivePositions[ihCount - 1 - mOutward];
    final ihMember = argMembers[posIdx]!;
    final argType = ctor.args[posIdx].type;
    final outerCount = ihCount - 1 - mOutward;
    int argDepth(int j) => outerCount + (argCount - 1 - j);
    int paramDepth(int p) =>
        outerCount +
        argCount +
        globalMethodIndex +
        indexCount +
        memberCount +
        (paramCount - 1 - p);
    int motiveDepth(int memberIdx) =>
        outerCount +
        argCount +
        globalMethodIndex +
        indexCount +
        (memberCount - 1 - memberIdx);

    // A constructor-scope reference: prior args innermost, then params.
    int ctorScopeDepth(int index) {
      if (index < posIdx) return argDepth(posIdx - 1 - index);
      final p = index - posIdx;
      if (p < paramCount) return paramDepth(paramCount - 1 - p);
      throw StateError(
        'synthMutualRecursorType: constructor argument $posIdx of '
        '${owner.name}.${ctor.name} references a member index; the shared '
        'parameter slice binds only the constructor telescope and params.',
      );
    }

    // Rebase a term under `depth` Pi-chain binders into the IH context.
    Term rebase(Term t, int depth) => switch (t) {
      TBound(:final index) when index < depth => t,
      TBound(:final index) => TBound(ctorScopeDepth(index - depth) + depth),
      TType() ||
      TUnknown() ||
      TSProp() ||
      TProp() ||
      TFree() ||
      TTop() ||
      TRec() ||
      TMutualRec() ||
      TMeta() => t,
      TApp(:final fn, :final arg) => TApp(
        rebase(fn, depth),
        rebase(arg, depth),
      ),
      TPi(:final domain, :final codomain, :final name, :final icit) => TPi(
        rebase(domain, depth),
        rebase(codomain, depth + 1),
        name: name,
        icit: icit,
      ),
      TLam(:final domain, :final body, :final name, :final icit) => TLam(
        rebase(domain, depth),
        rebase(body, depth + 1),
        name: name,
        icit: icit,
      ),
      TLet(:final domain, :final bound, :final body, :final name) => TLet(
        rebase(domain, depth),
        rebase(bound, depth),
        rebase(body, depth + 1),
        name: name,
      ),
      TData(:final name, :final args, :final levels) => TData(name, [
        for (final a in args) rebase(a, depth),
      ], levels: levels),
      TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
        TConstr(dataName, ctorName, [
          for (final a in args) rebase(a, depth),
        ], levels: levels),
      TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
        rebase(scrutinee, depth),
        motive == null ? null : rebase(motive, depth),
        [
          for (final c in cases)
            TMatchCase(
              c.ctorName,
              c.nBinders,
              rebase(c.body, depth + c.nBinders),
              c.binderNames,
              span: c.span,
            ),
        ],
      ),
      TQuot(:final carrier, :final relation, :final sort) => TQuot(
        rebase(carrier, depth),
        rebase(relation, depth),
        sort,
      ),
      TQuotMk(:final arg, :final sort) => TQuotMk(rebase(arg, depth), sort),
      TQuotLift(:final fn, :final proof) => TQuotLift(
        rebase(fn, depth),
        rebase(proof, depth),
      ),
      TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
        rebase(lhs, depth),
        rebase(rhs, depth),
        rebase(proof, depth),
      ),
      TQuotInd(:final motive, :final proof) => TQuotInd(
        rebase(motive, depth),
        rebase(proof, depth),
      ),
      TProj(:final expr, :final fieldName) => TProj(
        rebase(expr, depth),
        fieldName,
      ),
    };

    if (argType is TPi) {
      final piChain = <(String?, Term)>[];
      Term baseType = argType;
      while (baseType is TPi) {
        piChain.add((baseType.name, baseType.domain));
        baseType = baseType.codomain;
      }
      if (baseType is TData) {
        final nPis = piChain.length;
        Term body = TBound(motiveDepth(ihMember) + nPis);
        for (final index in baseType.args.skip(paramCount)) {
          body = TApp(body, rebase(index, nPis));
        }
        Term appliedF = TBound(argDepth(posIdx) + nPis);
        for (var i = 0; i < nPis; i++) {
          appliedF = TApp(appliedF, TBound(nPis - 1 - i));
        }
        body = TApp(body, appliedF);
        Term ih = body;
        for (var i = nPis - 1; i >= 0; i--) {
          final (name, domain) = piChain[i];
          ih = TPi(rebase(domain, i), ih, name: name);
        }
        return ih;
      }
    }

    Term ihType = TBound(motiveDepth(ihMember));
    for (final index in _mutualBaseIndices(argType, paramCount)) {
      ihType = TApp(ihType, rebase(index, 0));
    }
    return TApp(ihType, TBound(argDepth(posIdx)));
  }

  // Wrap IHs innermost-first.
  Term result = inner;
  for (var mOutward = 0; mOutward < ihCount; mOutward++) {
    result = TPi(buildIHDomain(mOutward), result, name: null);
  }

  // Wrap constructor arguments outermost-first. Prior arguments keep their
  // positions; a parameter reference shifts past the motives, the eliminated
  // indices, and the prior methods.
  final paramShift = memberCount + globalMethodIndex + indexCount;
  Term shiftArgType(Term t, int j, int depth) => switch (t) {
    TBound(:final index) when index < j => t, // prior ctor arg, unchanged
    TBound(:final index) => TBound(index + paramShift),
    TType() ||
    TUnknown() ||
    TSProp() ||
    TProp() ||
    TFree() ||
    TTop() ||
    TMutualRec() ||
    TMeta() => t,
    TApp(:final fn, :final arg) => TApp(
      shiftArgType(fn, j, depth),
      shiftArgType(arg, j, depth + 0),
    ),
    TPi(:final domain, :final codomain, :final name) => TPi(
      shiftArgType(domain, j, depth),
      shiftArgType(codomain, j + 1, depth + 1),
      name: name,
    ),
    TLam(:final domain, :final body, :final name) => TLam(
      shiftArgType(domain, j, depth),
      shiftArgType(body, j + 1, depth + 1),
      name: name,
    ),
    TLet(:final domain, :final bound, :final body, :final name) => TLet(
      shiftArgType(domain, j, depth),
      shiftArgType(bound, j, depth),
      shiftArgType(body, j + 1, depth + 1),
      name: name,
    ),
    TData(:final name, :final args, :final levels) => TData(name, [
      for (final a in args) shiftArgType(a, j, depth),
    ], levels: levels),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [
        for (final a in args) shiftArgType(a, j, depth),
      ], levels: levels),
    TRec() => t,
    TQuot() => t,
    TQuotMk() => t,
    TQuotLift() => t,
    TQuotSound() => t,
    TQuotInd() => t,
    TMatch() => t,
    TProj() => t,
  };

  for (var j = argCount - 1; j >= 0; j--) {
    final shifted = shiftArgType(ctor.args[j].type, j, 0);
    result = TPi(shifted, result, name: ctor.args[j].name);
  }

  return result;
}

/// The index arguments of a recursive argument's peeled base type.
///
/// The base is `TData(member, params ++ indices)`; the shared parameter
/// prefix is dropped. A malformed argument (no base data) yields no indices.
Iterable<Term> _mutualBaseIndices(Term type, int paramCount) {
  var t = type;
  while (t is TPi) {
    t = t.codomain;
  }
  if (t is! TData) return const <Term>[];
  return t.args.skip(paramCount);
}

/// Build the motive's type: `(indices...) -> T[params] indices... -> Sort`.
///
/// Constructed under a scope where only the data's params are bound.
Term _synthMotiveType(DataDecl d, {Term? motiveSort, List<Level>? levels}) {
  final paramCount = d.params.length;
  final indexCount = d.indices.length;

  // Innermost: Sort. Defaults to d.sort; caller supplies an override
  // only for large-elim variants.
  Term result = motiveSort ?? d.sort;

  // Wrap: (t : T[params] indices...) -> Sort.
  // At this point, indices are wrapped (TBound 0..indexCount-1) and
  // params are at depth indexCount+1..indexCount+paramCount.
  final dataArgs = <Term>[];
  for (var i = 0; i < paramCount; i++) {
    dataArgs.add(TBound(indexCount + paramCount - 1 - i));
  }
  for (var j = 0; j < indexCount; j++) {
    dataArgs.add(TBound(indexCount - 1 - j));
  }
  final dataLevels =
      levels ?? <Level>[for (var i = 0; i < d.levelParams.length; i++) LVar(i)];
  result = TPi(TData(d.name, dataArgs, levels: dataLevels), result, name: null);

  // Wrap indices, innermost-first.
  for (var k = indexCount - 1; k >= 0; k--) {
    result = TPi(d.indices[k].type, result, name: d.indices[k].name);
  }

  return result;
}

/// Build the method type for ctor index [ctorIndex] of inductive [d].
///
/// Under a scope where only params and motive are bound (motive
/// innermost), produces:
///
/// ```
/// (a_1 : A_1) -> ... -> (a_k : A_k) ->
///   (IH_i_1 : P sub-indices(a_i_1) a_i_1) ->
///   ...
///   (IH_i_m : P sub-indices(a_i_m) a_i_m) ->
///   P ctor.resultIndices (C params args)
/// ```
///
/// where `i_1..i_m` are the positions of the recursive args. IHs are
/// grouped **after** all ctor args (not interleaved), and each IH is
/// a Pi whose DOMAIN is `P ... a_i`, i.e. the IH is a value of type
/// `P ... a_i`, not a function taking another copy of `a_i`.
///
/// Built inside-out, tracking de Bruijn depth manually at each wrap.
///
/// Correct for all SPEC §8.4 examples (Nat, List, Vec).
/// Assumptions:
///  * Each recursive arg's type is `TData(d.name, paramRefs ++ indexRefs)`
///    directly (no arrow wrapping). Positivity guarantees this.
///  * `ctor.resultIndices` reference only ctor-arg de Bruijn indices
///    (0..argCount-1), not params. Holds for all current examples.
Term _synthMethodType(DataDecl d, int ctorIndex, {List<Level>? levels}) {
  final ctor = d.ctors[ctorIndex];
  final paramCount = d.params.length;
  final indexCount = d.indices.length;
  final argCount = ctor.args.length;

  // Track which ctor-arg positions are recursive.
  final recursivePositions = <int>[];
  for (var j = 0; j < argCount; j++) {
    if (_isRecursiveOccurrence(d.name, ctor.args[j].type)) {
      recursivePositions.add(j);
    }
  }
  final ihCount = recursivePositions.length;

  // Layout at the innermost point (depth 0 = innermost):
  //   IH_{last recursive} @ 0
  //   IH_{second-to-last} @ 1
  //   ...
  //   IH_{first recursive} @ ihCount - 1
  //   a_{k-1} @ ihCount
  //   a_{k-2} @ ihCount + 1
  //   ...
  //   a_0 @ ihCount + argCount - 1
  //   prior methods (for ctors 0..ctorIndex-1) @ ihCount + argCount ..
  //                                              ihCount + argCount + ctorIndex - 1
  //   index_{last} @ ihCount + argCount + ctorIndex
  //   ...
  //   index_0 @ ihCount + argCount + ctorIndex + indexCount - 1
  //   motive @ ihCount + argCount + ctorIndex + indexCount
  //   param_{p-1} @ ihCount + argCount + ctorIndex + indexCount + 1
  //   ...
  //   param_0 @ ihCount + argCount + ctorIndex + indexCount + paramCount
  //
  // The `ctorIndex` offset is load-bearing: when synthRecursorType
  // wraps methods outer-to-inner (method 0 outermost, method n-1
  // innermost), the method for ctor i has (ctorIndex = i) prior
  // methods already wrapped *outside* it. From the inside of method i,
  // those prior methods sit between the ctor args and the indices, so
  // omitting the offset aliases the motive with the wrong binder and
  // produces an ill-formed type (failing both checking and
  // ι-reduction).

  // Depth of ctor arg j at the innermost point:
  //   a_j @ ihCount + (argCount - 1 - j)
  int argDepthAtInner(int j) => ihCount + (argCount - 1 - j);
  final motiveDepthAtInner = ihCount + argCount + ctorIndex + indexCount;
  int paramDepthAtInner(int i) =>
      ihCount + argCount + ctorIndex + indexCount + 1 + (paramCount - 1 - i);

  // Remap a Term `t` that was elaborated under (params ++ indices ++
  // ctor.args) so TBound(k) for k < argCount refers to ctor arg
  // (argCount - 1 - k), for argCount <= k < argCount + indexCount
  // refers to index (indexCount - 1 - (k - argCount)), and for
  // k >= argCount + indexCount refers to param (k - argCount - indexCount).
  //
  // At the *innermost method point*, remap these to the method's
  // depths.
  Term remapAtInner(Term t) => switch (t) {
    TBound(:final index) when index < argCount => TBound(
      argDepthAtInner(argCount - 1 - index),
    ),
    TBound(:final index) when index < argCount + indexCount => TBound(
      ihCount + argCount + ctorIndex + (index - argCount),
    ),
    TBound(:final index) => TBound(
      paramDepthAtInner(paramCount - 1 - (index - argCount - indexCount)),
    ),
    TType() ||
    TUnknown() ||
    TSProp() ||
    TProp() ||
    TFree() ||
    TBound() ||
    TTop() ||
    TMeta() => t,
    TApp(:final fn, :final arg) => TApp(remapAtInner(fn), remapAtInner(arg)),
    TLam() || TPi() || TLet() => t,
    TData(:final name, :final args, :final levels) => TData(name, [
      for (final a in args) remapAtInner(a),
    ], levels: levels),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [
        for (final a in args) remapAtInner(a),
      ], levels: levels),
    TRec() => t,
    TMutualRec() => t,
    TQuot() => t,
    TQuotMk() => t,
    TQuotLift() => t,
    TQuotSound() => t,
    TQuotInd() => t,
    // TMatch in a ctor arg/result-index type is not meaningful for
    // recursor synthesis, ctor signatures are types, not terms.
    // A well-typed ctor can't contain a TMatch inside its signature
    // (match is term-level), so this path is unreachable at runtime.
    // Kept exhaustive so the compiler stays green.
    TMatch() => t,
    TProj() => t,
  };

  // Build the innermost expression: P ctor.resultIndices (C params args).
  Term inner = TBound(motiveDepthAtInner);
  for (final idx in ctor.resultIndices) {
    inner = TApp(inner, remapAtInner(idx));
  }
  final ctorInstanceArgs = <Term>[
    for (var i = 0; i < paramCount; i++) TBound(paramDepthAtInner(i)),
    for (var j = 0; j < argCount; j++) TBound(argDepthAtInner(j)),
  ];
  final dataLevels =
      levels ?? <Level>[for (var i = 0; i < d.levelParams.length; i++) LVar(i)];
  inner = TApp(
    inner,
    TConstr(d.name, ctor.name, ctorInstanceArgs, levels: dataLevels),
  );

  // Wrap IHs from innermost outward. The innermost-wrapped IH
  // corresponds to the LAST recursive position (recursivePositions.last).
  // As we wrap each outer IH, depth-from-innermost of existing binders
  // shifts: each outer wrap adds 1 to the effective depth seen by the
  // inner-body. So when wrapping IH_m (m counted outward from
  // innermost, so the outermost IH is IH_{ihCount - 1}), the body at
  // that point has had (m) IHs wrapped under it already.
  //
  // To build the IH's TYPE (which references the recursive arg's
  // index-level args and the arg itself), we compute the references
  // AT THE POINT where the IH Pi's domain is being built, one binder
  // *outside* the next-innermost IH (if any). The invariant:
  // the IH's domain sees binders starting just below "where the IH
  // pi will sit", which corresponds to: all more-innermost IHs NOT
  // yet in scope. So for the m-th outward IH:
  //   - motive is at depth (ihCount - 1 - m) + argCount = argCount + ihCount - 1 - m
  //     Wait. Let me re-derive.
  //
  // At the moment we're building IH_m's type (to be wrapped as Pi):
  //   Already-in-scope (innermost-first): IH_{m-1 outward} at 0, ...,
  //     IH_0-outward at m-1. So m IHs already exist inside.
  //   After those: a_{k-1} at m, ..., a_0 at m + argCount - 1.
  //   Motive at m + argCount.
  //   Params at m + argCount + 1 ... m + argCount + paramCount.
  //
  // Actually a problem: when we build IH_m's DOMAIN (a type), the
  // binders visible to that type-term start FROM the current point,
  // so the "innermost-first" enumeration above is what we want.
  //
  // Let buildIHDomainAtPos(m) return the type `P sub-indices(a_j) a_j`
  // when a_j is the j-th ctor arg and IH_m (the m-th outward IH)
  // corresponds to the (ihCount - 1 - m)-th entry of recursivePositions.

  Term buildIHDomain(int mOutward) {
    // Which ctor-arg position does this IH correspond to?
    // IH_m outward corresponds to recursivePositions[ihCount - 1 - mOutward].
    // The innermost-wrapped IH (m=0 outward) matches the LAST
    // recursive position.
    final posIdx = recursivePositions[ihCount - 1 - mOutward];
    final argType = ctor.args[posIdx].type;

    // At the point where we build this IH's DOMAIN: the domain lives
    // in the OUTER context of the Pi we're about to wrap. In the
    // FINAL term, the outer-IH Pis sit *outside* this one, and the
    // inner-IH Pis sit inside. So the domain's de Bruijn context
    // (innermost-first) looks like:
    //
    //   outer IH binders (ihCount - 1 - mOutward of them, innermost),
    //   then a_{k-1} .. a_0,
    //   then prior-ctor method binders (ctorIndex of them),
    //   then index binders (indexCount of them),
    //   then motive,
    //   then params (paramCount of them, outermost).
    //
    // The outer-IH binders aren't referenced by this domain, but they
    // DO occupy slots 0..(outerCount-1), so motive / arg / param depths
    // all shift up by `outerCount = ihCount - 1 - mOutward` (the count
    // of OUTER IHs only, not inner ones). This shift is identically
    // zero for ctors with a single recursive arg (Nat.succ, List.cons,
    // Vec.vcons), so any error here stays invisible until a ctor has
    // ≥ 2 recursive args (Tree.node, Forest.fcons): test those.
    final outerCount = ihCount - 1 - mOutward;
    int argDepth(int j) => outerCount + (argCount - 1 - j);
    final motiveDepth = outerCount + argCount + ctorIndex + indexCount;
    int paramDepth(int i) =>
        outerCount +
        argCount +
        ctorIndex +
        indexCount +
        1 +
        (paramCount - 1 - i);

    // `argType` was elaborated at the point *before* ctor.args[posIdx]
    // was pushed, i.e. under scope `[ctor.args[posIdx-1], ...,
    // ctor.args[0], params...]`. Within argType, elab-TBound(index):
    //   - index < posIdx: ctor.args[posIdx - 1 - index]
    //   - index >= posIdx: param_{paramCount - 1 - (index - posIdx)}
    //
    // The returned depth is relative to the method context with no Pi
    // chain binders in scope.
    int remapArgTypeDepth(int index) =>
        index < posIdx
            ? argDepth(posIdx - 1 - index)
            : paramDepth(paramCount - 1 - (index - posIdx));

    Term remapArgType(Term t) => switch (t) {
      TBound(:final index) => TBound(remapArgTypeDepth(index)),
      TType() ||
      TUnknown() ||
      TSProp() ||
      TProp() ||
      TFree() ||
      TTop() ||
      TMeta() => t,
      TApp(:final fn, :final arg) => TApp(remapArgType(fn), remapArgType(arg)),
      TLam() || TPi() || TLet() => t,
      TData(:final name, :final args, :final levels) => TData(name, [
        for (final a in args) remapArgType(a),
      ], levels: levels),
      TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
        TConstr(dataName, ctorName, [
          for (final a in args) remapArgType(a),
        ], levels: levels),
      TRec() => t,
      TMutualRec() => t,
      TQuot() => t,
      TQuotMk() => t,
      TQuotLift() => t,
      TQuotSound() => t,
      TQuotInd() => t,
      // Ctor signatures are types; TMatch is term-level and does
      // not appear inside them under any well-typed shape.
      TMatch() => t,
      TProj() => t,
    };

    // Rebase a term that was elaborated under `depth` Pi-chain binders
    // (plus the ctor-arg scope) into the IH builder's context.
    //
    // `TBound(k)` with `k < depth` names a Pi-chain binder (the
    // innermost Pi binder at 0). Those binders keep their positions in
    // the final term, so the reference is unchanged. `TBound(k)` with
    // `k >= depth` names an outer binding at source index `k - depth`;
    // remap that through the ctor telescope and shift it past the
    // `depth` Pi binders that sit between the term and the method
    // context. Binders introduced inside the term (nested Pi/Lam/Let)
    // increase `depth`, so they are treated as local too.
    //
    // This is the correction for dependent Pi chains: the previous code
    // fed every TBound through `remapArgType`, which assumes depth 0, so
    // a reference to an earlier Pi binder was mistaken for an outer
    // param. For `(y: A) -> Eq A y y -> ...`, `A` under the y binder is
    // depth 1 and was remapped to a free `TBound(3)`.
    Term rebasePiTerm(Term t, int depth) => switch (t) {
      TBound(:final index) when index < depth => t,
      TBound(:final index) => TBound(remapArgTypeDepth(index - depth) + depth),
      TType() ||
      TUnknown() ||
      TSProp() ||
      TProp() ||
      TFree() ||
      TTop() ||
      TRec() ||
      TMutualRec() ||
      TMeta() => t,
      TApp(:final fn, :final arg) => TApp(
        rebasePiTerm(fn, depth),
        rebasePiTerm(arg, depth),
      ),
      TPi(:final domain, :final codomain, :final name, :final icit) => TPi(
        rebasePiTerm(domain, depth),
        rebasePiTerm(codomain, depth + 1),
        name: name,
        icit: icit,
      ),
      TLam(:final domain, :final body, :final name, :final icit) => TLam(
        rebasePiTerm(domain, depth),
        rebasePiTerm(body, depth + 1),
        name: name,
        icit: icit,
      ),
      TLet(:final domain, :final bound, :final body, :final name) => TLet(
        rebasePiTerm(domain, depth),
        rebasePiTerm(bound, depth),
        rebasePiTerm(body, depth + 1),
        name: name,
      ),
      TData(:final name, :final args, :final levels) => TData(name, [
        for (final a in args) rebasePiTerm(a, depth),
      ], levels: levels),
      TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
        TConstr(dataName, ctorName, [
          for (final a in args) rebasePiTerm(a, depth),
        ], levels: levels),
      TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
        rebasePiTerm(scrutinee, depth),
        motive == null ? null : rebasePiTerm(motive, depth),
        [
          for (final c in cases)
            TMatchCase(
              c.ctorName,
              c.nBinders,
              rebasePiTerm(c.body, depth + c.nBinders),
              c.binderNames,
              span: c.span,
            ),
        ],
      ),
      TQuot(:final carrier, :final relation, :final sort) => TQuot(
        rebasePiTerm(carrier, depth),
        rebasePiTerm(relation, depth),
        sort,
      ),
      TQuotMk(:final arg, :final sort) => TQuotMk(
        rebasePiTerm(arg, depth),
        sort,
      ),
      TQuotLift(:final fn, :final proof) => TQuotLift(
        rebasePiTerm(fn, depth),
        rebasePiTerm(proof, depth),
      ),
      TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
        rebasePiTerm(lhs, depth),
        rebasePiTerm(rhs, depth),
        rebasePiTerm(proof, depth),
      ),
      TQuotInd(:final motive, :final proof) => TQuotInd(
        rebasePiTerm(motive, depth),
        rebasePiTerm(proof, depth),
      ),
      TProj(:final expr, :final fieldName) => TProj(
        rebasePiTerm(expr, depth),
        fieldName,
      ),
    };

    // IH domain = P <sub-indices of a_posIdx> a_posIdx.
    // sub-indices come from argType (must be TData(d.name, ...) per
    // positivity). The first `paramCount` entries of its args are the
    // data's params; the remaining `indexCount` are the sub-indices.
    //
    // For Pi-typed recursive args (e.g. `f : (y: A) -> R y x -> Acc A R y`),
    // unwrap the TPi chain and build a quantified IH:
    //   (y: A) -> (r: R y x) -> P R y (f y r)
    if (argType is TPi) {
      final piChain = <(String?, Term)>[]; // outermost-first
      Term baseType = argType;
      while (baseType is TPi) {
        piChain.add((baseType.name, baseType.domain));
        baseType = baseType.codomain;
      }
      if (baseType is TData && baseType.name == d.name) {
        final nPis = piChain.length;
        final shiftedMotiveDepth = motiveDepth + nPis;
        final shiftedArgDepth = argDepth(posIdx) + nPis;
        // Build body: P <shifted sub-indices> (f var_nPis-1 ... var_0)
        Term body = TBound(shiftedMotiveDepth);
        // Sub-indices live under all nPis Pi binders. References to
        // those binders keep their indices; outer references are
        // remapped and shifted past the Pi chain.
        for (var k = 0; k < indexCount; k++) {
          final subIdx = baseType.args[paramCount + k];
          body = TApp(body, rebasePiTerm(subIdx, nPis));
        }
        // appliedF = f applied to Pi binder variables (innermost-first:
        // outermost binder at TBound(nPis-1), innermost at TBound(0)).
        Term appliedF = TBound(shiftedArgDepth);
        for (var i = 0; i < nPis; i++) {
          appliedF = TApp(appliedF, TBound(nPis - 1 - i));
        }
        body = TApp(body, appliedF);
        // Wrap with TPis innermost-first. Each domain is checked under
        // the Pi binders that are still outside it, i.e. the first `i`
        // binders of the chain, so rebase at depth i.
        Term result = body;
        for (var i = nPis - 1; i >= 0; i--) {
          final (name, domain) = piChain[i];
          result = TPi(rebasePiTerm(domain, i), result, name: name);
        }
        return result;
      }
      // Fall through for non-TData TPi recursive args.
    }
    // Default: direct application to the recursive arg (TData or non-TPi).
    {
      Term ihType = TBound(motiveDepth);
      if (argType is TData) {
        for (var k = 0; k < indexCount; k++) {
          ihType = TApp(ihType, remapArgType(argType.args[paramCount + k]));
        }
      }
      ihType = TApp(ihType, TBound(argDepth(posIdx)));
      return ihType;
    }
  }

  // Start with `inner`. Wrap IHs innermost-first (m=0 is innermost
  // IH), which corresponds to iterating mOutward = 0 .. ihCount-1.
  Term result = inner;
  for (var mOutward = 0; mOutward < ihCount; mOutward++) {
    final ihDom = buildIHDomain(mOutward);
    result = TPi(ihDom, result, name: null);
  }

  // Now wrap the ctor args. Innermost ctor arg is a_{argCount-1},
  // outermost is a_0. Each arg's type was elaborated under
  // (params ++ prior ctor args), which matches the method's layout
  // at that wrap point:
  //   At the wrap of arg j (going outer), depth from innermost (the
  //   current result) is: argCount - 1 - j already-wrapped args + 0
  //   IHs (IHs live inside the innermost region, not outside the
  //   args). Plus param binders outside.
  //
  // Check: arg j's type was elaborated with TBound(0) meaning "the
  // innermost binder at that point," which is `a_{j-1}` (the previous
  // ctor arg) in the original scope. At our wrap point, `a_{j-1}` is
  // indeed at depth 0 (innermost), because we've already wrapped
  // `a_{j+1} .. a_{argCount-1}` as MORE INNER Pis, no wait, we're
  // wrapping outer to inner by iterating j from argCount-1 down.
  // After wrapping a_{argCount-1} innermost, THEN a_{argCount-2}
  // outer, at that outer wrap point `a_{argCount-2}` sees the
  // already-wrapped stuff inside (which includes a_{argCount-1}, the
  // IHs, and `inner`). No wait, a_{argCount-2}'s type itself was
  // elaborated BEFORE a_{argCount-1} existed, so a_{argCount-2}'s
  // type only references earlier binders.
  //
  // The correct statement: arg j's type references `TBound(k)` where
  // k < j means "prior ctor arg" and k >= j refers to params. At the
  // wrap point for arg j (when it's about to be wrapped as the new
  // outer Pi), arg j+1..argCount-1 are inside, IHs are inside, inner
  // is inside. So the "depth-0 binder" at this wrap point is arg j+1
  // if we've wrapped arg j+1 already, etc.
  //
  // But arg j's type doesn't REFERENCE arg j+1, that arg doesn't
  // exist yet in its elaboration scope. So it's fine.
  //
  // What arg j's type DOES reference: arg 0..j-1 and params. At the
  // wrap point for arg j:
  //   - arg j+1..argCount-1 already wrapped inside; total of
  //     (argCount - 1 - j) binders.
  //   - IHs wrapped inside after those args; ihCount binders.
  //   - inner sits innermost.
  //   Total binders between this wrap point and the original elab
  //   scope of arg j: (argCount - 1 - j) + ihCount.
  //
  // But wait, arg j's type doesn't see any of that; it was
  // elaborated under just (params ++ arg 0..j-1). At the wrap point,
  // the binders visible to the Pi-wrapping mechanism are whatever
  // we've placed so far. To write a TBound that references arg i
  // (i < j), we need the de Bruijn depth of arg i in the RESULT
  // scope at the wrap point.
  //
  // Actually, we don't need to remap arg j's type at all, because
  // it's being introduced as a NEW binder whose domain we provide
  // as-is. The domain's TBound references are relative to ITS OWN
  // context (the outside, where prior args and params are bound).
  // If the outside context matches what the type was elaborated
  // under, no shift is needed.
  //
  // The outside context when wrapping arg j:
  //   Innermost: arg j-1 (if any), arg j-2, ..., arg 0, motive,
  //   params... Exactly matching the elaboration scope of arg j's
  //   type (well, plus motive and param-vs-param-indexed, motive is
  //   innermost among the outside's binders above arg 0).
  //
  // Wait. The elaboration scope of arg j's type is (params ++ args 0..j-1),
  // ordered innermost-first as: arg j-1, arg j-2, ..., arg 0,
  // param_{p-1}, ..., param_0.
  //
  // At the wrap point for arg j, our OUTSIDE scope is actually:
  // motive (just introduced from the outside's perspective, will be
  // further wrapped later)... no, we haven't wrapped motive yet
  // motive is wrapped in synthRecursorType AFTER all methods are
  // built. So at the wrap point for arg j, the outside context from
  // the method's perspective has:
  //   motive, param_{p-1}, ..., param_0.
  //
  // Hmm, actually the outside context for the whole method-building
  // operation is: params bound outermost, motive innermost-of-outside.
  // Then the method itself starts wrapping args (outermost arg = arg 0,
  // innermost arg = arg argCount-1). Then inside the innermost arg,
  // IHs are wrapped. Then `inner` sits inside everything.
  //
  // So at the arg j wrap point, the OUTSIDE context (innermost-first)
  // is:
  //   arg j-1 @ 0
  //   arg j-2 @ 1
  //   ...
  //   arg 0 @ j-1
  //   motive @ j
  //   param_{p-1} @ j+1
  //   ...
  //   param_0 @ j+paramCount
  //
  // The elaboration scope of arg j's type (original) was:
  //   arg j-1 @ 0
  //   ...
  //   arg 0 @ j-1
  //   param_{p-1} @ j
  //   ...
  //   param_0 @ j+paramCount-1
  //
  // The difference: the recursor's method context has MOTIVE inserted
  // between args and params. So arg j's type's TBound(k) references:
  //   - k < j (ctor arg): same depth in both → no shift.
  //   - k >= j (param): original depth k. New depth: k + 1 (one more
  //     for the motive).
  //
  // So yes, shift by 1 the TBound references to params.

  // The ctor-arg's type was elaborated under (params ++ prior ctor args).
  // In the recursor method's scope, prior ctor args are at the same
  // positions (unchanged), but params are pushed DOWN by the binders
  // inserted between: motive (1) + prior methods (ctorIndex) + indices
  // (indexCount).
  final paramShift = 1 + ctorIndex + indexCount;
  Term shiftArgType(Term t, int j, int depth) => switch (t) {
    TBound(:final index) when index < j => t, // ctor arg, unchanged
    TBound(:final index) => TBound(index + paramShift),
    TType() ||
    TUnknown() ||
    TSProp() ||
    TProp() ||
    TFree() ||
    TTop() ||
    TMeta() => t,
    TApp(:final fn, :final arg) => TApp(
      shiftArgType(fn, j, depth),
      shiftArgType(arg, j, depth + 0),
    ),
    // Pis and Lams in arg types: don't shift under the new binder,
    // since the "j threshold" for this arg's own free refs stays
    // the same. We don't expect Pi inside arg types
    // (positivity rules that out for the recursive case); non-
    // recursive arg types with Pi are possible, so handle them.
    TPi(:final domain, :final codomain, :final name) => TPi(
      shiftArgType(domain, j, depth),
      shiftArgType(codomain, j + 1, depth + 1),
      name: name,
    ),
    TLam(:final domain, :final body, :final name) => TLam(
      shiftArgType(domain, j, depth),
      shiftArgType(body, j + 1, depth + 1),
      name: name,
    ),
    TLet(:final domain, :final bound, :final body, :final name) => TLet(
      shiftArgType(domain, j, depth),
      shiftArgType(bound, j, depth),
      shiftArgType(body, j + 1, depth + 1),
      name: name,
    ),
    TData(:final name, :final args, :final levels) => TData(name, [
      for (final a in args) shiftArgType(a, j, depth),
    ], levels: levels),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [
        for (final a in args) shiftArgType(a, j, depth),
      ], levels: levels),
    TRec() => t,
    TMutualRec() => t,
    TQuot() => t,
    TQuotMk() => t,
    TQuotLift() => t,
    TQuotSound() => t,
    TQuotInd() => t,
    // Ctor signatures are types; TMatch is term-level.
    TMatch() => t,
    TProj() => t,
  };

  for (var j = argCount - 1; j >= 0; j--) {
    final shifted = shiftArgType(ctor.args[j].type, j, 0);
    result = TPi(shifted, result, name: ctor.args[j].name);
  }

  return result;
}

/// Substitute every occurrence of any level in [replacements] in [value]
/// with its replacement value, refining `VPi` codomain closures at context
/// [level] under [env].
///
/// The substitution is simultaneous: a free `NVar` whose absolute level is
/// a key in [replacements] is replaced directly, and the replacement is
/// not traversed again. `substNVar` replaces the domain of a `VPi` but
/// leaves its codomain closure untouched: the closure is a `Term` over the
/// captured env, not a value, so a plain value substitution cannot reach
/// it. This variant opens the codomain at [level], substitutes in the
/// opened body, quotes it back at `level + 1`, and rebuilds the closure
/// over [env]. The same treatment applies to nested `VPi`s, to `VPi`s
/// nested in `VData`, `VConstr`, and the quotient forms, and to `VPi`s
/// inside `NApp`/`NProj`/`NStuck` arguments. `VFun` and `VMatch` fall back
/// to [substNVar]-style handling.
Value substNVarsAt(
  Value value,
  Map<int, Value> replacements,
  int level,
  Env env,
) {
  if (replacements.isEmpty) return value;
  if (value is VNeutral) {
    final n = value.neutral;
    switch (n) {
      case NVar(level: final nvLevel):
        return replacements[nvLevel] ?? value;
      case NApp(:final fn, :final arg):
        // The function head is a neutral function, not the scrutinee (a
        // data value), so only the argument can contain the scrutinee.
        final newArg = substNVarsAt(arg, replacements, level, env);
        if (identical(newArg, arg)) return value;
        return VNeutral(NApp(fn, newArg));
      case NProj(:final expr, :final fieldName):
        final newExpr = substNVarsAt(expr, replacements, level, env);
        if (identical(newExpr, expr)) return value;
        return VNeutral(NProj(newExpr, fieldName));
      case NStuck():
        final newStuck = substNVarsAt(n.value, replacements, level, env);
        if (identical(newStuck, n.value)) return value;
        return VNeutral(NStuck(newStuck));
      default:
        return value;
    }
  }
  if (value is VPi) {
    final nd = substNVarsAt(value.domain, replacements, level, env);
    final opened = eval(
      value.codomain.body,
      value.codomain.env.extend(VNeutral(NVar(level))),
    );
    final subbed = substNVarsAt(
      opened,
      replacements,
      level + 1,
      env.extend(VNeutral(NVar(level))),
    );
    final body = quote(level + 1, subbed);
    return VPi(
      nd,
      Closure(env, body, bodyIsNormal: true),
      name: value.name,
      icit: value.icit,
    );
  }
  if (value is VData) {
    final newArgs = <Value>[];
    var changed = false;
    for (final a in value.args) {
      final na = substNVarsAt(a, replacements, level, env);
      newArgs.add(na);
      if (!identical(na, a)) changed = true;
    }
    return changed ? VData(value.name, newArgs, levels: value.levels) : value;
  }
  if (value is VConstr) {
    final newArgs = <Value>[];
    var changed = false;
    for (final a in value.args) {
      final na = substNVarsAt(a, replacements, level, env);
      newArgs.add(na);
      if (!identical(na, a)) changed = true;
    }
    return changed
        ? VConstr(value.dataName, value.ctorName, newArgs, levels: value.levels)
        : value;
  }
  if (value is VQuot) {
    final carrier = substNVarsAt(value.carrier, replacements, level, env);
    final relation = substNVarsAt(value.relation, replacements, level, env);
    return identical(carrier, value.carrier) &&
            identical(relation, value.relation)
        ? value
        : VQuot(carrier, relation, value.sort);
  }
  if (value is VQuotMk) {
    final arg = substNVarsAt(value.arg, replacements, level, env);
    return identical(arg, value.arg) ? value : VQuotMk(arg, value.sort);
  }
  if (value is VQuotLift) {
    final fn = substNVarsAt(value.fn, replacements, level, env);
    final proof = substNVarsAt(value.proof, replacements, level, env);
    return identical(fn, value.fn) && identical(proof, value.proof)
        ? value
        : VQuotLift(fn, proof);
  }
  if (value is VQuotSound) {
    final lhs = substNVarsAt(value.lhs, replacements, level, env);
    final rhs = substNVarsAt(value.rhs, replacements, level, env);
    final proof = substNVarsAt(value.proof, replacements, level, env);
    return identical(lhs, value.lhs) &&
            identical(rhs, value.rhs) &&
            identical(proof, value.proof)
        ? value
        : VQuotSound(lhs, rhs, proof);
  }
  if (value is VQuotInd) {
    final motive = substNVarsAt(value.motive, replacements, level, env);
    final proof = substNVarsAt(value.proof, replacements, level, env);
    return identical(motive, value.motive) && identical(proof, value.proof)
        ? value
        : VQuotInd(motive, proof);
  }
  if (value is VFun) {
    var changed = false;
    final newSpine = <Value>[];
    for (final a in value.spine) {
      final na = substNVarsAt(a, replacements, level, env);
      newSpine.add(na);
      if (!identical(na, a)) changed = true;
    }
    if (!changed) return value;
    if (newSpine.length >= value.arity &&
        newSpine[value.decreasingArg] is VConstr) {
      var unfolded = value.lam;
      for (final a in newSpine) {
        unfolded = apply(unfolded, a);
      }
      return unfolded;
    }
    return VFun(
      value.name,
      value.lam,
      value.decreasingArg,
      value.arity,
      newSpine,
      levels: value.levels,
    );
  }
  if (value is VMatch) {
    // A stuck match's arm bodies are Terms over the captured env, not
    // Values, so the structural cases above never reach the outer
    // variable inside them. Quote at the arm level (which reindexes the
    // bodies against the outer scope), substitute by absolute level,
    // and evaluate in the arm env. This is the same quote/subst/eval
    // discipline `_refineExpectedForArm` uses for indexed matches.
    final quoted = quote(level, value);
    final substituted = _substByLevelAt(quoted, replacements, level);
    if (identical(substituted, quoted)) return value;
    return eval(substituted, env);
  }
  return value;
}

/// Substitute every occurrence of `VNeutral(NVar(scrutLevel))` in [value]
/// with [replacement], refining `VPi` codomain closures at context
/// [level] under [env].
Value substNVarAt(
  Value value,
  int scrutLevel,
  Value replacement,
  int level,
  Env env,
) => substNVarsAt(value, {scrutLevel: replacement}, level, env);

/// Rebuild [ctx] with [substNVarsAt] applied to each binder type at the arm
/// context's [armLevel] and [armEnv].
///
/// Shared by the kernel's match-arm check and the elaborator's arm setup.
/// An outer binder type that mentions the scrutinee or a refined index is
/// rebuilt with [outerReplacements], while an arm binder type built from the
/// constructor telescope is rebuilt with the index-only [armReplacements]
/// so the scrutinee replacement stays out of it. A binder that is itself a
/// replacement key keeps its declared type; values, neutrals, environments,
/// and levels are preserved, and unchanged nodes are shared. The arm level
/// is used because the refined type is consulted at the arm, where its Pi
/// binders open at that level and the constructor-argument neutrals are in
/// scope.
Ctx _substNVarsInCtx(
  Ctx ctx,
  Map<int, Value> outerReplacements,
  Map<int, Value> armReplacements,
  int armLevel,
  Env armEnv,
  int outerLevel,
) {
  switch (ctx) {
    case CNil():
      return ctx;
    case CCons(
      :final type,
      :final value,
      :final neutral,
      :final env,
      :final level,
      :final rest,
    ):
      // Outer binder types use the full substitution (index refinement plus
      // scrutinee replacement), skipping a binder that is itself a key so
      // the bound variable keeps its declared type. Arm binder types are
      // constructed from the constructor telescope and use only the index
      // substitution, never the scrutinee replacement.
      final varLevel = level - 1;
      final Value newType;
      if (varLevel >= outerLevel) {
        newType =
            armReplacements.isEmpty
                ? type
                : substNVarsAt(type, armReplacements, armLevel, armEnv);
      } else if (outerReplacements.containsKey(varLevel)) {
        newType = type;
      } else {
        newType =
            outerReplacements.isEmpty
                ? type
                : substNVarsAt(type, outerReplacements, armLevel, armEnv);
      }
      final newRest = _substNVarsInCtx(
        rest,
        outerReplacements,
        armReplacements,
        armLevel,
        armEnv,
        outerLevel,
      );
      if (identical(newType, type) && identical(newRest, rest)) {
        return ctx;
      }
      return CCons(newType, value, neutral, env, level, newRest);
  }
}

/// Substitute every occurrence of `VNeutral(NVar(scrutLevel))` in [value]
/// with [replacement]. Used for per-arm expected-type computation when
/// matching on a variable scrutinee with non-indexed data: replaces the
/// scrutinee variable with the ctor result in the expected type.
Value substNVar(Value value, int scrutLevel, Value replacement) {
  if (value is VNeutral) {
    // Descend into the neutral's components so that NVar references
    // embedded in NApp args are replaced.
    final n = value.neutral;
    switch (n) {
      case NVar(:final level):
        return level == scrutLevel ? replacement : value;
      case NApp(:final fn, :final arg):
        final newArg = substNVar(arg, scrutLevel, replacement);
        if (identical(newArg, arg)) return value;
        return VNeutral(NApp(fn, newArg));
      case NProj(:final expr, :final fieldName):
        final newExpr = substNVar(expr, scrutLevel, replacement);
        if (identical(newExpr, expr)) return value;
        return VNeutral(NProj(newExpr, fieldName));
      case NStuck():
        final newStuck = substNVar(n.value, scrutLevel, replacement);
        if (identical(newStuck, n.value)) return value;
        return VNeutral(NStuck(newStuck));
      default:
        return value;
    }
  }
  if (value is VData) {
    final newArgs = <Value>[];
    var changed = false;
    for (final a in value.args) {
      final na = substNVar(a, scrutLevel, replacement);
      newArgs.add(na);
      if (!identical(na, a)) changed = true;
    }
    return changed ? VData(value.name, newArgs, levels: value.levels) : value;
  }
  if (value is VConstr) {
    final newArgs = <Value>[];
    var changed = false;
    for (final a in value.args) {
      final na = substNVar(a, scrutLevel, replacement);
      newArgs.add(na);
      if (!identical(na, a)) changed = true;
    }
    return changed
        ? VConstr(value.dataName, value.ctorName, newArgs, levels: value.levels)
        : value;
  }
  if (value is VQuot) {
    final carrier = substNVar(value.carrier, scrutLevel, replacement);
    final relation = substNVar(value.relation, scrutLevel, replacement);
    return identical(carrier, value.carrier) &&
            identical(relation, value.relation)
        ? value
        : VQuot(carrier, relation, value.sort);
  }
  if (value is VQuotMk) {
    final arg = substNVar(value.arg, scrutLevel, replacement);
    return identical(arg, value.arg) ? value : VQuotMk(arg, value.sort);
  }
  if (value is VQuotLift) {
    final fn = substNVar(value.fn, scrutLevel, replacement);
    final proof = substNVar(value.proof, scrutLevel, replacement);
    return identical(fn, value.fn) && identical(proof, value.proof)
        ? value
        : VQuotLift(fn, proof);
  }
  if (value is VQuotSound) {
    final lhs = substNVar(value.lhs, scrutLevel, replacement);
    final rhs = substNVar(value.rhs, scrutLevel, replacement);
    final proof = substNVar(value.proof, scrutLevel, replacement);
    return identical(lhs, value.lhs) &&
            identical(rhs, value.rhs) &&
            identical(proof, value.proof)
        ? value
        : VQuotSound(lhs, rhs, proof);
  }
  if (value is VQuotInd) {
    final motive = substNVar(value.motive, scrutLevel, replacement);
    final proof = substNVar(value.proof, scrutLevel, replacement);
    return identical(motive, value.motive) && identical(proof, value.proof)
        ? value
        : VQuotInd(motive, proof);
  }
  if (value is VPi) {
    final nd = substNVar(value.domain, scrutLevel, replacement);
    return identical(nd, value.domain)
        ? value
        : VPi(nd, value.codomain, name: value.name, icit: value.icit);
  }
  if (value is VFun) {
    var changed = false;
    final newSpine = <Value>[];
    for (final a in value.spine) {
      final na = substNVar(a, scrutLevel, replacement);
      newSpine.add(na);
      if (!identical(na, a)) changed = true;
    }
    if (!changed) return value;
    // Substituting the scrutinee can turn the decreasing argument into
    // a canonical constructor, e.g. `plus n zero` under `n := zero`.
    // Such an application is no longer stuck: unfold it exactly as the
    // evaluator's apply path would, instead of returning a frozen VFun
    // whose spine satisfies the fix-reduction guard. Callers compare
    // the result with conv, and conv never unfolds a VFun (it treats a
    // stuck VFun as opaque), so leaving it stale makes two
    // definitionally equal types look distinct.
    if (newSpine.length >= value.arity &&
        newSpine[value.decreasingArg] is VConstr) {
      var unfolded = value.lam;
      for (final a in newSpine) {
        unfolded = apply(unfolded, a);
      }
      return unfolded;
    }
    return VFun(
      value.name,
      value.lam,
      value.decreasingArg,
      value.arity,
      newSpine,
      levels: value.levels,
    );
  }
  if (value is VMatch) {
    final newScrutinee = substNVar(value.scrutinee, scrutLevel, replacement);
    final newMotive =
        value.motive == null
            ? null
            : substNVar(value.motive!, scrutLevel, replacement);
    if (identical(newScrutinee, value.scrutinee) &&
        identical(newMotive, value.motive)) {
      return value;
    }
    // If the scrutinee is now a VConstr, reduce the VMatch by
    // evaluating the matching arm body.
    if (newScrutinee is VConstr) {
      final cases = value.cases;
      final dataDecl = value.env.lookupData(newScrutinee.dataName);
      if (dataDecl != null) {
        final paramCount = dataDecl.params.length;
        TMatchCase? matched;
        for (final arm in cases) {
          if (arm.ctorName == newScrutinee.ctorName) {
            matched = TMatchCase(
              arm.ctorName,
              arm.nBinders,
              arm.body,
              arm.binderNames,
              span: arm.span,
            );
            break;
          }
        }
        if (matched == null && cases.any((a) => a.isWildcard)) {
          for (final arm in cases) {
            if (arm.isWildcard) {
              matched = TMatchCase(
                arm.ctorName,
                arm.nBinders,
                arm.body,
                arm.binderNames,
                span: arm.span,
              );
              break;
            }
          }
        }
        if (matched != null) {
          var armEnv = value.env;
          for (var i = 0; i < matched.nBinders; i++) {
            armEnv = armEnv.extend(newScrutinee.args[paramCount + i]);
          }
          return eval(matched.body, armEnv);
        }
      }
    }
    return VMatch(newScrutinee, newMotive, value.cases, value.env);
  }
  return value;
}

/// Whether [term] mentions one of the innermost [nBinders] binders
/// (de Bruijn indices `0 .. nBinders-1` at the outermost scope, shifted
/// by the binder depth encountered during the walk).
///
/// Used by null-motive inference to reject a first arm whose result type
/// depends on the arm's constructor binders: such a type cannot be
/// yielded as the match's type in the outer context, so the user must
/// write an explicit `returning`.
bool _termMentionsArmBinder(Term term, int nBinders) {
  final stack = <(Term, int)>[(term, 0)];
  while (stack.isNotEmpty) {
    final (current, depth) = stack.removeLast();
    switch (current) {
      case TBound(:final index):
        if (index >= depth && index - depth < nBinders) return true;
      case TType():
      case TUnknown():
      case TProp():
      case TSProp():
      case TFree():
      case TTop():
      case TRec():
      case TMutualRec():
      case TMeta():
        break;
      case TApp(:final fn, :final arg):
        stack.add((fn, depth));
        stack.add((arg, depth));
      case TPi(:final domain, :final codomain):
        stack.add((domain, depth));
        stack.add((codomain, depth + 1));
      case TLam(:final domain, :final body):
        stack.add((domain, depth));
        stack.add((body, depth + 1));
      case TLet(:final domain, :final bound, :final body):
        stack.add((domain, depth));
        stack.add((bound, depth));
        stack.add((body, depth + 1));
      case TData(:final args):
        for (final a in args) {
          stack.add((a, depth));
        }
      case TConstr(:final args):
        for (final a in args) {
          stack.add((a, depth));
        }
      case TMatch(:final scrutinee, :final motive, :final cases):
        stack.add((scrutinee, depth));
        if (motive != null) stack.add((motive, depth));
        for (final c in cases) {
          stack.add((c.body, depth + c.nBinders));
        }
      case TQuot(:final carrier, :final relation):
        stack.add((carrier, depth));
        stack.add((relation, depth));
      case TQuotMk(:final arg):
        stack.add((arg, depth));
      case TQuotLift(:final fn, :final proof):
        stack.add((fn, depth));
        stack.add((proof, depth));
      case TQuotSound(:final lhs, :final rhs, :final proof):
        stack.add((lhs, depth));
        stack.add((rhs, depth));
        stack.add((proof, depth));
      case TQuotInd(:final motive, :final proof):
        stack.add((motive, depth));
        stack.add((proof, depth));
      case TProj(:final expr):
        stack.add((expr, depth));
    }
  }
  return false;
}
