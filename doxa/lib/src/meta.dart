/// Metavariable infrastructure.
///
/// A metavariable is a kernel-level placeholder for a term the elaborator
/// has yet to fill in, inserted at positions where the user elided an
/// argument (implicit args, omitted annotations, inferred motives).
/// The design follows the metavariable-context treatment in Kovács's
/// elaboration-zoo, Lean 4, and Coq.
///
/// Key properties:
///
///  * Each meta has an integer ID; [TMeta(id)] in `term.dart` and
///    [NMeta(id)] in `value.dart` refer to this ID.
///  * Entries are a sealed hierarchy ([MetaEntry]) currently holding
///    term-metas; level-metas can be added additively by extending
///    the sealed class with [LevelMetaEntry]-style variants, matching
///    the Lean 4 pattern (`Level.mvar` vs. `Expr.mvar` as distinct
///    constructors in the same meta-context).
///  * The meta-context is owned by the elaborator, NOT by the driver
///    loop. `_drive`'s invariant ("no Dart call to another semantic
///    function") is preserved because meta lookups are local reads on
///    the context's backing list.
///  * Mutation (assigning a solution to an unsolved meta) happens
///    only in the elaborator / unifier layer. Once solved, an entry
///    is never re-solved; the append-only-plus-solve-once invariant
///    makes snapshot/restore straightforward: record the
///    list length and the list of meta-ids that were solved in the
///    scope, then truncate + re-null on failure.
library;

import 'ctx.dart';
import 'level.dart';
import 'proof_state.dart';
import 'surface.dart';
import 'sem_info.dart';
import 'term.dart';
import 'value.dart';

/// The kind of a postponed unification obligation.
///
/// [deferredUnificationEquation] records a conversion equation whose
/// decision is undecided because a flex-flex or flex-rigid step needs a
/// later metavariable solution. [deferredPatternProblem] records a flex
/// problem whose spine is not yet a Miller pattern but can become one
/// after later metavariable solutions. [deferredLevelEquation] and
/// [deferredLevelInequality] record level constraints whose decision waits
/// on level metavariables or finalization. [deferredTypeclassObligation]
/// records a dictionary goal whose class target still contains unsolved
/// term metavariables.
enum PostponedConstraintKind {
  /// A deferred conversion equation.
  deferredUnificationEquation,

  /// A deferred pattern problem whose spine is not yet a pattern.
  deferredPatternProblem,

  /// A deferred level equality `left = right`.
  deferredLevelEquation,

  /// A deferred level inequality `left <= right`.
  deferredLevelInequality,

  /// A deferred typeclass dictionary obligation.
  deferredTypeclassObligation,
}

/// The relation of a deferred level constraint.
enum LevelConstraintRelation {
  /// Equality of two levels.
  eq,

  /// Entailment `left <= right`.
  leq,
}

/// Lifecycle state of a postponed constraint.
enum PostponedConstraintState {
  /// The constraint has not been decided yet.
  pending,

  /// The constraint was discharged and removed from the store.
  solved,

  /// Retrying the constraint produced a definite mismatch.
  failed,
}

/// Result of one retry attempt for a postponed constraint.
enum ConstraintRetryOutcome {
  /// The constraint is discharged and can be removed.
  solved,

  /// The constraint is still undecided.
  pending,

  /// The constraint now mismatches definitely.
  failed,
}

/// Retry callback attached to a postponed constraint by the unifier.
typedef ConstraintRetry = ConstraintRetryOutcome Function();

/// A unification, pattern, or level obligation deferred to a boundary.
///
/// The shared base carries the stable allocation id, kind, origin span,
/// lifecycle state, retry callback, and the unsolved metavariable ids. Term
/// constraints add their term/value payload in [TermPostponedConstraint];
/// level constraints add levels and relation in [DeferredLevelConstraint].
sealed class PostponedConstraint {
  /// Stable allocation id, assigned by [MetaContext.allocateConstraintId].
  final int id;

  /// The constraint kind.
  final PostponedConstraintKind kind;

  /// Span of the source site that created the constraint, when known.
  final DoxaSpan? origin;

  /// Metavariable ids that were unsolved when the constraint was recorded.
  /// For a level constraint these are the term metavariables, if any; the
  /// level metavariable ids are in
  /// [DeferredLevelConstraint.unsolvedLevelMetaIds].
  final List<int> unsolvedMetaIds;

  /// Current lifecycle state.
  PostponedConstraintState state = PostponedConstraintState.pending;

  /// Retry callback installed by the unifier. Null for an inert record.
  ConstraintRetry? retry;

  /// Creates a constraint record.
  PostponedConstraint({
    required this.id,
    required this.kind,
    required this.origin,
    this.unsolvedMetaIds = const <int>[],
  });
}

/// Shared payload of a deferred term or pattern constraint.
sealed class TermPostponedConstraint extends PostponedConstraint {
  /// Why the constraint was postponed.
  final String reason;

  /// Conversion level of the recorded values.
  final int level;

  /// Local context at the recording site.
  final Ctx localCtx;

  /// Quoted left side at [level].
  final Term leftTerm;

  /// Quoted right side at [level].
  final Term rightTerm;

  /// Left side as a semantic value; retained for retry.
  final Value leftValue;

  /// Right side as a semantic value; retained for retry.
  final Value rightValue;

  /// The side left produced by a failed retry, when [state] is failed.
  Value? failureGot;

  /// The side left expected by a failed retry, when [state] is failed.
  Value? failureExpected;

  /// Creates a term-constraint payload.
  TermPostponedConstraint({
    required super.id,
    required super.origin,
    required super.unsolvedMetaIds,
    required this.reason,
    required this.level,
    required this.localCtx,
    required this.leftTerm,
    required this.rightTerm,
    required this.leftValue,
    required this.rightValue,
    required super.kind,
  });
}

/// A deferred level equality or inequality.
final class DeferredLevelConstraint extends PostponedConstraint {
  /// Left level side.
  Level left;

  /// Right level side.
  Level right;

  /// The relation to decide.
  LevelConstraintRelation relation;

  /// Level metavariable ids that were unsolved when the constraint was
  /// recorded (refreshed on retry).
  List<int> unsolvedLevelMetaIds;

  /// The metavariable id involved in an occurs check or cycle, when one was
  /// detected.
  int? occursCheckMetaId;

  /// Creates a deferred level constraint.
  DeferredLevelConstraint({
    required super.id,
    required super.origin,
    required this.left,
    required this.right,
    required this.relation,
    List<int> unsolvedLevelMetaIds = const <int>[],
    super.unsolvedMetaIds = const <int>[],
  }) : unsolvedLevelMetaIds = List<int>.of(unsolvedLevelMetaIds),
       super(
         kind:
             relation == LevelConstraintRelation.eq
                 ? PostponedConstraintKind.deferredLevelEquation
                 : PostponedConstraintKind.deferredLevelInequality,
       );
}

/// A deferred unification equation `left ≡ right`.
final class DeferredUnificationEquation extends TermPostponedConstraint {
  /// Creates a deferred equation.
  DeferredUnificationEquation({
    required super.id,
    required super.origin,
    required super.reason,
    required super.level,
    required super.localCtx,
    required super.unsolvedMetaIds,
    required super.leftTerm,
    required super.rightTerm,
    required super.leftValue,
    required super.rightValue,
  }) : super(kind: PostponedConstraintKind.deferredUnificationEquation);
}

/// A deferred flex problem whose spine is not yet a Miller pattern.
final class DeferredPatternProblem extends TermPostponedConstraint {
  /// The metavariable head whose spine is not yet a pattern.
  final int metaId;

  /// The spine values at recording time.
  final List<Value> spine;

  /// The spine quoted at [level].
  final List<Term> spineTerms;

  /// Creates a deferred pattern problem.
  DeferredPatternProblem({
    required super.id,
    required super.origin,
    required super.reason,
    required super.level,
    required super.localCtx,
    required super.unsolvedMetaIds,
    required super.leftTerm,
    required super.rightTerm,
    required super.leftValue,
    required super.rightValue,
    required this.metaId,
    required this.spine,
    required this.spineTerms,
  }) : super(kind: PostponedConstraintKind.deferredPatternProblem);
}

/// A deferred typeclass dictionary obligation.
///
/// Recorded when a class goal still contains an unsolved term metavariable.
/// The elaborated term carries a placeholder dictionary metavariable; retry
/// runs once the goal is meta-free and solves the placeholder with the found
/// dictionary term closed over [localCtx].
final class DeferredTypeclassObligation extends PostponedConstraint {
  /// The typeclass name.
  final String className;

  /// The quoted class goal at [level].
  final Term goalTerm;

  /// The conversion/context level of [goalTerm] and [localCtx].
  final int level;

  /// The local context at the recording site.
  final Ctx localCtx;

  /// The placeholder dictionary metavariable id.
  final int placeholderMetaId;

  /// The local binder names at the recording site, innermost first.
  final List<String> localNames;

  /// Names pre-bound for the recursive block at the recording site.
  final Set<String> recursiveBlockMembers;

  /// Name used in diagnostics for the recursive declaration.
  final String? recursiveOwner;

  /// The definite search error raised after the goal became meta-free, when
  /// [state] is failed.
  Object? failure;

  /// Creates a deferred typeclass obligation.
  DeferredTypeclassObligation({
    required super.id,
    required super.origin,
    required super.unsolvedMetaIds,
    required this.className,
    required this.goalTerm,
    required this.level,
    required this.localCtx,
    required this.placeholderMetaId,
    List<String> localNames = const <String>[],
    this.recursiveBlockMembers = const <String>{},
    this.recursiveOwner,
  }) : localNames = List<String>.of(localNames),
       super(kind: PostponedConstraintKind.deferredTypeclassObligation);
}

/// An entry in the metavariable context.
///
/// Sealed hierarchy, [LevelMetaEntry]-style variants can be added
/// alongside the existing [TermMetaEntry] branches without a union
/// dance. Each variant carries the minimum data needed for the
/// unifier to decide whether a solve is well-typed + well-scoped.
sealed class MetaEntry {
  /// The source span of the construct that allocated this meta, when one
  /// was recorded.
  ///
  /// The elaborator sets it for an implicit argument it inserts at an
  /// application site, so a diagnostic about the undetermined meta can
  /// point at the use rather than the enclosing declaration. Internal
  /// allocations leave it null.
  final DoxaSpan? span;

  /// True when identity-spine applications of this meta inside another
  /// solved meta's solution collapse to its open solution body.
  bool collapseNestedMetaSpines = false;

  /// True when a solved solution is quoted at the meta's declaration-site
  /// [TermMetaSolved.localCtx] level rather than closed over that context
  /// at ambient 0.
  ///
  /// Tactic goals (`intro`, `induction`, `cases`, `have`) store terms
  /// quoted at the goal context level. Such a term can contain no free
  /// `TBound` while still nesting a meta allocated at a deeper context
  /// level, so free indices alone do not identify the solution root.
  /// `solveCurrentGoal` sets this flag for open goals. Closed-over-context
  /// solves (`apply` explicit arguments, `constructor`, `revert`, the
  /// unifier, and typeclass placeholders) leave it false.
  bool solutionOpenAtLocalCtx = false;

  /// Base constructor.
  MetaEntry({this.span});

  /// True iff this meta has been assigned a solution.
  bool get isSolved;
}

/// An unsolved term-level metavariable.
///
/// Carries:
///
///  * [typeExpected]: the Value the solution must inhabit. The
///    unifier uses it both for type-check well-formedness of
///    candidate solutions and to drive motive inference.
///  * [localCtx]: the local binder context at the metavariable's
///    insertion site. Determines which free variables a valid
///    solution may mention (Kovács's "bound-variable pattern"
///    fragment plus Abel & Pientka pruning).
final class TermMetaUnsolved extends MetaEntry {
  /// The type the solution must inhabit.
  final Value typeExpected;

  /// The local context at the meta's insertion site.
  final Ctx localCtx;

  /// True when this meta is the placeholder dictionary allocated for a
  /// deferred typeclass obligation.
  final bool typeclassPlaceholder;

  /// Creates an unsolved term-meta entry.
  TermMetaUnsolved(
    this.typeExpected,
    this.localCtx, {
    super.span,
    this.typeclassPlaceholder = false,
  });

  @override
  bool get isSolved => false;

  @override
  String toString() => 'TermMetaUnsolved(at depth ${localCtx.level})';
}

/// A solved term-level metavariable.
///
/// The [solution] is a closed kernel [Term]; the unifier guarantees
/// it does not mention de Bruijn indices that would be out of scope
/// at the meta's original insertion site (pruning enforces this).
///
/// [typeExpected] is retained from the pre-solve entry so that
/// `_Infer(TMeta)` on a solved meta can return the expected type
/// directly rather than re-inferring the solution term. Re-inferring
/// the solution is problematic because pattern-unif solutions can
/// contain quoted stuck forms (e.g. `TMatch(null motive)`) that are
/// only well-typed in a specific check context, not standalone
/// infer. In Lean, Coq, and Agda, a meta's type is stored separately from
/// its solution; this mirrors that discipline.
final class TermMetaSolved extends MetaEntry {
  /// The solution term. Closed under the local context [localCtx]
  /// that was present at the meta's original insertion site.
  final Term solution;

  /// The type the solution inhabits, retained from the pre-solve
  /// [TermMetaUnsolved.typeExpected] so `_Infer(TMeta)` doesn't need
  /// to re-infer the solution term. `checkDeclResult` audits the
  /// solution against this type (and [localCtx]) at the declaration
  /// boundary, rejecting an ill-typed solution instead of storing it.
  final Value typeExpected;

  /// The local context at the meta's original insertion site
  /// preserved verbatim from the pre-solve [TermMetaUnsolved.localCtx].
  ///
  /// Free de-Bruijn indices in [solution] are interpreted under
  /// this context, NOT under whatever context a later call site
  /// carries. This mirrors Lean 4's discipline of attaching a local
  /// context to each metavariable declaration. Downstream scope-aware
  /// substitution reads [localCtx.level] to decide whether a caller's
  /// context supplies enough binders to admit the solution, and
  /// declines to substitute when it doesn't.
  final Ctx localCtx;

  /// True when this meta is the placeholder dictionary allocated for a
  /// deferred typeclass obligation.
  final bool typeclassPlaceholder;

  /// Creates a solved term-meta entry.
  TermMetaSolved(
    this.solution,
    this.typeExpected,
    this.localCtx, {
    super.span,
    this.typeclassPlaceholder = false,
  });

  /// True when [solution] is quoted at [localCtx.level] (open at the
  /// declaration site) rather than a closed λ-chain rooted at ambient 0.
  ///
  /// The explicit [solutionOpenAtLocalCtx] flag marks open tactic
  /// solutions even when they contain no free index. A direct solve with
  /// free indices also counts as open.
  bool get solutionRootedAtLocalCtx =>
      solutionOpenAtLocalCtx || solutionHasFreeIndices(solution);

  @override
  bool get isSolved => true;

  @override
  String toString() => 'TermMetaSolved($solution)';
}

/// An entry in the level-metavariable namespace.
sealed class LevelMetaEntry {
  /// The source span of the construct that allocated this level meta.
  final DoxaSpan? span;

  /// Base constructor.
  const LevelMetaEntry({this.span});

  /// True iff this level meta has been assigned a level.
  bool get isSolved;
}

/// An unsolved level metavariable.
final class LevelMetaUnsolved extends LevelMetaEntry {
  /// Creates an unsolved level-meta entry.
  const LevelMetaUnsolved({super.span});

  @override
  bool get isSolved => false;

  @override
  String toString() => 'LevelMetaUnsolved';
}

/// A solved level metavariable.
final class LevelMetaSolved extends LevelMetaEntry {
  /// The assigned level.
  final Level solution;

  /// Creates a solved level-meta entry.
  const LevelMetaSolved(this.solution, {super.span});

  @override
  bool get isSolved => true;

  @override
  String toString() => 'LevelMetaSolved($solution)';
}

/// The mutable metavariable context.
///
/// One instance is created per top-level typechecking session by the
/// elaborator. All [Env]s and [Ctx]es within that session share the
/// same instance by identity.
///
/// Thread-safety: the checker is single-threaded; no locking needed.
/// If Doxa ever gets a concurrent elaborator it will need to either
/// shard the context or add fine-grained locking.
final class MetaContext {
  /// The backing list. Index = meta ID. Append-only for new metas;
  /// individual entries mutate exactly once (unsolved → solved).
  final List<MetaEntry> _entries = <MetaEntry>[];

  /// Level metavariables, indexed by their own stable id.
  final List<LevelMetaEntry> _levelEntries = <LevelMetaEntry>[];

  /// The postponed-constraint store, in deterministic allocation order.
  final List<PostponedConstraint> _constraints = <PostponedConstraint>[];

  /// Next stable constraint id.
  int _nextConstraintId = 0;

  /// Monotonic counter incremented on every metavariable solve. The
  /// constraint drain loop uses it to detect progress.
  int _solveEpoch = 0;

  /// Reentrancy guard for [drainConstraints].
  bool _drainingConstraints = false;

  /// Accumulated semantic metadata for identifier references during
  /// elaboration of the current declaration.
  ///
  /// Populated by the expression elaborator when this context's
  /// [MetaContext] is installed on the [Ctx] used during elaboration.
  /// Null by default; set to a mutable list to enable collection.
  List<SemInfo>? semInfos;

  /// The ordered level-parameter names in scope for the declaration being
  /// elaborated. Reset per declaration; the elaborator resolves `Type (u)`
  /// and `.{u}` expressions against this list.
  List<String> levelParams = const <String>[];

  /// Proof-state snapshots for `by { ... }` tactic blocks, recorded by
  /// the tactic elaborator as each block finishes.
  ///
  /// Mirrors the [semInfos] collection pattern: null by default; set
  /// to a mutable list by callers of `elabDecl` that want collection
  /// (the LSP pipeline). Each entry is an immutable snapshot, so the
  /// list is append-only and survives the solve-once mutation of the
  /// entries themselves.
  List<ProofStateBlock>? proofStateSink;

  /// Span of the source expression currently being elaborated, when the
  /// elaborator is inside one. The unifier stamps postponed constraints
  /// with this origin so the declaration-boundary diagnostic points at
  /// the innermost expression that created the obligation.
  DoxaSpan? activeSpan;

  /// Creates an empty metavariable context.
  MetaContext();

  /// The number of metas allocated in this context.
  int get length => _entries.length;

  /// Allocate a fresh unsolved term-meta and return its id.
  int freshTermMeta(
    Value typeExpected,
    Ctx localCtx, {
    DoxaSpan? span,
    bool typeclassPlaceholder = false,
  }) {
    final id = _entries.length;
    _entries.add(
      TermMetaUnsolved(
        typeExpected,
        localCtx,
        span: span,
        typeclassPlaceholder: typeclassPlaceholder,
      ),
    );
    return id;
  }

  /// Look up the entry for [id]. Throws if [id] is out of range
  /// an out-of-range id at lookup time is a kernel invariant
  /// violation (TMeta(id) emitted without a corresponding entry).
  MetaEntry lookup(int id) {
    if (id < 0 || id >= _entries.length) {
      throw StateError(
        'MetaContext.lookup($id) out of range (length=${_entries.length})',
      );
    }
    return _entries[id];
  }

  /// True iff [id] has been solved.
  bool isSolved(int id) => lookup(id).isSolved;

  /// Return the solution term for [id]. Throws if unsolved.
  Term solutionOf(int id) {
    final entry = lookup(id);
    if (entry is! TermMetaSolved) {
      throw StateError(
        'MetaContext.solutionOf($id): meta is not solved (entry: $entry)',
      );
    }
    return entry.solution;
  }

  /// Solve [id] with [term]. Throws if already solved or if [id] is
  /// out of range. Enforces the solve-once invariant that makes
  /// snapshot/restore straightforward.
  ///
  /// Pass [openAtLocalCtx] when [term] is quoted at the meta's
  /// declaration-site `localCtx.level` rather than closed over that
  /// context at ambient 0. The default matches closed λ-chain solutions
  /// from the unifier and `closeTermOverCtx`.
  void solve(int id, Term term, {bool openAtLocalCtx = false}) {
    final entry = lookup(id);
    if (entry is! TermMetaUnsolved) {
      throw StateError(
        'MetaContext.solve($id): already solved (entry: $entry)',
      );
    }
    _entries[id] =
        TermMetaSolved(
            term,
            entry.typeExpected,
            entry.localCtx,
            span: entry.span,
            typeclassPlaceholder: entry.typeclassPlaceholder,
          )
          ..collapseNestedMetaSpines = entry.collapseNestedMetaSpines
          ..solutionOpenAtLocalCtx = openAtLocalCtx;
    _solveEpoch++;
    _requestConstraintDrain();
  }

  /// Solve several metavariables as one atomic commit, then retry the
  /// constraint store once. Throws before changing any entry if any id is
  /// already solved or out of range.
  void solveAll(Map<int, Term> solutions, {bool openAtLocalCtx = false}) {
    final entries = <int, TermMetaUnsolved>{};
    for (final entry in solutions.entries) {
      final current = lookup(entry.key);
      if (current is! TermMetaUnsolved) {
        throw StateError(
          'MetaContext.solveAll(${entry.key}): already solved (entry: $current)',
        );
      }
      entries[entry.key] = current;
    }
    for (final entry in solutions.entries) {
      final unsolved = entries[entry.key]!;
      _entries[entry.key] =
          TermMetaSolved(
              entry.value,
              unsolved.typeExpected,
              unsolved.localCtx,
              span: unsolved.span,
              typeclassPlaceholder: unsolved.typeclassPlaceholder,
            )
            ..collapseNestedMetaSpines = unsolved.collapseNestedMetaSpines
            ..solutionOpenAtLocalCtx = openAtLocalCtx;
    }
    _solveEpoch++;
    _requestConstraintDrain();
  }

  /// The number of level metavariables allocated in this context.
  int get levelMetaCount => _levelEntries.length;

  /// Allocate a fresh unsolved level metavariable and return its id.
  int freshLevelMeta({DoxaSpan? span}) {
    final id = _levelEntries.length;
    _levelEntries.add(LevelMetaUnsolved(span: span));
    return id;
  }

  /// Look up a level-metavariable entry by id.
  LevelMetaEntry lookupLevel(int id) {
    if (id < 0 || id >= _levelEntries.length) {
      throw StateError(
        'MetaContext.lookupLevel($id) out of range '
        '(length=${_levelEntries.length})',
      );
    }
    return _levelEntries[id];
  }

  /// True iff level metavariable [id] has been solved.
  bool isLevelSolved(int id) => lookupLevel(id).isSolved;

  /// Return the solution for a solved level metavariable.
  Level levelSolutionOf(int id) {
    final entry = lookupLevel(id);
    if (entry is! LevelMetaSolved) {
      throw StateError(
        'MetaContext.levelSolutionOf($id): level meta is not solved '
        '(entry: $entry)',
      );
    }
    return entry.solution;
  }

  /// Resolve a level through the solved metavariables of this context.
  Level resolveLevels(Level level) => resolveLevelMetas(level, (id) {
    if (id < 0 || id >= _levelEntries.length) return null;
    final entry = _levelEntries[id];
    return entry is LevelMetaSolved ? entry.solution : null;
  });

  /// Solve level metavariable [id] with [level]. Enforces solve-once.
  void solveLevel(int id, Level level) {
    final entry = lookupLevel(id);
    if (entry is! LevelMetaUnsolved) {
      throw StateError(
        'MetaContext.solveLevel($id): already solved (entry: $entry)',
      );
    }
    _levelEntries[id] = LevelMetaSolved(level, span: entry.span);
    _solveEpoch++;
    _requestConstraintDrain();
  }

  /// The solver progress counter.
  int get solveEpoch => _solveEpoch;

  /// The next constraint id that will be allocated.
  int get nextConstraintId => _nextConstraintId;

  /// True while [drainConstraints] is retrying constraints.
  bool get isDrainingConstraints => _drainingConstraints;

  /// All constraints currently in the store, in allocation order.
  List<PostponedConstraint> get constraints =>
      List<PostponedConstraint>.unmodifiable(_constraints);

  /// Allocate the next stable constraint id.
  int allocateConstraintId() => _nextConstraintId++;

  /// Add a constraint to the store and retry pending constraints.
  void addConstraint(PostponedConstraint constraint) {
    _constraints.add(constraint);
    _requestConstraintDrain();
  }

  /// Remove [constraint] from the store.
  void removeConstraint(PostponedConstraint constraint) {
    _constraints.remove(constraint);
  }

  void _requestConstraintDrain() {
    if (_drainingConstraints) return;
    drainConstraints();
  }

  /// Retry pending constraints in allocation order until a fixed point.
  ///
  /// A solved constraint is removed; a definite mismatch is marked failed;
  /// a constraint that stays pending with no metavariable progress stops
  /// the pass. Retrying a constraint can solve other metavariables, which
  /// bumps [solveEpoch] and causes another pass.
  void drainConstraints() {
    if (_drainingConstraints) return;
    _drainingConstraints = true;
    try {
      var changed = true;
      while (changed) {
        changed = false;
        final ordered = List<PostponedConstraint>.of(_constraints)
          ..sort((a, b) => a.id.compareTo(b.id));
        for (final constraint in ordered) {
          if (constraint.state != PostponedConstraintState.pending) continue;
          if (!_constraints.contains(constraint)) continue;
          final retry = constraint.retry;
          if (retry == null) continue;
          final beforeEpoch = _solveEpoch;
          final outcome = retry();
          if (outcome == ConstraintRetryOutcome.solved) {
            constraint.state = PostponedConstraintState.solved;
            _constraints.remove(constraint);
            changed = true;
          } else if (outcome == ConstraintRetryOutcome.failed) {
            constraint.state = PostponedConstraintState.failed;
            changed = true;
          } else if (_solveEpoch != beforeEpoch) {
            changed = true;
          }
        }
      }
    } finally {
      _drainingConstraints = false;
    }
  }

  @override
  String toString() {
    if (_entries.isEmpty) return 'MetaContext(empty)';
    final parts = <String>[];
    for (var i = 0; i < _entries.length; i++) {
      parts.add('?$i: ${_entries[i]}');
    }
    return 'MetaContext(${parts.join(', ')})';
  }

  /// Create a point-in-time snapshot of this context's state.
  MetaSnapshot snapshot() {
    final solved = <int, Term>{};
    final solutionOpenAtLocalCtx = <int, bool>{};
    for (var i = 0; i < _entries.length; i++) {
      final entry = _entries[i];
      if (entry is TermMetaSolved) {
        solved[i] = entry.solution;
        solutionOpenAtLocalCtx[i] = entry.solutionOpenAtLocalCtx;
      }
    }
    final solvedLevels = <int, Level>{};
    for (var i = 0; i < _levelEntries.length; i++) {
      final entry = _levelEntries[i];
      if (entry is LevelMetaSolved) solvedLevels[i] = entry.solution;
    }
    final constraintList = List<PostponedConstraint>.of(_constraints);
    final constraintStates = <int, PostponedConstraintState>{
      for (final c in _constraints) c.id: c.state,
    };
    return MetaSnapshot(
      _entries.length,
      solved,
      constraints: constraintList,
      constraintStates: constraintStates,
      nextConstraintId: _nextConstraintId,
      solveEpoch: _solveEpoch,
      levelEntriesLength: _levelEntries.length,
      solvedLevels: solvedLevels,
      solutionOpenAtLocalCtx: solutionOpenAtLocalCtx,
    );
  }

  /// Restore this context to a previous snapshot state.
  void restore(MetaSnapshot snap) {
    while (_entries.length > snap.entriesLength) {
      _entries.removeLast();
    }
    for (var i = 0; i < _entries.length; i++) {
      final wasSolved = snap.solved.containsKey(i);
      final entry = _entries[i];
      if (wasSolved && entry is! TermMetaSolved) {
        final unsolved = entry as TermMetaUnsolved;
        _entries[i] =
            TermMetaSolved(
                snap.solved[i]!,
                unsolved.typeExpected,
                unsolved.localCtx,
                span: unsolved.span,
                typeclassPlaceholder: unsolved.typeclassPlaceholder,
              )
              ..collapseNestedMetaSpines = unsolved.collapseNestedMetaSpines
              ..solutionOpenAtLocalCtx =
                  snap.solutionOpenAtLocalCtx[i] ?? false;
      } else if (!wasSolved && entry is TermMetaSolved) {
        _entries[i] =
            TermMetaUnsolved(
                entry.typeExpected,
                entry.localCtx,
                span: entry.span,
                typeclassPlaceholder: entry.typeclassPlaceholder,
              )
              ..collapseNestedMetaSpines = entry.collapseNestedMetaSpines
              ..solutionOpenAtLocalCtx = entry.solutionOpenAtLocalCtx;
      }
    }
    while (_levelEntries.length > snap.levelEntriesLength) {
      _levelEntries.removeLast();
    }
    for (var i = 0; i < _levelEntries.length; i++) {
      final wasSolved = snap.solvedLevels.containsKey(i);
      final entry = _levelEntries[i];
      if (wasSolved && entry is! LevelMetaSolved) {
        _levelEntries[i] = LevelMetaSolved(
          snap.solvedLevels[i]!,
          span: entry.span,
        );
      } else if (!wasSolved && entry is LevelMetaSolved) {
        _levelEntries[i] = LevelMetaUnsolved(span: entry.span);
      }
    }
    // Restore the constraint store: drop constraints allocated after the
    // snapshot, restore the snapshot's constraint list order, and revert
    // each constraint's lifecycle state.
    final liveById = <int, PostponedConstraint>{
      for (final c in _constraints) c.id: c,
    };
    _constraints.clear();
    for (final c in snap.constraints) {
      final live = liveById[c.id] ?? c;
      live.state =
          snap.constraintStates[c.id] ?? PostponedConstraintState.pending;
      if (live is TermPostponedConstraint) {
        live.failureGot = null;
        live.failureExpected = null;
      }
      if (live is DeferredLevelConstraint) {
        live.occursCheckMetaId = null;
      }
      if (live is DeferredTypeclassObligation) {
        live.failure = null;
        live.state = PostponedConstraintState.pending;
      }
      _constraints.add(live);
    }
    _nextConstraintId = snap.nextConstraintId;
    _solveEpoch = snap.solveEpoch;
  }
}

/// A point-in-time capture of [MetaContext] state.
///
/// Records the entries-list length, the solution term and root-ambient
/// flag for each meta that was solved, and the postponed-constraint
/// store.
final class MetaSnapshot {
  /// The length of the entries list at snapshot time.
  final int entriesLength;

  /// Meta id → solution term for each solved meta at snapshot time.
  final Map<int, Term> solved;

  /// Meta id → `solutionOpenAtLocalCtx` flag for each solved meta at
  /// snapshot time.
  ///
  /// [MetaContext.restore] reads this map when it rebuilds a solved entry
  /// from an unsolved one, so the restored root-ambient classification is
  /// the snapshot's flag rather than an intervening solve's flag.
  final Map<int, bool> solutionOpenAtLocalCtx;

  /// Constraints alive at snapshot time, in allocation order.
  final List<PostponedConstraint> constraints;

  /// Constraint id → lifecycle state at snapshot time.
  final Map<int, PostponedConstraintState> constraintStates;

  /// The next constraint id at snapshot time.
  final int nextConstraintId;

  /// The solve epoch at snapshot time.
  final int solveEpoch;

  /// The length of the level-entry list at snapshot time.
  final int levelEntriesLength;

  /// Level meta id → solution level for each solved level meta.
  final Map<int, Level> solvedLevels;

  /// Creates a snapshot.
  const MetaSnapshot(
    this.entriesLength,
    this.solved, {
    this.constraints = const <PostponedConstraint>[],
    this.constraintStates = const <int, PostponedConstraintState>{},
    this.nextConstraintId = 0,
    this.solveEpoch = 0,
    this.levelEntriesLength = 0,
    this.solvedLevels = const <int, Level>{},
    this.solutionOpenAtLocalCtx = const <int, bool>{},
  });
}

/// VMatch tier-1 variant of [inlineSolvedMetas]
/// that PRESERVES `TApp*(TMeta(id), σ)` subterms intact so
/// downstream [_substArmBody] (the scope-aware walker) can
/// interpret σ's TBound indices against the captured env instead
/// of pre-flattening them into the solution's λ-chain at a scope
/// that no longer matches the walker's actual env depth.
///
/// Why a separate function. The eager-inline variant
/// [inlineSolvedMetas] flattens `TApp*(TMeta, σ)` into
/// `TApp*(solution, σ)`, correct when the enclosing term stays
/// at the same scope, but wrong at VMatch tier-1 where the inlined
/// arm body continues to cross scope boundaries as nested VMatch
/// walks open with smaller envs. The scope-displacement shows up
/// as σ's TBound indices being reinterpreted under the wrong env.
///
/// By PRESERVING the `TApp*(TMeta, σ)` skeleton, tier-1's pass
/// leaves the scope-discipline decision to [_substArmBody]'s
/// `walkSpineArg`, which interprets each σ arg's TBound with
/// the correct threshold (walker-depth, not arm-binder-depth)
/// against the captured env.
///
/// Behavior spec:
///   * `TMeta(id)` bare (not inside a TApp chain): if solved,
///     substitute with `entry.solution`. If the solution itself
///     is another bare meta, recurse into it. This handles
///     const-approximation aux-metas, they're bare TMetas with
///     no spine, so no scope-displacement concern.
///   * `TApp*(TMeta(id), σ)`: LEAVE INTACT. Do not substitute
///     the TMeta head. Recurse into σ args structurally, σ may
///     contain its own bare TMetas or nested TMeta σ subterms,
///     which get processed on descent, but do NOT recurse into
///     `entry.solution`.
///   * All other term forms: structural recursion pass-through.
Term inlineSolvedBareMetas(Term term, MetaContext metas) {
  late final Term Function(Term) walk;
  walk = (t) {
    // Detect TApp*(TMeta, σ) at the top of this subterm. If
    // present, preserve the skeleton and recurse into σ args
    // only, DO NOT touch the TMeta head or its solution.
    final headSpine = _termHeadTMetaAndSpine(t);
    if (headSpine != null) {
      final id = headSpine.$1;
      final args = headSpine.$2;
      Term rebuilt = TMeta(id);
      for (final a in args) {
        rebuilt = TApp(rebuilt, walk(a));
      }
      return rebuilt;
    }
    return switch (t) {
      TMeta(:final id) => () {
        final entry = metas.lookup(id);
        if (entry is! TermMetaSolved) return t;
        // Bare TMeta: safe to substitute. The solution has no
        // spine at this position, so no scope-displacement.
        return walk(entry.solution);
      }(),
      TType(:final level) => TType(metas.resolveLevels(level)),
      TUnknown() || TSProp() || TProp() || TFree() || TBound() => t,
      TTop(:final name, :final levels) => TTop(
        name,
        levels: [for (final l in levels) metas.resolveLevels(l)],
      ),
      TRec(:final dataName, :final motiveSort, :final levels) => TRec(
        dataName,
        motiveSort: motiveSort == null ? null : walk(motiveSort),
        levels: [for (final l in levels) metas.resolveLevels(l)],
      ),
      TMutualRec(
        :final members,
        :final member,
        :final motiveSorts,
        :final branches,
        :final levels,
      ) =>
        TMutualRec(
          members,
          member,
          [for (final sort in motiveSorts) sort == null ? null : walk(sort)],
          branches,
          levels: [for (final l in levels) metas.resolveLevels(l)],
        ),
      TApp(:final fn, :final arg) => TApp(walk(fn), walk(arg)),
      TPi(:final domain, :final codomain, :final name, :final icit) => TPi(
        walk(domain),
        walk(codomain),
        name: name,
        icit: icit,
      ),
      TLam(:final domain, :final body, :final name, :final icit) => TLam(
        walk(domain),
        walk(body),
        name: name,
        icit: icit,
      ),
      TLet(:final domain, :final bound, :final body, :final name) => TLet(
        walk(domain),
        walk(bound),
        walk(body),
        name: name,
      ),
      TData(:final name, :final args, :final levels) => TData(
        name,
        [for (final a in args) walk(a)],
        levels: [for (final l in levels) metas.resolveLevels(l)],
      ),
      TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
        TConstr(
          dataName,
          ctorName,
          [for (final a in args) walk(a)],
          levels: [for (final l in levels) metas.resolveLevels(l)],
        ),
      TMatch(:final scrutinee, :final motive, :final cases) =>
        TMatch(walk(scrutinee), motive == null ? null : walk(motive), [
          for (final c in cases)
            TMatchCase(
              c.ctorName,
              c.nBinders,
              walk(c.body),
              c.binderNames,
              span: c.span,
            ),
        ]),
      TQuot(:final carrier, :final relation, :final sort) => TQuot(
        walk(carrier),
        walk(relation),
        walk(sort),
      ),
      TQuotMk(:final arg, :final sort) => TQuotMk(walk(arg), walk(sort)),
      TQuotLift(:final fn, :final proof) => TQuotLift(walk(fn), walk(proof)),
      TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
        walk(lhs),
        walk(rhs),
        walk(proof),
      ),
      TQuotInd(:final motive, :final proof) => TQuotInd(
        walk(motive),
        walk(proof),
      ),
      TProj(:final expr, :final fieldName) => TProj(walk(expr), fieldName),
    };
  };
  return walk(term);
}

/// Helper (shared with [inlineSolvedBareMetas]): if [t] is
/// `TApp*(TMeta(id), a1, …, an)`, return `(id, [a1, …, an])` with
/// args in leftmost-first order. Otherwise return null.
///
/// Kept local rather than shared with eval.dart's
/// `_termHeadTMetaAndSpine`: meta.dart sits below eval.dart in the
/// dependency graph and cannot import from it.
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

/// Apply a closed λ-chain [solution] to [args], returning the β-reduced
/// term or null when [solution] has fewer lambdas than arguments.
Term? _betaApplyChain(Term solution, List<Term> args) {
  var term = solution;
  for (final arg in args) {
    if (term is! TLam) return null;
    term = _betaSubstitute(term.body, arg);
  }
  return term;
}

/// Substitute [arg] for the outermost λ-bound variable of [body] and drop
/// the binder, shifting free indices as de Bruijn substitution requires.
Term _betaSubstitute(Term body, Term arg) {
  Term go(Term t, int depth) => switch (t) {
    TBound(:final index) =>
      index == depth
          ? _shiftFreeIndices(arg, depth)
          : (index > depth ? TBound(index - 1) : t),
    TType() ||
    TProp() ||
    TSProp() ||
    TUnknown() ||
    TFree() ||
    TTop() ||
    TMeta() => t,
    TApp(:final fn, :final arg) => TApp(go(fn, depth), go(arg, depth)),
    TPi(:final domain, :final codomain, :final name, :final icit) => TPi(
      go(domain, depth),
      go(codomain, depth + 1),
      name: name,
      icit: icit,
    ),
    TLam(:final domain, :final body, :final name, :final icit) => TLam(
      go(domain, depth),
      go(body, depth + 1),
      name: name,
      icit: icit,
    ),
    TLet(
      :final domain,
      :final bound,
      :final body,
      :final name,
      :final isRec,
      :final recDecreasingArg,
      :final recArity,
    ) =>
      TLet(
        go(domain, depth),
        go(bound, depth),
        go(body, depth + 1),
        name: name,
        isRec: isRec,
        recDecreasingArg: recDecreasingArg,
        recArity: recArity,
      ),
    TData(:final name, :final args, :final levels) => TData(name, [
      for (final a in args) go(a, depth),
    ], levels: levels),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [
        for (final a in args) go(a, depth),
      ], levels: levels),
    TRec(:final dataName, :final motiveSort, :final levels) => TRec(
      dataName,
      motiveSort: motiveSort == null ? null : go(motiveSort, depth),
      levels: levels,
    ),
    TMutualRec(
      :final members,
      :final member,
      :final motiveSorts,
      :final branches,
      :final levels,
    ) =>
      TMutualRec(
        members,
        member,
        [for (final s in motiveSorts) s == null ? null : go(s, depth)],
        branches,
        levels: levels,
      ),
    TMatch(:final scrutinee, :final motive, :final cases) =>
      TMatch(go(scrutinee, depth), motive == null ? null : go(motive, depth), [
        for (final c in cases)
          TMatchCase(
            c.ctorName,
            c.nBinders,
            go(c.body, depth + c.nBinders),
            c.binderNames,
            span: c.span,
          ),
      ]),
    TQuot(:final carrier, :final relation, :final sort) => TQuot(
      go(carrier, depth),
      go(relation, depth),
      go(sort, depth),
    ),
    TQuotMk(:final arg, :final sort) => TQuotMk(
      go(arg, depth),
      go(sort, depth),
    ),
    TQuotLift(:final fn, :final proof) => TQuotLift(
      go(fn, depth),
      go(proof, depth),
    ),
    TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
      go(lhs, depth),
      go(rhs, depth),
      go(proof, depth),
    ),
    TQuotInd(:final motive, :final proof) => TQuotInd(
      go(motive, depth),
      go(proof, depth),
    ),
    TProj(:final expr, :final fieldName) => TProj(go(expr, depth), fieldName),
  };
  return go(body, 0);
}

/// Walk [term], replacing every solved `TMeta(id)` with its
/// solution term. Unsolved metas stay as `TMeta(id)`.
///
/// Motivation. [MetaContext] is per-declaration: solutions live inside
/// the elaborating declaration's private context. Once that declaration
/// finishes type-checking, any subsequent declaration that reads the
/// finished decl's stored term (via [TopEnv.toCtx]'s `eval`, or by
/// re-checking against the running `topEnv`) is driving a FRESH, empty
/// [MetaContext]: any `TMeta(id)` left in the stored term resolves via
/// `eval` to a stuck `VNeutral(NMeta(id))`, breaking convertibility even
/// though the meta was solved at the original elaboration time. The
/// symptom is e.g. "expected: match ?c { ... cons (?0 ?c h) ... }"
/// compared against a semantically-equal actual type, where each `?0`
/// in the print was a solved meta that was never inlined.
///
/// Strategy. One structural pass over [term]. When we hit a
/// `TMeta(id)`:
///
///   * unsolved → leave it in place; the caller's usual unsolved-meta
///     diagnostic path will surface it.
///   * solved   → recursively inline the solution term, so chains of
///     the form "?a solved to λ.?b, ?b solved to ..." all collapse
///     to meta-free terms in one pass.
///
/// No β-reduction. Solutions produced by the unifier (`_tryUnify`)
/// are λ-chains; the surrounding `TApp` spine at each use site
/// β-reduces when the resulting term is `eval`'d next.
///
/// Correctness. Substitution preserves typing: if `Γ ⊢ M : T` and
/// `M` contains `?id` solved with a well-typed `S`, then
/// `Γ ⊢ M[?id ↦ S] : T`. The solve-well-typed invariant is
/// established in `_tryUnify` via the scope check plus the
/// per-position Pi-domain λ-wrapping of the solution.
///
/// Termination. Pattern unification's occurs check rejects any
/// solution that would mention the meta it solves. Therefore solved
/// metas form a DAG keyed on solve-order; the recursive call in the
/// `TMeta` branch below terminates in linear time in total solution
/// size.
///
/// Note: at VMatch tier-1 arm-body inlining use
/// [inlineSolvedBareMetas] instead: it preserves
/// `TApp*(TMeta, σ)` for the scope-aware `_substArmBody` walker.
/// This function is the eager-flatten variant used everywhere
/// else (declaration finalization, solve-site pre-solve zonk).
Term inlineSolvedMetas(Term term, MetaContext metas, {int outerDepth = 0}) {
  Term walk(Term t, int depth, {bool inSolution = false}) {
    Term next(Term x, int d) => walk(x, d, inSolution: inSolution);
    final headSpine = _termHeadTMetaAndSpine(t);
    if (headSpine != null) {
      final entry = metas.lookup(headSpine.$1);
      if (entry is TermMetaSolved &&
          (entry.typeclassPlaceholder ||
              (inSolution && entry.collapseNestedMetaSpines))) {
        final reduced = _betaApplyChain(entry.solution, headSpine.$2);
        if (reduced != null) {
          return walk(reduced, depth, inSolution: inSolution);
        }
      }
    }
    return switch (t) {
      TMeta(:final id) => () {
        final entry = metas.lookup(id);
        if (entry is! TermMetaSolved) return t;
        // Two stored shapes are legal. An open solution is quoted at
        // [entry.localCtx.level] (the declaration-site context). It may
        // mention that context through free indices or only through a
        // nested meta allocated at a deeper context level, so the root
        // ambient is marked at solve time and also accepts free indices.
        // A closed solution has no free indices and its own λ-chain binds
        // the local context (or the unification spine), so its root lives
        // at ambient 0. Walking each shape at its own root ambient keeps a
        // nested solution's ambient independent of the use site's.
        final open = entry.solutionRootedAtLocalCtx;
        if (!_solutionAdmissibleAtDepth(entry, depth)) return t;
        final delta = depth - entry.localCtx.level;
        final shifted =
            open && delta != 0
                ? _shiftFreeIndices(entry.solution, delta)
                : entry.solution;
        return walk(shifted, open ? entry.localCtx.level : 0, inSolution: true);
      }(),
      TType(:final level) => TType(metas.resolveLevels(level)),
      TUnknown() || TSProp() || TProp() || TFree() || TBound() => t,
      TTop(:final name, :final levels) => TTop(
        name,
        levels: [for (final l in levels) metas.resolveLevels(l)],
      ),
      TRec(:final dataName, :final motiveSort, :final levels) => TRec(
        dataName,
        motiveSort: motiveSort == null ? null : next(motiveSort, depth),
        levels: [for (final l in levels) metas.resolveLevels(l)],
      ),
      TMutualRec(
        :final members,
        :final member,
        :final motiveSorts,
        :final branches,
        :final levels,
      ) =>
        TMutualRec(
          members,
          member,
          [
            for (final sort in motiveSorts)
              sort == null ? null : next(sort, depth),
          ],
          branches,
          levels: [for (final l in levels) metas.resolveLevels(l)],
        ),
      TApp(:final fn, :final arg) => () {
        // Flat-right inlining: collect the right spine (arg chain)
        // iteratively to avoid stack overflow on deeply right-nested
        // chains like TApp(f, TApp(g, TApp(h, x))).
        final newFn = next(fn, depth);
        final rights = <Term>[];
        var cur = arg;
        while (cur is TApp && cur.fn is! TApp) {
          rights.add(cur.fn);
          cur = cur.arg;
        }
        var result = next(cur, depth);
        for (final f in rights.reversed) {
          result = TApp(next(f, depth), result);
        }
        return TApp(newFn, result);
      }(),
      TPi(:final domain, :final codomain, :final name, :final icit) => TPi(
        next(domain, depth),
        next(codomain, depth + 1),
        name: name,
        icit: icit,
      ),
      TLam(:final domain, :final body, :final name, :final icit) => TLam(
        next(domain, depth),
        next(body, depth + 1),
        name: name,
        icit: icit,
      ),
      TLet(:final domain, :final bound, :final body, :final name) => TLet(
        next(domain, depth),
        next(bound, depth),
        next(body, depth + 1),
        name: name,
      ),
      TData(:final name, :final args, :final levels) => TData(
        name,
        [for (final a in args) next(a, depth)],
        levels: [for (final l in levels) metas.resolveLevels(l)],
      ),
      TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
        TConstr(
          dataName,
          ctorName,
          [for (final a in args) next(a, depth)],
          levels: [for (final l in levels) metas.resolveLevels(l)],
        ),
      TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
        next(scrutinee, depth),
        motive == null ? null : next(motive, depth),
        [
          for (final c in cases)
            TMatchCase(
              c.ctorName,
              c.nBinders,
              next(c.body, depth + c.nBinders),
              c.binderNames,
              span: c.span,
            ),
        ],
      ),
      TQuot(:final carrier, :final relation, :final sort) => TQuot(
        next(carrier, depth),
        next(relation, depth),
        next(sort, depth),
      ),
      TQuotMk(:final arg, :final sort) => TQuotMk(
        next(arg, depth),
        next(sort, depth),
      ),
      TQuotLift(:final fn, :final proof) => TQuotLift(
        next(fn, depth),
        next(proof, depth),
      ),
      TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
        next(lhs, depth),
        next(rhs, depth),
        next(proof, depth),
      ),
      TQuotInd(:final motive, :final proof) => TQuotInd(
        next(motive, depth),
        next(proof, depth),
      ),
      TProj(:final expr, :final fieldName) => TProj(
        next(expr, depth),
        fieldName,
      ),
    };
  }

  return walk(term, outerDepth);
}

/// Whether [term] mentions any `TMeta(_)`, solved or not.
///
/// Used after [inlineSolvedMetas] to decide whether a term is meta-free:
/// once the solved entries are inlined, any remaining `TMeta` is unsolved.
/// The elaborator uses it to reject an inferred type that still depends on an
/// undetermined metavariable instead of storing the raw id, which later
/// evaluation would read as a stuck neutral under a fresh meta context.
///
/// Iterative walk via an explicit stack, so depth does not consume Dart
/// call frames (SPEC §4.5).
bool termContainsMeta(Term term) => firstMetaIdIn(term) != null;

/// The id of the first `TMeta(id)` in [term], or null when the term
/// mentions none.
///
/// Walks the term with the same fixed child order as [termContainsMeta],
/// so the result is deterministic. After [inlineSolvedMetas], the id found
/// is an unsolved metavariable; the elaborator uses its recorded span to
/// point an undetermined-declaration diagnostic at the application that
/// left it unsolved.
int? firstMetaIdIn(Term term) {
  final stack = <Term>[term];
  while (stack.isNotEmpty) {
    final cur = stack.removeLast();
    switch (cur) {
      case TMeta(:final id):
        return id;
      case TType():
      case TUnknown():
      case TProp():
      case TSProp():
      case TBound():
      case TFree():
      case TTop():
      case TRec():
      case TMutualRec():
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
  return null;
}

/// Whether [solution] has a free de Bruijn index, i.e. one not bound by a
/// binder inside the solution itself.
///
/// This classifies a stored solution's shape. An open solution's free
/// indices refer into the meta's declaration-site `localCtx`, so its root
/// lives at `localCtx.level`. A closed solution (a λ-chain over the local
/// context or over a unification spine) has none, so its root lives at
/// ambient 0. [inlineSolvedMetas] and the declaration audit both use this
/// classification to choose the ambient level of the solution root.
bool solutionHasFreeIndices(Term solution) {
  final stack = <(Term, int)>[(solution, 0)];
  while (stack.isNotEmpty) {
    final (current, depth) = stack.removeLast();
    switch (current) {
      case TBound(:final index):
        if (index >= depth) return true;
      case TType() ||
          TUnknown() ||
          TSProp() ||
          TProp() ||
          TFree() ||
          TTop() ||
          TRec() ||
          TMutualRec() ||
          TMeta():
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

/// Shift every free [TBound] in [term] by [shiftBy], preserving indices
/// bound inside the term.
///
/// Used when an open solution is substituted at a use site deeper than
/// its declaration site: a free index `i` at the declaration site becomes
/// `i + shiftBy` at the use site, where
/// `shiftBy = useSiteAmbient - localCtx.level`.
Term _shiftFreeIndices(Term term, int shiftBy) {
  if (shiftBy == 0) return term;
  Term walk(Term t, int depth) => switch (t) {
    TBound(:final index) when index >= depth => TBound(index + shiftBy),
    TBound() ||
    TType() ||
    TUnknown() ||
    TSProp() ||
    TProp() ||
    TFree() ||
    TMeta() => t,
    TTop(:final name, :final levels) => TTop(name, levels: levels),
    TRec(:final dataName, :final motiveSort, :final levels) => TRec(
      dataName,
      motiveSort: motiveSort == null ? null : walk(motiveSort, depth),
      levels: levels,
    ),
    TMutualRec(
      :final members,
      :final member,
      :final motiveSorts,
      :final branches,
      :final levels,
    ) =>
      TMutualRec(
        members,
        member,
        [
          for (final sort in motiveSorts)
            sort == null ? null : walk(sort, depth),
        ],
        branches,
        levels: levels,
      ),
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
      walk(sort, depth),
    ),
    TQuotMk(:final arg, :final sort) => TQuotMk(
      walk(arg, depth),
      walk(sort, depth),
    ),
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

/// Predicate: is [entry]'s solution usable at an occurrence whose ambient
/// context level is [ambientLevel]?
///
/// A closed solution is self-contained and usable anywhere. An open
/// solution is quoted at [TermMetaSolved.localCtx.level], so it is usable
/// only where that whole context is in scope:
/// `ambientLevel >= entry.localCtx.level`. Below that the inliner leaves
/// the meta in place rather than shifting indices negative.
bool _solutionAdmissibleAtDepth(TermMetaSolved entry, int ambientLevel) {
  if (!entry.solutionRootedAtLocalCtx) return true;
  return ambientLevel >= entry.localCtx.level;
}
