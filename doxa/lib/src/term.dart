/// The kernel term language and locally-nameless binder operations.
///
/// Doxa's kernel uses a locally-nameless representation (McBride & McKinna
/// 2004): bound variables are de Bruijn indices, free variables carry their
/// source names. This gives capture-free binder operations by construction
/// while preserving names at binder sites for display.
///
/// Two operations cross the bound/free boundary:
///
///  * [openTerm] replaces `TBound 0` in a term with a fresh free variable,
///    used when descending under a binder during type checking.
///  * [closeTerm] replaces a free variable with `TBound 0`, used when
///    constructing a binder from a source name.
///
/// The invariant [closeTerm] then [openTerm] with the same name is the
/// identity (and vice versa) is enforced by the test suite.
library;

import 'surface.dart' show DoxaSpan;

/// Binder icity, whether a Pi / Lam is explicit or implicit.
///
/// Explicit binders are supplied at the call site by the user;
/// implicit binders are supplied by the elaborator via a fresh
/// metavariable, solved by pattern unification during subsequent
/// checking. This explicit/implicit distinction on binders is the
/// standard one (Lean's binder info, elaboration-zoo's icitness).
///
/// Participation in equality: icity IS compared by `conv` and by
/// `Term`/`Value` equality. A Pi `{A: Type} -> A -> A` is a
/// different type from `(A: Type) -> A -> A`, call-site insertion
/// rules differ, and a function of one type cannot silently stand
/// in for the other.
enum Icit {
  /// A binder supplied explicitly by the caller at the application
  /// site, the default for Pi and Lambda.
  explicit,

  /// A binder the caller elides; the elaborator inserts a fresh
  /// metavariable and pattern unification solves it during checking.
  implicit,
}

/// A universe level expression.
///
/// Universe levels express the hierarchy of `Type n`. The level algebra
/// supports concrete levels, variables (declaration-scoped), successor,
/// maximum, and impredicative maximum.
///
/// This mirrors Lean 4's `level` ADT (per-declaration level variables),
/// omitting level metavariables (handled by the elaborator as fresh
/// `LLevel` assignments). See PHASE_15 docs for design rationale.
sealed class Level {
  const Level();
}

/// Concrete universe level: `Type 0`, `Type 1`, etc.
final class LLevel extends Level {
  /// The field.
  final int level;

  /// The field.
  const LLevel(this.level);

  @override
  bool operator ==(Object other) => other is LLevel && other.level == level;

  @override
  int get hashCode => Object.hash('LLevel', level);

  @override
  String toString() => 'LLevel($level)';
}

/// Level variable (declaration-scoped), by de Bruijn index into the
/// enclosing declaration's level-parameter list.
final class LVar extends Level {
  /// Index into the declaration's ordered level parameters.
  final int index;

  /// Creates a level variable.
  const LVar(this.index);

  @override
  bool operator ==(Object other) => other is LVar && other.index == index;

  @override
  int get hashCode => Object.hash('LVar', index);

  @override
  String toString() => 'LVar($index)';
}

/// A level metavariable. Opaque until the elaborator solves or finalizes it;
/// normalization orders it by [id] after all variables.
final class LMeta extends Level {
  /// The metavariable id in the enclosing [MetaContext].
  final int id;

  /// Creates a level metavariable reference.
  const LMeta(this.id);

  @override
  bool operator ==(Object other) => other is LMeta && other.id == id;

  @override
  int get hashCode => Object.hash('LMeta', id);

  @override
  String toString() => 'LMeta($id)';
}

/// Level successor: `succ(l)` for `Type l : Type (l+1)`.
final class LSucc extends Level {
  /// The field.
  final Level of;

  /// The field.
  const LSucc(this.of);

  @override
  bool operator ==(Object other) => other is LSucc && other.of == of;

  @override
  int get hashCode => Object.hash('LSucc', of);

  @override
  String toString() => 'LSucc($of)';
}

/// Maximum of two levels. Used for Pi types and inductive parameters.
final class LMax extends Level {
  /// The field.
  final Level lhs;

  /// The field.
  final Level rhs;

  /// The field.
  const LMax(this.lhs, this.rhs);

  @override
  bool operator ==(Object other) =>
      other is LMax && other.lhs == lhs && other.rhs == rhs;

  @override
  int get hashCode => Object.hash('LMax', lhs, rhs);

  @override
  String toString() => 'LMax($lhs, $rhs)';
}

/// Impredicative maximum: `imax(u, v) = 0` when `v == 0`, else `max(u, v)`.
///
/// Used so `(Type u → Prop) : Type 0` not `Type u`. In Doxa, `Prop` is
/// level 0 for Pi-sort computation.
final class LImax extends Level {
  /// The field.
  final Level lhs;

  /// The field.
  final Level rhs;

  /// The field.
  const LImax(this.lhs, this.rhs);

  @override
  bool operator ==(Object other) =>
      other is LImax && other.lhs == lhs && other.rhs == rhs;

  @override
  int get hashCode => Object.hash('LImax', lhs, rhs);

  @override
  String toString() => 'LImax($lhs, $rhs)';
}

/// A kernel term.
sealed class Term {
  /// Base constructor.
  const Term();
}

/// A universe, `Type n`, inhabited by the types at level `n`.
final class TType extends Term {
  /// The universe level.
  final Level level;

  /// Creates a universe at [level].
  const TType(this.level);

  @override
  bool operator ==(Object other) => other is TType && other.level == level;

  @override
  int get hashCode => Object.hash('TType', level);

  @override
  String toString() => 'TType($level)';
}

/// The internal unknown marker.
///
/// `TUnknown` is produced only by the elaborator: `_elabFunBlock`'s
/// pass-1 pre-bindings carry it as a stub term, and [_shimState]'s
/// local placeholders evaluate to [VUnknown]. It names the absence of
/// a type, not a type: no surface syntax produces it, and the kernel
/// accepts it only against itself.
///
/// It exists so the pre-binding and shim machinery can say "unknown"
/// explicitly instead of reusing `Type 0` as a sentinel: `Type 0` is a
/// real type, so a program that writes `Type` is indistinguishable
/// from a placeholder under the old encoding.
final class TUnknown extends Term {
  /// Creates the unknown marker.
  const TUnknown();

  @override
  bool operator ==(Object other) => other is TUnknown;

  @override
  int get hashCode => Object.hash('TUnknown', 0);

  @override
  String toString() => 'TUnknown';
}

/// The sort of propositions.
///
/// `Prop` is impredicative: a Pi whose codomain is in `Prop` is itself
/// in `Prop`, regardless of the domain's sort. `Prop` itself has type
/// `Type 1` (SPEC §8.2). Introduced in v2.
final class TProp extends Term {
  /// Creates the Prop sort.
  const TProp();

  @override
  bool operator ==(Object other) => other is TProp;

  @override
  int get hashCode => Object.hash('TProp', 0);

  @override
  String toString() => 'TProp';
}

/// The strict proof-irrelevant universe sort (Gilbert et al. 2019).
///
/// `SProp` is impredicative and strict: any two `SProp` values are
/// definitionally equal regardless of their internal structure.
/// `SProp` itself has type `Type 1`.
final class TSProp extends Term {
  /// Creates the SProp sort.
  const TSProp();

  @override
  bool operator ==(Object other) => other is TSProp;

  @override
  int get hashCode => Object.hash('TSProp', 0);

  @override
  String toString() => 'TSProp';
}

/// A bound variable, referenced by its de Bruijn index.
///
/// Index 0 is the innermost enclosing binder.
final class TBound extends Term {
  /// The de Bruijn index.
  final int index;

  /// Creates a bound-variable reference.
  const TBound(this.index);

  @override
  bool operator ==(Object other) => other is TBound && other.index == index;

  @override
  int get hashCode => Object.hash('TBound', index);

  @override
  String toString() => 'TBound($index)';
}

/// A free variable, referenced by its source name.
final class TFree extends Term {
  /// The source name.
  final String name;

  /// Creates a free-variable reference.
  const TFree(this.name);

  @override
  bool operator ==(Object other) => other is TFree && other.name == name;

  @override
  int get hashCode => Object.hash('TFree', name);

  @override
  String toString() => 'TFree($name)';
}

/// A function application `f(a)`.
final class TApp extends Term {
  /// The function being applied.
  final Term fn;

  /// The argument.
  final Term arg;

  /// Creates an application.
  const TApp(this.fn, this.arg);

  @override
  bool operator ==(Object other) =>
      other is TApp && other.fn == fn && other.arg == arg;

  @override
  int get hashCode => Object.hash('TApp', fn, arg);

  @override
  String toString() => 'TApp($fn, $arg)';
}

/// Primitive projection: `e.field` for a single-constructor record type.
final class TProj extends Term {
  /// The record expression being projected from.
  final Term expr;

  /// The field name.
  final String fieldName;

  /// The field.
  const TProj(this.expr, this.fieldName);

  @override
  bool operator ==(Object other) =>
      other is TProj && other.expr == expr && other.fieldName == fieldName;

  @override
  int get hashCode => Object.hash('TProj', expr, fieldName);

  @override
  String toString() => 'TProj($expr, $fieldName)';
}

/// A lambda abstraction `(x: domain) => body`.
///
/// The body uses `TBound(0)` to reference the bound variable. The
/// optional [name] is a diagnostic hint carrying the user's source name
/// for the bound variable, it does not participate in equality,
/// conversion, or any semantic judgment (SPEC §3.2).
final class TLam extends Term {
  /// The annotated domain type.
  final Term domain;

  /// The body. References to the bound variable use [TBound] with index 0.
  final Term body;

  /// Optional source name for the bound variable (diagnostic hint only).
  final String? name;

  /// Explicit vs. implicit binder. Default [Icit.explicit].
  /// Participates in equality, an implicit-domain lambda is a
  /// distinct kernel term from an explicit-domain one.
  final Icit icit;

  /// Creates a lambda. Pass [name] to preserve the source identifier for
  /// pretty-printing; leave null for synthesized binders. Pass
  /// [icit] = [Icit.implicit] for an implicit-binder lambda (matches
  /// a `{A: _}` surface binder).
  const TLam(this.domain, this.body, {this.name, this.icit = Icit.explicit});

  @override
  bool operator ==(Object other) =>
      other is TLam &&
      other.domain == domain &&
      other.body == body &&
      other.icit == icit;

  @override
  int get hashCode => Object.hash('TLam', domain, body, icit);

  @override
  String toString() {
    final prefix = icit == Icit.implicit ? 'TLam{imp}' : 'TLam';
    return name == null
        ? '$prefix($domain, $body)'
        : '$prefix[$name]($domain, $body)';
  }
}

/// A local let-binding `let x: domain = bound in body` (v2).
///
/// [domain] is the bound variable's type. [bound] is the expression
/// the name refers to. [body] uses `TBound(0)` for the let-bound
/// variable. The optional [name] is a diagnostic hint.
///
/// Evaluation inlines the let by extending the environment with the
/// evaluated bound expression and evaluating the body in the extended
/// environment. No `VLet` value exists: after eval, lets leave no
/// trace. Quoting therefore loses the let structure (normal forms
/// are post-reduction), which is acceptable since lets are about
/// sharing during checking, not about preserving source shape.
final class TLet extends Term {
  /// The annotated type of the bound variable.
  final Term domain;

  /// The expression the bound name refers to.
  final Term bound;

  /// The body. Uses `TBound(0)` to refer to the let-bound variable.
  final Term body;

  /// Optional source name for the bound variable (diagnostic hint only).
  final String? name;

  /// When true, this is a recursive `let rec` binding. The evaluator wraps
  /// the bound value in a [VFun] guard before extending the env.
  final bool isRec;

  /// For recursive bindings, the de-Bruijn position of the decreasing arg.
  final int? recDecreasingArg;

  /// For recursive bindings, the total parameter count.
  final int? recArity;

  /// Creates a let-binding.
  const TLet(
    this.domain,
    this.bound,
    this.body, {
    this.name,
    this.isRec = false,
    this.recDecreasingArg,
    this.recArity,
  });

  @override
  bool operator ==(Object other) =>
      other is TLet &&
      other.domain == domain &&
      other.bound == bound &&
      other.body == body &&
      other.isRec == isRec;

  @override
  int get hashCode => Object.hash('TLet', domain, bound, body, isRec);

  @override
  String toString() {
    final base =
        name == null
            ? 'TLet($domain, $bound, $body)'
            : 'TLet[$name]($domain, $bound, $body)';
    if (isRec) return '$base[rec]';
    return base;
  }
}

/// An inductive type reference: `Nat`, `List A`, `Vec A (succ n)`.
///
/// [name] identifies the inductive declaration in the enclosing
/// [TopEnv] registry. [args] is the positional list of parameters
/// followed by indices. For a type with no params or indices
/// ([Nat]), [args] is empty.
///
/// TData is a canonical type value: two TData references with the
/// same name and structurally-equal args are convertible. It does
/// not reduce (inductive types are canonical).
final class TData extends Term {
  /// The inductive type's name (registry key).
  final String name;

  /// Parameters and indices, positionally (params first, then indices).
  final List<Term> args;

  /// Level arguments instantiated at the use site, in the inductive's
  /// declared level-parameter order.
  final List<Level> levels;

  /// Creates a data type reference.
  const TData(this.name, this.args, {this.levels = const <Level>[]});

  @override
  bool operator ==(Object other) {
    if (other is! TData ||
        other.name != name ||
        other.args.length != args.length ||
        other.levels.length != levels.length) {
      return false;
    }
    for (var i = 0; i < args.length; i++) {
      if (args[i] != other.args[i]) return false;
    }
    for (var i = 0; i < levels.length; i++) {
      if (levels[i] != other.levels[i]) return false;
    }
    return true;
  }

  @override
  int get hashCode =>
      Object.hash('TData', name, Object.hashAll(args), Object.hashAll(levels));

  @override
  String toString() =>
      args.isEmpty && levels.isEmpty
          ? 'TData($name)'
          : 'TData($name, $args${levels.isEmpty ? '' : ', $levels'})';
}

/// The recursor for an inductive type.
///
/// `TRec(dataName)` is the kernel term that evaluates to the recursor
/// value [VRec] for the inductive type named [dataName]. It appears
/// only as the RHS of the mechanically-generated `T.rec` top-level
/// binding, never in user-written code. This narrow role is the
/// difference between Doxa and systems like Coq that expose recursors
/// at the kernel-term level for user use: Doxa's users work through
/// `T.rec` as a top-level name, not through a syntactic primitive.
///
/// At eval time, `TRec(name)` looks up the [DataDecl] in the env's
/// registry and yields `VRec(dataDecl, spine: [])`. Each subsequent
/// application extends the spine; when the spine is saturated with
/// a canonical [VConstr] at the scrutinee position, ι-reduction fires
/// (see [apply] in `eval.dart`).
///
/// The mutual-block counterpart is [TMutualRec]; the per-member path
/// (this class) is unchanged by it.
final class TRec extends Term {
  /// The inductive type's name.
  final String dataName;

  /// Optional motive-sort override (the multi-recursor bridge).
  ///
  /// The default-sort recursor (`null` here) binds as `T.rec` with
  /// motive target = data's declared sort. For Prop-sorted
  /// singletons (SPEC §8.2 singleton-elim), the elab site also auto-
  /// emits a *large-elimination* variant bound as `T.rect` with
  /// motive target = `Type 0`, represented here as `TRec(name,
  /// motiveSort: TType(0))`. Equality and reduction are name-only;
  /// the sort discriminator affects only the synthesized type the
  /// kernel exposes via `infer(TRec)`.
  ///
  /// Full universe polymorphism would collapse this pair into a single
  /// sort-polymorphic recursor; absent that, multiple bindings per
  /// inductive is the Coq-historical approach.
  final Term? motiveSort;

  /// Level arguments instantiated at the use site, in the inductive's
  /// declared level-parameter order.
  final List<Level> levels;

  /// Creates a recursor reference for the inductive type named [dataName].
  const TRec(this.dataName, {this.motiveSort, this.levels = const <Level>[]});

  @override
  bool operator ==(Object other) {
    if (other is! TRec ||
        other.dataName != dataName ||
        other.motiveSort != motiveSort ||
        other.levels.length != levels.length) {
      return false;
    }
    for (var i = 0; i < levels.length; i++) {
      if (levels[i] != other.levels[i]) return false;
    }
    return true;
  }

  @override
  int get hashCode =>
      Object.hash('TRec', dataName, motiveSort, Object.hashAll(levels));

  @override
  String toString() =>
      motiveSort == null && levels.isEmpty
          ? 'TRec($dataName)'
          : 'TRec($dataName, motiveSort: $motiveSort, levels: $levels)';
}

/// The combined recursor for a mutual `data ... and data ...` block.
///
/// `TMutualRec(members, member, motiveSorts, branches)` is the kernel
/// term that evaluates to [VMutualRec] for the block whose members are
/// [members]. It is the block counterpart of [TRec]: the per-member
/// recursor takes one motive and the methods of one member, while the
/// block head takes one motive per member and one method per
/// constructor of every member, so a method receives an induction
/// hypothesis for a sibling-typed argument.
///
/// [members] is the block declaration order. [member] is the
/// eliminated member and must appear in [members]. [branches] lists
/// every constructor of every member in block order, so a global
/// constructor index selects the method at spine position
/// `members.length + index`. [motiveSorts] is parallel to [members];
/// a null entry uses that member's declared sort, mirroring [TRec]'s
/// [motiveSort].
///
/// At eval time the term resolves each member's [DataDecl] through the
/// env's registry and yields `VMutualRec(block, memberIndex,
/// motiveSorts, spine: [])`. Applications extend the spine; a
/// saturated head over a canonical constructor ι-reduces (see
/// `apply` in `eval.dart`).
final class TMutualRec extends Term {
  /// Block member names in declaration order.
  final List<String> members;

  /// The eliminated member, one of [members].
  final String member;

  /// Motive-sort override per member, parallel to [members].
  /// Null means the member's declared sort.
  final List<Term?> motiveSorts;

  /// Constructor names across the block in declaration order.
  final List<String> branches;

  /// Level arguments for the concatenated block level-parameter list.
  final List<Level> levels;

  /// Creates a block recursor reference.
  const TMutualRec(
    this.members,
    this.member,
    this.motiveSorts,
    this.branches, {
    this.levels = const <Level>[],
  });

  @override
  bool operator ==(Object other) {
    if (other is! TMutualRec) return false;
    if (other.member != member) return false;
    if (other.members.length != members.length) return false;
    for (var i = 0; i < members.length; i++) {
      if (other.members[i] != members[i]) return false;
    }
    if (other.motiveSorts.length != motiveSorts.length) return false;
    for (var i = 0; i < motiveSorts.length; i++) {
      if (other.motiveSorts[i] != motiveSorts[i]) return false;
    }
    if (other.branches.length != branches.length) return false;
    for (var i = 0; i < branches.length; i++) {
      if (other.branches[i] != branches[i]) return false;
    }
    if (other.levels.length != levels.length) return false;
    for (var i = 0; i < levels.length; i++) {
      if (other.levels[i] != levels[i]) return false;
    }
    return true;
  }

  @override
  int get hashCode => Object.hash(
    'TMutualRec',
    Object.hashAll(members),
    member,
    Object.hashAll(motiveSorts),
    Object.hashAll(branches),
    Object.hashAll(levels),
  );

  @override
  String toString() => 'TMutualRec(${members.join('/')}, $member)';
}

/// A reference to a top-level binding by name.
///
/// Every reference from within a declaration's body to another top-
/// level binding (a `val`, `type`, `fun`, or auto-emitted `T.rec`)
/// uses this term form, never a de-Bruijn-indexed [TBound] into a
/// mutable bindings list. At eval time the kernel looks up [name] in
/// the enclosing [Env]'s top-binding map to retrieve the value.
///
/// This is the standard CIC discipline (Coq's `Const`, Lean's
/// `Expr.const`, Agda's `QName`). Top-level names are globally
/// scoped; de Bruijn is reserved for local binders only. The split
/// has three properties:
///
///   1. **Env-length independence.** The length of the enclosing
///      [TopEnv.bindings] list changes as declarations are processed,
///      but a [TTop(name)] term's meaning doesn't drift with it.
///      This avoids a class of mutual-block bugs (the "mixed block"
///      case) where members pre-registered with body TBound indices
///      could silently misalign with a later-constructed context.
///   2. **No scratch env.** Sibling references within a mutual block
///      resolve naturally via [TTop(name)], no pre-registration
///      plumbing needed at elab time.
///   3. **Meta-variable friendly.** Metavariables split cleanly along
///      the same axis: global metas scope to names, local metas to de
///      Bruijn levels. Unifying top-level refs with de Bruijn
///      would have forced that split to be retrofitted.
///
/// Distinct from [TRec]: [TRec] is an eliminator whose application
/// triggers ι-reduction against canonical constructors; [TTop] is a
/// pure definition lookup that simply unfolds to its registered
/// value. Merging them would pollute ι-reduction semantics.
final class TTop extends Term {
  /// The top-level binding's name.
  final String name;

  /// Level arguments instantiated at the use site, in the binding's
  /// declared level-parameter order.
  final List<Level> levels;

  /// Creates a top-level reference.
  const TTop(this.name, {this.levels = const <Level>[]});

  @override
  bool operator ==(Object other) {
    if (other is! TTop || other.name != name) return false;
    if (other.levels.length != levels.length) return false;
    for (var i = 0; i < levels.length; i++) {
      if (levels[i] != other.levels[i]) return false;
    }
    return true;
  }

  @override
  int get hashCode => Object.hash('TTop', name, Object.hashAll(levels));

  @override
  String toString() => levels.isEmpty ? 'TTop($name)' : 'TTop($name, $levels)';
}

/// A metavariable placeholder, referenced by integer id.
///
/// Metavariables are introduced by the elaborator at positions where
/// the user elided an argument (implicit args, omitted type annotations,
/// inferred motives). Each `TMeta(id)` refers to an entry in the
/// elaborator's [MetaContext]; when the entry is later solved, the
/// meta transparently unfolds to its solution during evaluation.
///
/// Design:
///
///   * Meta ids are integers, no name, no source span directly on
///     the Term. Source context lives in the MetaContext entry and
///     flows to user-facing diagnostics through there.
///   * Args are never carried on the Term itself; a meta applied to
///     arguments elaborates to `TApp(TApp(TMeta(id), arg1), arg2)`,
///     keeping the kernel's application machinery uniform over metas
///     and regular functions.
///   * The corresponding Neutral shape is [NMeta] (not an `NStuck`
///     around a `VMeta`), a first-class `Neutral` subclass so
///     exhaustive switches dispatch by type rather than by an inner
///     tag.
///
/// Where elaboration-zoo distinguishes a bare meta from an "inserted"
/// meta carrying its bound-variable spine, Doxa represents the spine
/// with ordinary `TApp` because the driver already normalises
/// applications.
final class TMeta extends Term {
  /// The metavariable's id. Refers to an entry in the enclosing
  /// [MetaContext].
  final int id;

  /// Creates a metavariable reference.
  const TMeta(this.id);

  @override
  bool operator ==(Object other) => other is TMeta && other.id == id;

  @override
  int get hashCode => Object.hash('TMeta', id);

  @override
  String toString() => 'TMeta($id)';
}

/// An inductive type constructor: `zero`, `succ n`, `cons x xs`.
///
/// [dataName] identifies which inductive the constructor belongs to.
/// [ctorName] identifies which constructor. [args] is the positional
/// arg list: first the data type's own parameters (so `cons`'s args
/// are `[A, head, tail]` for `List A`), then the constructor's own
/// arguments.
final class TConstr extends Term {
  /// The parent inductive type's name.
  final String dataName;

  /// The constructor's name.
  final String ctorName;

  /// Positional args: data params first, then constructor-specific args.
  final List<Term> args;

  /// Level arguments inherited from the enclosing inductive's level list.
  final List<Level> levels;

  /// Creates a constructor reference.
  const TConstr(
    this.dataName,
    this.ctorName,
    this.args, {
    this.levels = const <Level>[],
  });

  @override
  bool operator ==(Object other) {
    if (other is! TConstr ||
        other.dataName != dataName ||
        other.ctorName != ctorName ||
        other.args.length != args.length ||
        other.levels.length != levels.length) {
      return false;
    }
    for (var i = 0; i < args.length; i++) {
      if (args[i] != other.args[i]) return false;
    }
    for (var i = 0; i < levels.length; i++) {
      if (levels[i] != other.levels[i]) return false;
    }
    return true;
  }

  @override
  int get hashCode => Object.hash(
    'TConstr',
    dataName,
    ctorName,
    Object.hashAll(args),
    Object.hashAll(levels),
  );

  @override
  String toString() =>
      args.isEmpty && levels.isEmpty
          ? 'TConstr($dataName.$ctorName)'
          : 'TConstr($dataName.$ctorName, $args'
              '${levels.isEmpty ? '' : ', $levels'})';
}

/// A dependent function type `(x: domain) -> codomain`.
///
/// The codomain uses `TBound(0)` to reference the bound variable. A
/// non-dependent arrow `A -> B` is the special case where the codomain
/// does not mention `TBound(0)`. The optional [name] is a diagnostic
/// hint for the bound variable; it does not participate in equality or
/// any semantic judgment (SPEC §3.2).
final class TPi extends Term {
  /// The domain type.
  final Term domain;

  /// The codomain. References to the bound variable use [TBound] with index 0.
  final Term codomain;

  /// Optional source name for the bound variable (diagnostic hint only).
  final String? name;

  /// Explicit vs. implicit binder. Default [Icit.explicit].
  /// An implicit-Pi `{A: Type} -> A -> A` is a DIFFERENT type from
  /// the explicit `(A: Type) -> A -> A` because call-site insertion
  /// rules differ; conv therefore compares icity.
  final Icit icit;

  /// Creates a Pi-type. Pass [name] for dependent Pi with a named binder;
  /// leave null for non-dependent arrows or synthesized binders. Pass
  /// [icit] = [Icit.implicit] for an implicit-binder Pi.
  const TPi(this.domain, this.codomain, {this.name, this.icit = Icit.explicit});

  @override
  bool operator ==(Object other) =>
      other is TPi &&
      other.domain == domain &&
      other.codomain == codomain &&
      other.icit == icit;

  @override
  int get hashCode => Object.hash('TPi', domain, codomain, icit);

  @override
  String toString() {
    final prefix = icit == Icit.implicit ? 'TPi{imp}' : 'TPi';
    return name == null
        ? '$prefix($domain, $codomain)'
        : '$prefix[$name]($domain, $codomain)';
  }
}

/// A single arm of a [TMatch], a constructor case or a wildcard.
///
/// [ctorName] is the constructor's name, or empty string `""` for a
/// wildcard arm. [nBinders] is the number of de Bruijn slots the arm's
/// body opens over; a wildcard has `nBinders == 0` (the scrutinee
/// value itself is not bound, the user uses `case _` when they
/// don't need to refer to the value). For a ctor arm, `nBinders`
/// equals the number of the ctor's non-param arguments (elaborator
/// enforces this against the registry).
///
/// [body] uses `TBound(nBinders - 1 - i)` to reach the `i`-th pattern
/// binder (left-to-right in source order), matching the existing
/// Closure-over-args convention (innermost-first in the env).
/// [binderNames] carries the source names as diagnostic hints, same
/// discipline as [TLam.name] / [TPi.name].
///
/// [span] carries the arm's source region so check-time diagnostics
/// (e.g. a ctor-doesn't-match-scrutinee error) can point at the
/// specific arm. Synthetic for arms not produced from source.
final class TMatchCase {
  /// The constructor name, or empty string `""` for a wildcard.
  final String ctorName;

  /// The number of pattern binders opened by [body]. Equals
  /// `binderNames.length`.
  final int nBinders;

  /// The arm's right-hand side, opening over [nBinders] binders.
  final Term body;

  /// Diagnostic-only source names for the pattern binders. `"_"` is
  /// preserved literally. Same length as [nBinders].
  final List<String?> binderNames;

  /// The arm's source span (covers `case ... => body`). Synthetic
  /// for arms built outside of surface elaboration.
  final DoxaSpan span;

  /// Creates a match arm.
  const TMatchCase(
    this.ctorName,
    this.nBinders,
    this.body,
    this.binderNames, {
    this.span = DoxaSpan.synthetic,
  });

  /// True iff this is a wildcard arm (`case _`).
  bool get isWildcard => ctorName.isEmpty;

  @override
  bool operator ==(Object other) {
    if (other is! TMatchCase ||
        other.ctorName != ctorName ||
        other.nBinders != nBinders ||
        other.body != body) {
      return false;
    }
    // binderNames and span are diagnostic hints; they do not
    // participate in equality or conversion.
    return true;
  }

  @override
  int get hashCode => Object.hash('TMatchCase', ctorName, nBinders, body);

  @override
  String toString() =>
      isWildcard
          ? 'TMatchCase(_, $body)'
          : 'TMatchCase($ctorName^$nBinders, $body)';
}

/// A pattern-match expression.
///
/// Kernel primitive (SPEC §8.5), not desugared to [TRec]. Carries:
///
///   * [scrutinee]: the expression being matched.
///   * [motive]: the return-type family, or **null** if the user
///                   omitted the `returning` clause and the checker
///                   should synthesize the constant motive from the
///                   expected type. When non-null: a `Type`-valued
///                   function of the scrutinee (and its indices, for
///                   indexed families); the type of each arm's body
///                   is obtained by applying the motive to the ctor's
///                   indices + reconstructed value.
///   * [cases]: the arms in source order. ι-reduction
///                   dispatches on a canonical [VConstr] scrutinee by
///                   walking [cases] left-to-right and firing the
///                   first match (exact ctor name or wildcard).
///
/// Invariants maintained by the elaborator:
///   * Every ctor of the scrutinee's data type is covered by exactly
///     one non-wildcard arm, OR a single wildcard arm is present.
///   * Each arm's [TMatchCase.nBinders] matches the ctor's arg count
///     (zero for wildcard).
///   * No two non-wildcard arms share a ctor name.
///
/// Why [motive] is nullable rather than a sentinel term: a null is
/// syntactically distinct from any valid term, so the checker cannot
/// accidentally skip verification of a user-written motive. A
/// sentinel term (e.g. `TType(0)`) would silently match a user who
/// literally wrote `returning Type`, which is a real soundness hole.
///
/// No user-facing surface form uses [TMatch] directly, it is produced
/// only by elaborating [SMatchKind].
final class TMatch extends Term {
  /// The scrutinee expression.
  final Term scrutinee;

  /// The motive, a `Type`-valued function of the scrutinee, or null
  /// if the user did not supply an explicit `returning` clause (in
  /// which case the checker synthesizes the constant motive from the
  /// expected type). See class docstring.
  final Term? motive;

  /// The arms in source order.
  final List<TMatchCase> cases;

  /// Creates a match term.
  const TMatch(this.scrutinee, this.motive, this.cases);

  @override
  bool operator ==(Object other) {
    if (other is! TMatch ||
        other.scrutinee != scrutinee ||
        other.motive != motive ||
        other.cases.length != cases.length) {
      return false;
    }
    for (var i = 0; i < cases.length; i++) {
      if (cases[i] != other.cases[i]) return false;
    }
    return true;
  }

  @override
  int get hashCode =>
      Object.hash('TMatch', scrutinee, motive, Object.hashAll(cases));

  @override
  String toString() => 'TMatch($scrutinee, $motive, $cases)';
}

/// Quotient type formation: `Quot(A, R)` where A is the carrier and
/// R: A → A → Prop is the equivalence relation.
///
/// [sort] is the quotient's stored sort, `TType(level)`, `TProp`, or
/// `TSProp`, matching the sort of the carrier type.
final class TQuot extends Term {
  /// The field.
  final Term carrier;

  /// The field.
  final Term relation;

  /// The stored sort: `TType(level)`, `TProp`, or `TSProp`.
  final Term sort;

  /// The field.
  const TQuot(this.carrier, this.relation, this.sort);

  @override
  bool operator ==(Object other) =>
      other is TQuot &&
      other.carrier == carrier &&
      other.relation == relation &&
      other.sort == sort;

  @override
  int get hashCode => Object.hash('TQuot', carrier, relation, sort);

  @override
  String toString() => 'TQuot($carrier, $relation, $sort)';
}

/// Inject an element into a quotient: `Quot.mk(a)`.
///
/// Checked against an expected `Quot A R`, with `a : A`. Infer mode has no
/// rule because the carrier and the relation cannot be recovered from the
/// argument, so [infer] raises `QuotMkInInferMode`.
final class TQuotMk extends Term {
  /// The injected element.
  final Term arg;

  /// The stored quotient sort: `TType(level)`, `TProp`, or `TSProp`.
  final Term sort;

  /// Creates a quotient injection.
  const TQuotMk(this.arg, this.sort);

  @override
  bool operator ==(Object other) =>
      other is TQuotMk && other.arg == arg && other.sort == sort;

  @override
  int get hashCode => Object.hash('TQuotMk', arg, sort);

  @override
  String toString() => 'TQuotMk($arg, $sort)';
}

/// Eliminate from a quotient: `Quot.lift(f, proof)`.
///
/// `f : A -> B` and `proof : (x y : A) -> R x y -> Eq B (f x) (f y)`. The
/// term denotes the induced map `Quot A R -> B`; ordinary application
/// supplies the quotient element. Its type is recovered in check mode from
/// an expected `Quot A R -> B`, so [infer] raises `QuotLiftInInferMode`.
///
/// Reduction: applied to `Quot.mk(a)` the term computes to `f a`. The
/// compatibility proof is checked at the term's type and never consulted by
/// evaluation.
final class TQuotLift extends Term {
  /// The function on the carrier.
  final Term fn;

  /// The compatibility proof.
  final Term proof;

  /// Creates a quotient elimination.
  const TQuotLift(this.fn, this.proof);

  @override
  bool operator ==(Object other) =>
      other is TQuotLift && other.fn == fn && other.proof == proof;

  @override
  int get hashCode => Object.hash('TQuotLift', fn, proof);

  @override
  String toString() => 'TQuotLift($fn, $proof)';
}

/// The quotient soundness proof: `Quot.sound(h)`.
///
/// Checked against an expected `Eq (Quot A R) (Quot.mk a) (Quot.mk b)` with
/// `h : R a b`. The equation is propositional; it is not a definitional
/// equality between `Quot.mk a` and `Quot.mk b`. Infer mode has no rule
/// because the two elements come from the expected equality, so [infer]
/// raises `QuotSoundInInferMode`.
final class TQuotSound extends Term {
  /// The left injection.
  final Term lhs;

  /// The right injection.
  final Term rhs;

  /// The proof that the relation holds.
  final Term proof;

  /// Creates a quotient soundness proof.
  const TQuotSound(this.lhs, this.rhs, this.proof);

  @override
  bool operator ==(Object other) =>
      other is TQuotSound &&
      other.lhs == lhs &&
      other.rhs == rhs &&
      other.proof == proof;

  @override
  int get hashCode => Object.hash('TQuotSound', lhs, rhs, proof);

  @override
  String toString() => 'TQuotSound($lhs, $rhs, $proof)';
}

/// The propositional quotient eliminator: `Quot.ind(P, h)`.
///
/// `P : (q : Quot A R) -> Prop` is the motive and
/// `h : (a : A) -> P (Quot.mk a)` is the proof on the injections. The term
/// denotes `(q : Quot A R) -> P q`, so ordinary application supplies the
/// quotient element. Its type is recovered in check mode from the expected
/// function type, so [infer] raises `QuotIndInInferMode`.
///
/// Reduction: applied to `Quot.mk(a)` the term computes to `h a`; applied to
/// anything else it stays stuck with this term as the neutral head.
final class TQuotInd extends Term {
  /// The motive `(q : Quot A R) -> Prop`.
  final Term motive;

  /// The proof on the injections, `(a : A) -> P (Quot.mk a)`.
  final Term proof;

  /// Creates a quotient eliminator.
  const TQuotInd(this.motive, this.proof);

  @override
  bool operator ==(Object other) =>
      other is TQuotInd && other.motive == motive && other.proof == proof;

  @override
  int get hashCode => Object.hash('TQuotInd', motive, proof);

  @override
  String toString() => 'TQuotInd($motive, $proof)';
}

// ---------------------------------------------------------------------------
// Locally-nameless binder operations.
// ---------------------------------------------------------------------------

/// Open the outermost binder of [term] by replacing `TBound(0)` with a
/// free variable named [name], decrementing deeper bound indices.
///
/// Use this when descending under a binder during checking: the body of
/// a lambda or Pi has its `TBound(0)` references rewritten to `TFree(name)`
/// so the checker can place `(name, domain)` in the context.
Term openTerm(Term term, String name) => _openAt(term, 0, name);

/// Close a term under a new binder by replacing the free variable named
/// [name] with `TBound(0)`, incrementing deeper bound indices to make
/// room for the new binder.
///
/// Use this when building a [TLam] or [TPi] from a source name that was
/// previously free in the body.
Term closeTerm(Term term, String name) => _closeAt(term, 0, name);

Term _openAt(Term term, int depth, String name) => switch (term) {
  TType() => term,
  TUnknown() => term,
  TProp() => term,
  TSProp() => term,
  TFree() => term,
  TMeta() => term,
  TBound(:final index) when index == depth => TFree(name),
  TBound(:final index) when index > depth => TBound(index - 1),
  TBound() => term,
  TApp(:final fn, :final arg) => TApp(
    _openAt(fn, depth, name),
    _openAt(arg, depth, name),
  ),
  TLam(:final domain, :final body, name: final n, :final icit) => TLam(
    _openAt(domain, depth, name),
    _openAt(body, depth + 1, name),
    name: n,
    icit: icit,
  ),
  TPi(:final domain, :final codomain, name: final n, :final icit) => TPi(
    _openAt(domain, depth, name),
    _openAt(codomain, depth + 1, name),
    name: n,
    icit: icit,
  ),
  TLet(:final domain, :final bound, :final body, name: final n) => TLet(
    _openAt(domain, depth, name),
    _openAt(bound, depth, name),
    _openAt(body, depth + 1, name),
    name: n,
  ),
  TData(name: final dn, :final args, :final levels) => TData(dn, [
    for (final a in args) _openAt(a, depth, name),
  ], levels: levels),
  TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
    TConstr(dataName, ctorName, [
      for (final a in args) _openAt(a, depth, name),
    ], levels: levels),
  TProj(:final expr, :final fieldName) => TProj(
    _openAt(expr, depth, name),
    fieldName,
  ),
  TRec() => term,
  TMutualRec() => term,
  TTop() => term,
  TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
    _openAt(scrutinee, depth, name),
    motive == null ? null : _openAt(motive, depth, name),
    [
      for (final c in cases)
        TMatchCase(
          c.ctorName,
          c.nBinders,
          _openAt(c.body, depth + c.nBinders, name),
          c.binderNames,
          span: c.span,
        ),
    ],
  ),
  TQuot(:final carrier, :final relation, :final sort) => TQuot(
    _openAt(carrier, depth, name),
    _openAt(relation, depth, name),
    sort,
  ),
  TQuotMk(:final arg, :final sort) => TQuotMk(_openAt(arg, depth, name), sort),
  TQuotLift(:final fn, :final proof) => TQuotLift(
    _openAt(fn, depth, name),
    _openAt(proof, depth, name),
  ),
  TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
    _openAt(lhs, depth, name),
    _openAt(rhs, depth, name),
    _openAt(proof, depth, name),
  ),
  TQuotInd(:final motive, :final proof) => TQuotInd(
    _openAt(motive, depth, name),
    _openAt(proof, depth, name),
  ),
};

/// Whether [term] mentions its innermost enclosing binder, after
/// accounting for the binders [term] itself introduces.
///
/// `(x: A) -> x` mentions it; `(x: A) -> A` does not. The quotient
/// elimination uses this to require a non-dependent result type: `lift`
/// returns a `B` fixed in advance, so a codomain that reads the quotient
/// element would be a dependent elimination the slice does not provide.
///
/// Iterative walk via an explicit stack, so depth does not consume Dart
/// call frames (SPEC §4.5).
bool mentionsEnclosingBinder(Term term) {
  final stack = <(Term, int)>[(term, 0)];
  while (stack.isNotEmpty) {
    final (current, depth) = stack.removeLast();
    switch (current) {
      case TBound(:final index):
        if (index == depth) return true;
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

Term _closeAt(Term term, int depth, String name) => switch (term) {
  TType() => term,
  TUnknown() => term,
  TProp() => term,
  TSProp() => term,
  TMeta() => term,
  TFree(name: final n) when n == name => TBound(depth),
  TFree() => term,
  TBound(:final index) when index >= depth => TBound(index + 1),
  TBound() => term,
  TApp(:final fn, :final arg) => TApp(
    _closeAt(fn, depth, name),
    _closeAt(arg, depth, name),
  ),
  TLam(:final domain, :final body, name: final n, :final icit) => TLam(
    _closeAt(domain, depth, name),
    _closeAt(body, depth + 1, name),
    name: n,
    icit: icit,
  ),
  TPi(:final domain, :final codomain, name: final n, :final icit) => TPi(
    _closeAt(domain, depth, name),
    _closeAt(codomain, depth + 1, name),
    name: n,
    icit: icit,
  ),
  TLet(:final domain, :final bound, :final body, name: final n) => TLet(
    _closeAt(domain, depth, name),
    _closeAt(bound, depth, name),
    _closeAt(body, depth + 1, name),
    name: n,
  ),
  TData(name: final dn, :final args, :final levels) => TData(dn, [
    for (final a in args) _closeAt(a, depth, name),
  ], levels: levels),
  TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
    TConstr(dataName, ctorName, [
      for (final a in args) _closeAt(a, depth, name),
    ], levels: levels),
  TProj(:final expr, :final fieldName) => TProj(
    _closeAt(expr, depth, name),
    fieldName,
  ),
  TRec() => term,
  TMutualRec() => term,
  TTop() => term,
  TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
    _closeAt(scrutinee, depth, name),
    motive == null ? null : _closeAt(motive, depth, name),
    [
      for (final c in cases)
        TMatchCase(
          c.ctorName,
          c.nBinders,
          _closeAt(c.body, depth + c.nBinders, name),
          c.binderNames,
          span: c.span,
        ),
    ],
  ),
  TQuot(:final carrier, :final relation, :final sort) => TQuot(
    _closeAt(carrier, depth, name),
    _closeAt(relation, depth, name),
    sort,
  ),
  TQuotMk(:final arg, :final sort) => TQuotMk(_closeAt(arg, depth, name), sort),
  TQuotLift(:final fn, :final proof) => TQuotLift(
    _closeAt(fn, depth, name),
    _closeAt(proof, depth, name),
  ),
  TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
    _closeAt(lhs, depth, name),
    _closeAt(rhs, depth, name),
    _closeAt(proof, depth, name),
  ),
  TQuotInd(:final motive, :final proof) => TQuotInd(
    _closeAt(motive, depth, name),
    _closeAt(proof, depth, name),
  ),
};
