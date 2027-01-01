/// Values and evaluation for the independent checker.
library;

import 'diagnostic.dart';
import 'env.dart';
import 'term.dart';
export 'level.dart';

/// A core value.
sealed class Value {
  /// Base constructor.
  const Value();
}

/// `Type n`.
final class VType extends Value {
  /// The level.
  final Level level;

  /// Creates a universe value.
  const VType(this.level);
}

/// `Prop`.
final class VProp extends Value {
  /// Creates a proposition sort.
  const VProp();
}

/// `SProp`.
final class VSProp extends Value {
  /// Creates a strict proposition sort.
  const VSProp();
}

/// The internal unknown sort marker.
final class VUnknown extends Value {
  /// Creates the unknown marker.
  const VUnknown();
}

/// The internal type of a proof whose proposition is not reconstructed by
/// the irrelevance classifier.
///
/// The value-level counterpart of the kernel's `VProofType`: classifier
/// sentinel for a `VQuotSound` proof of a `Prop`-sorted equality.
final class VProofType extends Value {
  /// Creates the proof-type sentinel.
  const VProofType();
}

/// Quotient formation `Quot A R` with its stored sort value.
final class VQuot extends Value {
  /// The carrier type.
  final Value carrier;

  /// The relation `A -> A -> Prop`.
  final Value relation;

  /// The stored sort: `VType(level)`, `VProp`, or `VSProp`.
  final Value sort;

  /// Creates a quotient type value.
  const VQuot(this.carrier, this.relation, this.sort);
}

/// A quotient injection `Quot.mk a` with its stored sort value.
final class VQuotMk extends Value {
  /// The injected element.
  final Value arg;

  /// The stored quotient sort.
  final Value sort;

  /// Creates a quotient injection value.
  const VQuotMk(this.arg, this.sort);
}

/// The induced map `Quot.lift f h`, waiting for a quotient argument.
final class VQuotLift extends Value {
  /// The function on the carrier.
  final Value fn;

  /// The compatibility proof.
  final Value proof;

  /// Creates a quotient lift value.
  const VQuotLift(this.fn, this.proof);
}

/// A quotient soundness proof `Quot.sound h`.
final class VQuotSound extends Value {
  /// The left carrier element.
  final Value lhs;

  /// The right carrier element.
  final Value rhs;

  /// The relation witness.
  final Value proof;

  /// Creates a quotient soundness proof value.
  const VQuotSound(this.lhs, this.rhs, this.proof);
}

/// The propositional quotient eliminator `Quot.ind P h`, waiting for a
/// quotient argument.
final class VQuotInd extends Value {
  /// The motive `(q : Quot A R) -> Prop`.
  final Value motive;

  /// The injection proof `(a : A) -> P (mk a)`.
  final Value proof;

  /// Creates a quotient eliminator value.
  const VQuotInd(this.motive, this.proof);
}

/// A neutral head.
sealed class Neutral {
  /// Base constructor.
  const Neutral();
}

/// A local variable.
final class NVar extends Neutral {
  /// The de Bruijn level.
  final int level;

  /// Creates a local variable.
  const NVar(this.level);
}

/// A global declaration.
final class NTop extends Neutral {
  /// The declaration id.
  final String name;

  /// Level arguments instantiated at the reference.
  final List<Level> levels;

  /// Creates a global reference.
  const NTop(this.name, {this.levels = const <Level>[]});
}

/// A stuck projection.
final class NProj extends Neutral {
  /// The record expression.
  final Value expr;

  /// The field name.
  final String field;

  /// Creates a stuck projection.
  const NProj(this.expr, this.field);
}

/// A stuck derived eliminator.
final class NRec extends Neutral {
  /// The inductive id.
  final String dataName;

  /// The motive-sort override.
  final Term? motiveSort;

  /// The branch set.
  final List<String> branches;

  /// Level arguments instantiated at the reference.
  final List<Level> levels;

  /// Creates a stuck eliminator head.
  const NRec(
    this.dataName,
    this.motiveSort,
    this.branches, {
    this.levels = const <Level>[],
  });
}

/// A stuck combined mutual-block eliminator.
final class NMutualRec extends Neutral {
  /// The block member ids in declaration order.
  final List<String> members;

  /// The eliminated member id.
  final String member;

  /// The motive-sort overrides, parallel to [members].
  final List<Term?> motiveSorts;

  /// The branch set.
  final List<String> branches;

  /// Level arguments for the concatenated block list.
  final List<Level> levels;

  /// Creates a stuck block eliminator head.
  const NMutualRec(
    this.members,
    this.member,
    this.motiveSorts,
    this.branches, {
    this.levels = const <Level>[],
  });
}

/// A stuck quotient lift head.
final class NQuotLift extends Neutral {
  /// The function on the carrier.
  final Value fn;

  /// The compatibility proof.
  final Value proof;

  /// Creates a stuck lift head.
  const NQuotLift(this.fn, this.proof);
}

/// A stuck propositional quotient eliminator head.
final class NQuotInd extends Neutral {
  /// The motive.
  final Value motive;

  /// The injection proof.
  final Value proof;

  /// Creates a stuck eliminator head.
  const NQuotInd(this.motive, this.proof);
}

/// A neutral value applied to a spine.
final class VNeutral extends Value {
  /// The head.
  final Neutral head;

  /// The spine.
  final List<Value> args;

  /// Creates a neutral value.
  const VNeutral(this.head, this.args);
}

/// A lambda value.
final class VLam extends Value {
  /// The domain.
  final Value domain;

  /// The body closure.
  final Closure body;

  /// Whether the binder is implicit.
  final bool implicit;

  /// Creates a lambda value.
  const VLam(this.domain, this.body, {this.implicit = false});
}

/// A Pi value.
final class VPi extends Value {
  /// The domain.
  final Value domain;

  /// The codomain closure.
  final Closure codomain;

  /// Whether the binder is implicit.
  final bool implicit;

  /// Creates a Pi value.
  const VPi(this.domain, this.codomain, {this.implicit = false});
}

/// A data type application.
final class VData extends Value {
  /// The inductive id.
  final String name;

  /// Parameters followed by indices.
  final List<Value> args;

  /// Level arguments instantiated at the reference.
  final List<Level> levels;

  /// Creates a data value.
  const VData(this.name, this.args, {this.levels = const <Level>[]});
}

/// A constructor application.
final class VConstr extends Value {
  /// The inductive id.
  final String dataName;

  /// The constructor name.
  final String ctorName;

  /// Parameters followed by constructor arguments.
  final List<Value> args;

  /// Level arguments inherited from the enclosing inductive.
  final List<Level> levels;

  /// Creates a constructor value.
  const VConstr(
    this.dataName,
    this.ctorName,
    this.args, {
    this.levels = const <Level>[],
  });
}

/// A constructor field whose declared type is `Prop` or `SProp` sorted.
///
/// The field is a proof, so its term is not evaluated when the constructor
/// value is built. The term and environment are kept so a quote that needs
/// the field can evaluate it later. Conversion skips the field by proof
/// irrelevance, so the normal checking path never forces it. `Prop` uses
/// definitional proof irrelevance and `SProp` uses strict irrelevance; both
/// make any two field proofs equal. A function-typed proof field is forced
/// when it is applied, because a proof of a Pi type is still a function.
final class VProof extends Value {
  /// The declared type of the field.
  final Value type;

  /// The field term.
  final Term term;

  /// The environment captured at the constructor site.
  final Env env;

  /// Creates an unevaluated proof field.
  const VProof(this.type, this.term, this.env);
}

/// The sort of a constructor field's declared type.
enum ProofSort {
  /// Not a proof type.
  none,

  /// A `Prop`-sorted proof type.
  prop,

  /// An `SProp`-sorted proof type.
  sprop,
}

/// Classifies [type] for the constructor-argument proof mask.
///
/// The result follows the same `whnf` walk as conversion. [level] is the
/// current context level, used for the fresh variable that opens a `Pi`
/// codomain. A data type whose sort is `Prop` or `SProp` is a proof type; the
/// `Prop` sort itself is not, while the `SProp` sort is kept for sort
/// inference.
ProofSort proofSortOf(Globals globals, int level, Value type) {
  final head = whnf(type);
  return switch (head) {
    VProp() || VType() || VUnknown() => ProofSort.none,
    VProofType() => ProofSort.prop,
    VSProp() => ProofSort.sprop,
    VQuot(:final sort) => switch (whnf(sort)) {
      VProp() => ProofSort.prop,
      VSProp() => ProofSort.sprop,
      _ => ProofSort.none,
    },
    VData(:final name) => switch (globals.data[name]?.sort) {
      TProp() => ProofSort.prop,
      TSProp() => ProofSort.sprop,
      _ => ProofSort.none,
    },
    VPi(:final codomain) => proofSortOf(
      globals,
      level,
      codomain.apply(VNeutral(NVar(level), const <Value>[])),
    ),
    _ => ProofSort.none,
  };
}

/// A stuck recursive definition.
final class VFun extends Value {
  /// The definition.
  final TopDef def;

  /// The applied spine.
  final List<Value> spine;

  /// Level arguments instantiated at the reference.
  final List<Level> levels;

  /// Creates a stuck recursive value.
  const VFun(this.def, this.spine, {this.levels = const <Level>[]});
}

/// One evaluated match arm.
final class VMatchArm {
  /// The constructor name, or null for a wildcard.
  final String? ctorName;

  /// The number of pattern binders.
  final int nBinders;

  /// The arm body.
  final Term body;

  /// The captured arm environment.
  final Env env;

  /// Creates an evaluated arm.
  const VMatchArm(this.ctorName, this.nBinders, this.body, this.env);
}

/// A match value.
final class VMatch extends Value {
  /// The scrutinee.
  final Value scrutinee;

  /// The arms.
  final List<VMatchArm> cases;

  /// The context level at which the match was created.
  final int level;

  /// Arguments applied to the match while it is stuck.
  ///
  /// A stuck match is a function when its arm bodies have a function type.
  /// The arguments are recorded in application order and applied to the branch
  /// result, in the same order, when the match reduces.
  final List<Value> spine;

  /// Creates a match value.
  const VMatch(
    this.scrutinee,
    this.cases, {
    this.level = 0,
    this.spine = const <Value>[],
  });
}

/// Shifts every local variable level in [value] by [delta].
///
/// Used when two values created under adjacent contexts are compared at a
/// common level. Lambda and Pi closures keep their captured environments;
/// the scrutinees and arm environments that reach stuck-match comparison are
/// the values that need the adjustment.
Value shiftLevels(Value value, int delta) {
  if (delta == 0) return value;
  return switch (value) {
    VType() || VProp() || VSProp() || VUnknown() || VProofType() => value,
    VNeutral(:final head, :final args) => VNeutral(_shiftHead(head, delta), [
      for (final arg in args) shiftLevels(arg, delta),
    ]),
    VData(:final name, :final args, :final levels) => VData(name, [
      for (final arg in args) shiftLevels(arg, delta),
    ], levels: levels),
    VConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      VConstr(dataName, ctorName, [
        for (final arg in args) shiftLevels(arg, delta),
      ], levels: levels),
    VProof(:final type, :final term, :final env) => VProof(
      shiftLevels(type, delta),
      term,
      shiftEnv(env, delta),
    ),
    VFun(:final def, :final spine, :final levels) => VFun(def, [
      for (final arg in spine) shiftLevels(arg, delta),
    ], levels: levels),
    VMatch(:final scrutinee, :final cases, :final level, :final spine) =>
      VMatch(
        shiftLevels(scrutinee, delta),
        [
          for (final arm in cases)
            VMatchArm(
              arm.ctorName,
              arm.nBinders,
              arm.body,
              shiftEnv(arm.env, delta),
            ),
        ],
        level: level + delta,
        spine: [for (final arg in spine) shiftLevels(arg, delta)],
      ),
    VLam(:final domain, :final body, :final implicit) => VLam(
      shiftLevels(domain, delta),
      body,
      implicit: implicit,
    ),
    VPi(:final domain, :final codomain, :final implicit) => VPi(
      shiftLevels(domain, delta),
      codomain,
      implicit: implicit,
    ),
    VQuot(:final carrier, :final relation, :final sort) => VQuot(
      shiftLevels(carrier, delta),
      shiftLevels(relation, delta),
      shiftLevels(sort, delta),
    ),
    VQuotMk(:final arg, :final sort) => VQuotMk(
      shiftLevels(arg, delta),
      shiftLevels(sort, delta),
    ),
    VQuotLift(:final fn, :final proof) => VQuotLift(
      shiftLevels(fn, delta),
      shiftLevels(proof, delta),
    ),
    VQuotSound(:final lhs, :final rhs, :final proof) => VQuotSound(
      shiftLevels(lhs, delta),
      shiftLevels(rhs, delta),
      shiftLevels(proof, delta),
    ),
    VQuotInd(:final motive, :final proof) => VQuotInd(
      shiftLevels(motive, delta),
      shiftLevels(proof, delta),
    ),
  };
}

Neutral _shiftHead(Neutral head, int delta) => switch (head) {
  NVar(:final level) => NVar(level + delta),
  NTop() || NRec() || NMutualRec() => head,
  NProj(:final expr, :final field) => NProj(shiftLevels(expr, delta), field),
  NQuotLift(:final fn, :final proof) => NQuotLift(
    shiftLevels(fn, delta),
    shiftLevels(proof, delta),
  ),
  NQuotInd(:final motive, :final proof) => NQuotInd(
    shiftLevels(motive, delta),
    shiftLevels(proof, delta),
  ),
};

/// Shifts every local level in [env] by [delta].
Env shiftEnv(Env env, int delta) => Env([
  for (final value in env.locals) shiftLevels(value, delta),
], env.globals);

/// Prepends placeholders to [env] until it holds [level] locals.
///
/// De Bruijn lookup counts from the innermost entry, so prepending leaves
/// every existing entry at the same index; a body created under the smaller
/// environment never reaches the placeholders.
Env padEnvToLevel(Env env, int level) {
  final missing = level - env.locals.length;
  if (missing <= 0) return env;
  return Env([
    for (var i = 0; i < missing; i++) VNeutral(NVar(i), const <Value>[]),
    ...env.locals,
  ], env.globals);
}

/// Re-bases [value] at context level [level] without evaluating its terms.
///
/// Values are absolute, so neutrals, constructors, data, and sorts keep their
/// levels. A closure or match arm captured under a smaller environment is
/// prepended with placeholders until it sits at [level]. Every match is
/// recorded at [level], the construction context size of the re-based value.
Value reliftValue(Value value, int level) => switch (value) {
  VType() || VProp() || VSProp() || VUnknown() || VProofType() => value,
  VNeutral(:final head, :final args) => VNeutral(_reliftHead(head, level), [
    for (final arg in args) reliftValue(arg, level),
  ]),
  VData(:final name, :final args, :final levels) => VData(name, [
    for (final arg in args) reliftValue(arg, level),
  ], levels: levels),
  VConstr(:final dataName, :final ctorName, :final args, :final levels) =>
    VConstr(dataName, ctorName, [
      for (final arg in args) reliftValue(arg, level),
    ], levels: levels),
  VProof(:final type, :final term, :final env) => VProof(
    reliftValue(type, level),
    term,
    padEnvToLevel(env, level),
  ),
  VFun(:final def, :final spine, :final levels) => VFun(def, [
    for (final arg in spine) reliftValue(arg, level),
  ], levels: levels),
  VLam(:final domain, :final body, :final implicit) => VLam(
    reliftValue(domain, level),
    _reliftClosure(body, level),
    implicit: implicit,
  ),
  VPi(:final domain, :final codomain, :final implicit) => VPi(
    reliftValue(domain, level),
    _reliftClosure(codomain, level),
    implicit: implicit,
  ),
  VMatch(:final scrutinee, :final cases, :final spine) => VMatch(
    reliftValue(scrutinee, level),
    [
      for (final arm in cases)
        VMatchArm(
          arm.ctorName,
          arm.nBinders,
          arm.body,
          padEnvToLevel(arm.env, level),
        ),
    ],
    level: level,
    spine: [for (final arg in spine) reliftValue(arg, level)],
  ),
  VQuot(:final carrier, :final relation, :final sort) => VQuot(
    reliftValue(carrier, level),
    reliftValue(relation, level),
    reliftValue(sort, level),
  ),
  VQuotMk(:final arg, :final sort) => VQuotMk(
    reliftValue(arg, level),
    reliftValue(sort, level),
  ),
  VQuotLift(:final fn, :final proof) => VQuotLift(
    reliftValue(fn, level),
    reliftValue(proof, level),
  ),
  VQuotSound(:final lhs, :final rhs, :final proof) => VQuotSound(
    reliftValue(lhs, level),
    reliftValue(rhs, level),
    reliftValue(proof, level),
  ),
  VQuotInd(:final motive, :final proof) => VQuotInd(
    reliftValue(motive, level),
    reliftValue(proof, level),
  ),
};

Neutral _reliftHead(Neutral head, int level) => switch (head) {
  NVar() || NTop() || NRec() || NMutualRec() => head,
  NProj(:final expr, :final field) => NProj(reliftValue(expr, level), field),
  NQuotLift(:final fn, :final proof) => NQuotLift(
    reliftValue(fn, level),
    reliftValue(proof, level),
  ),
  NQuotInd(:final motive, :final proof) => NQuotInd(
    reliftValue(motive, level),
    reliftValue(proof, level),
  ),
};

Closure _reliftClosure(Closure closure, int level) => switch (closure) {
  TermClosure(:final body, :final env) => TermClosure(
    body,
    padEnvToLevel(env, level),
  ),
  // A function closure captures its values directly; it has no environment
  // and no de Bruijn indices to re-base.
  _ => closure,
};

/// A closure from a core term and environment.
abstract class Closure {
  /// Applies the closure.
  Value apply(Value arg);
}

/// A closure over a term.
final class TermClosure extends Closure {
  /// The body.
  final Term body;

  /// The captured environment.
  final Env env;

  /// Creates a term closure.
  TermClosure(this.body, this.env);

  @override
  Value apply(Value arg) => eval(body, env.extend(arg));
}

/// A closure over a Dart function.
final class FnClosure extends Closure {
  /// The function.
  final Value Function(Value) fn;

  /// Creates a function closure.
  FnClosure(this.fn);

  @override
  Value apply(Value arg) => fn(arg);
}

/// A local evaluation environment.
final class Env {
  /// Local values, innermost last.
  final List<Value> locals;

  /// The global environment.
  final Globals globals;

  /// Creates an environment.
  const Env(this.locals, this.globals);

  /// Looks up a de Bruijn index.
  Value lookup(int index) {
    final position = locals.length - 1 - index;
    if (position < 0 || position >= locals.length) {
      throw CheckerError(
        'UnboundVariable',
        'CORE 2.1',
        'de Bruijn index $index is outside the environment of '
            '${locals.length} locals',
      );
    }
    return locals[position];
  }

  /// Extends the environment with one binder.
  Env extend(Value value) => Env([...locals, value], globals);
}

/// The global declaration environment.
final class Globals {
  /// Definitions by id.
  final Map<String, TopDef> defs;

  /// Inductives by id.
  final Map<String, DataDecl> data;

  /// Constructors by inductive id and constructor name.
  final Map<String, Map<String, CtorDecl>> ctors;

  /// Groups by id.
  final Map<String, Group> groups;

  /// The mutual blocks in the artifact, each a member-id list in
  /// declaration order. Empty when the artifact has no mutual data.
  final List<List<String>> blocks;

  /// Definitions by their bare declaration name.
  late final Map<String, TopDef> defsByBareName = {
    for (final def in defs.values)
      def.id.substring(def.id.lastIndexOf('/') + 1): def,
  };

  final Map<String, Value> _cache = {};

  /// Creates a global environment.
  Globals({
    required this.defs,
    required this.data,
    required this.ctors,
    required this.groups,
    this.blocks = const <List<String>>[],
  });

  /// The recorded block whose member ids equal [members], or null.
  List<String>? blockFor(List<String> members) {
    for (final block in blocks) {
      if (block.length != members.length) continue;
      var same = true;
      for (var i = 0; i < block.length; i++) {
        if (block[i] != members[i]) {
          same = false;
          break;
        }
      }
      if (same) return block;
    }
    return null;
  }

  /// Looks up a constructor.
  CtorDecl? ctor(String dataName, String ctorName) =>
      ctors[dataName]?[ctorName];

  /// Evaluates a global reference instantiated with [levels].
  Value evalTop(String id, [List<Level> levels = const <Level>[]]) {
    final def = defs[id];
    if (def == null) {
      throw CheckerError(
        'UnknownDeclaration',
        'CORE 2.1',
        'no declaration "$id" in the global environment',
      );
    }
    if (def.levelParamCount != levels.length) {
      throw CheckerError(
        'LevelInstantiationArity',
        'CORE 3',
        'declaration "$id" expects ${def.levelParamCount} level arguments, '
            'got ${levels.length}',
      );
    }
    if (def.opaque) return VNeutral(NTop(id, levels: levels), const <Value>[]);
    if (def.recursive) return VFun(def, const <Value>[], levels: levels);
    final key =
        levels.isEmpty ? id : '$id<${levels.map(prettyLevel).join(',')}>';
    final cached = _cache[key];
    if (cached != null) return cached;
    final value = eval(
      levels.isEmpty ? def.body : substituteLevelParams(def.body, levels),
      Env(const <Value>[], this),
    );
    _cache[key] = value;
    return value;
  }
}

/// Evaluates a term.
Value eval(Term term, Env env) => switch (term) {
  TType(:final level) => VType(level),
  TProp() => const VProp(),
  TSProp() => const VSProp(),
  TBound(:final index) => env.lookup(index),
  TTop(:final name, :final levels) => env.globals.evalTop(name, levels),
  TApp(:final fn, :final arg) => _evalApp(fn, arg, env),
  TLam(:final domain, :final body, :final implicit) => VLam(
    eval(domain, env),
    TermClosure(body, env),
    implicit: implicit,
  ),
  TPi(:final domain, :final codomain, :final implicit) => VPi(
    eval(domain, env),
    TermClosure(codomain, env),
    implicit: implicit,
  ),
  TData(:final name, :final args, :final levels) => VData(name, [
    for (final arg in args) eval(arg, env),
  ], levels: levels),
  TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
    _evalConstr(dataName, ctorName, args, env, levels),
  TRec(:final dataName, :final motiveSort, :final branches, :final levels) =>
    VNeutral(
      NRec(dataName, motiveSort, branches, levels: levels),
      const <Value>[],
    ),
  TMutualRec(
    :final members,
    :final member,
    :final motiveSorts,
    :final branches,
    :final levels,
  ) =>
    VNeutral(
      NMutualRec(members, member, motiveSorts, branches, levels: levels),
      const <Value>[],
    ),
  TMatch(:final scrutinee, :final cases) => _forceMatch(
    VMatch(eval(scrutinee, env), [
      for (final arm in cases)
        VMatchArm(arm.ctorName, arm.nBinders, arm.body, env),
    ], level: env.locals.length),
  ),
  TProj(:final expr, :final field) => VNeutral(
    NProj(eval(expr, env), field),
    const <Value>[],
  ),
  TQuot(:final carrier, :final relation, :final sort) => VQuot(
    eval(carrier, env),
    eval(relation, env),
    eval(sort, env),
  ),
  TQuotMk(:final arg, :final sort) => VQuotMk(eval(arg, env), eval(sort, env)),
  TQuotLift(:final fn, :final proof) => VQuotLift(
    eval(fn, env),
    eval(proof, env),
  ),
  TQuotSound(:final lhs, :final rhs, :final proof) => VQuotSound(
    eval(lhs, env),
    eval(rhs, env),
    eval(proof, env),
  ),
  TQuotInd(:final motive, :final proof) => VQuotInd(
    eval(motive, env),
    eval(proof, env),
  ),
};

VConstr _evalConstr(
  String dataName,
  String ctorName,
  List<Term> args,
  Env env,
  List<Level> levels,
) {
  final values = <Value>[];
  for (var i = 0; i < args.length; i++) {
    final proofType = _ctorProofType(
      env.globals,
      dataName,
      ctorName,
      i,
      values,
      levels,
    );
    values.add(
      proofType == null ? eval(args[i], env) : VProof(proofType, args[i], env),
    );
  }
  return VConstr(dataName, ctorName, values, levels: levels);
}

/// The declared type of constructor argument [index] when that type is
/// `Prop` or `SProp` sorted, or null for an ordinary field.
Value? _ctorProofType(
  Globals globals,
  String dataName,
  String ctorName,
  int index,
  List<Value> values,
  List<Level> levels,
) {
  final data = globals.data[dataName];
  final ctor = globals.ctor(dataName, ctorName);
  if (data == null || ctor == null) return null;
  final p = data.paramCount;
  if (index < p) return null;
  final j = index - p;
  if (j >= ctor.args.length) return null;
  final argEnv = Env([
    ...values.sublist(0, p),
    ...values.sublist(p, index),
  ], globals);
  final type = eval(
    levels.isEmpty
        ? ctor.args[j].type
        : substituteLevelParams(ctor.args[j].type, levels),
    argEnv,
  );
  // A Prop- or SProp-sorted field is a proof. Keep it as a VProof so the term
  // is not evaluated; conversion skips the field by irrelevance.
  final sort = proofSortOf(globals, argEnv.locals.length, type);
  return sort == ProofSort.prop || sort == ProofSort.sprop ? type : null;
}

/// The application whose evaluation is in progress, for diagnostics.
///
/// The term is stored and formatted only when an error needs it. The
/// previous eager `prettyTerm` ran once per application, which is quadratic
/// on a deep left-nested `TApp` chain.
Term? _evalOriginTerm;

String _evalOriginDescription() =>
    _evalOriginTerm == null ? '(unknown)' : prettyTerm(_evalOriginTerm!);

Value _evalApp(Term fn, Term arg, Env env) {
  // Flatten the left spine. A left-nested `TApp` chain is the common shape
  // for a long application, and recursing through `eval(fn)` consumes one
  // Dart stack frame per argument. Evaluating the head once and applying
  // the arguments in source order produces the same value without the deep
  // stack. The arguments are evaluated left to right, before each apply, so
  // the order matches the recursive form.
  var args = <Term>[arg];
  var head = fn;
  while (head is TApp) {
    args.add(head.arg);
    head = head.fn;
  }
  args = args.reversed.toList(growable: false);

  var function = eval(head, env);
  var prefix = head;
  for (final next in args) {
    final argument = eval(next, env);
    final application = TApp(prefix, next);
    final previous = _evalOriginTerm;
    _evalOriginTerm = application;
    try {
      function = apply(function, argument);
    } on CheckerError catch (error) {
      if (error.kind == 'NotAFunction') {
        throw CheckerError(
          error.kind,
          error.rule,
          '${error.message}; origin ${prettyTerm(application)}',
          declaration: error.declaration,
          left: application,
        );
      }
      rethrow;
    } finally {
      _evalOriginTerm = previous;
    }
    prefix = application;
  }
  return function;
}

/// A deterministic description of a value's shape for diagnostics.
String describeValue(Value value) => switch (value) {
  VType(:final level) => 'VType($level)',
  VProp() => 'VProp',
  VSProp() => 'VSProp',
  VUnknown() => 'VUnknown',
  VProofType() => 'VProofType',
  VNeutral(:final head, :final args) =>
    'VNeutral(${_describeHead(head)}, ${args.length} args)',
  VLam() => 'VLam',
  VPi() => 'VPi',
  VData(:final name) => 'VData($name)',
  VConstr(:final dataName, :final ctorName, :final args) =>
    'VConstr($dataName.$ctorName, ${args.length} args)',
  VProof() => 'VProof',
  VFun(:final def, :final spine) => 'VFun(${def.id}, ${spine.length} args)',
  VMatch(:final level, :final spine) =>
    'VMatch(level $level, ${spine.length} args)',
  VQuot() => 'VQuot',
  VQuotMk() => 'VQuotMk',
  VQuotLift() => 'VQuotLift',
  VQuotSound() => 'VQuotSound',
  VQuotInd() => 'VQuotInd',
};

String _describeHead(Neutral head) => switch (head) {
  NVar(:final level) => 'NVar($level)',
  NTop(:final name) => 'NTop($name)',
  NProj(:final field) => 'NProj($field)',
  NRec(:final dataName, :final branches) =>
    'NRec($dataName, [${branches.join(',')}])',
  NMutualRec(:final member, :final branches) =>
    'NMutualRec($member, [${branches.join(',')}])',
  NQuotLift() => 'NQuotLift',
  NQuotInd() => 'NQuotInd',
};

/// Applies a value to an argument.
Value apply(Value fn, Value arg) {
  final head = whnf(fn);
  return switch (head) {
    VLam(:final body) => body.apply(arg),
    VFun(:final def, :final spine, :final levels) => _applyFun(def, [
      ...spine,
      arg,
    ], levels),
    VMatch(:final scrutinee, :final cases, :final level, :final spine) =>
      VMatch(scrutinee, cases, level: level, spine: [...spine, arg]),
    VNeutral(:final head, :final args) => switch (head) {
      NRec(
        :final dataName,
        :final motiveSort,
        :final branches,
        :final levels,
      ) =>
        _forceRec(NRec(dataName, motiveSort, branches, levels: levels), [
          ...args,
          arg,
        ]),
      NMutualRec(
        :final members,
        :final member,
        :final motiveSorts,
        :final branches,
        :final levels,
      ) =>
        _forceMutualRec(
          NMutualRec(members, member, motiveSorts, branches, levels: levels),
          [...args, arg],
        ),
      _ => VNeutral(head, [...args, arg]),
    },
    VQuotLift(:final fn, :final proof) =>
      arg is VQuotMk
          ? apply(fn, arg.arg)
          : VNeutral(NQuotLift(fn, proof), <Value>[arg]),
    VQuotInd(:final motive, :final proof) =>
      arg is VQuotMk
          ? apply(proof, arg.arg)
          : VNeutral(NQuotInd(motive, proof), <Value>[arg]),
    VProof(:final term, :final env) => apply(eval(term, env), arg),
    _ =>
      throw CheckerError(
        'NotAFunction',
        'CORE 8.2',
        'the value in function position is not a function: '
            '${describeValue(head)}; origin ${_evalOriginDescription()}',
      ),
  };
}

/// Reduces a value to weak head normal form.
Value whnf(Value value) => switch (value) {
  VFun(:final def, :final spine, :final levels) => _forceFun(
    def,
    spine,
    levels,
  ),
  VNeutral(:final head, :final args) => switch (head) {
    NRec(:final dataName, :final motiveSort, :final branches, :final levels) =>
      _forceRec(NRec(dataName, motiveSort, branches, levels: levels), args),
    NMutualRec(
      :final members,
      :final member,
      :final motiveSorts,
      :final branches,
      :final levels,
    ) =>
      _forceMutualRec(
        NMutualRec(members, member, motiveSorts, branches, levels: levels),
        args,
      ),
    NProj(:final expr, :final field) => _forceProj(expr, field, args),
    _ => value,
  },
  VMatch(:final scrutinee, :final cases, :final level, :final spine) =>
    _forceMatch(VMatch(scrutinee, cases, level: level, spine: spine)),
  _ => value,
};

/// The conversion level of the reduction in progress, or null outside
/// conversion.
int? _reductionLevel;

/// Resolves a neutral through an in-scope branch equation.
///
/// The checker installs one when it pushes a branch equation; the store stays
/// in the checker so this library never imports it. The second argument is the
/// conversion level, so an equation introduced in a deeper scope is not used.
typedef BranchEquationResolver = VConstr? Function(Value neutral, int level);

BranchEquationResolver? _branchEquationResolver;

/// Installs the resolver iota uses to fire a stuck match on a neutral.
void setBranchEquationResolver(BranchEquationResolver? resolver) {
  _branchEquationResolver = resolver;
}

/// Reduces [value] to weak head normal form at conversion level [level].
///
/// A stuck match, eliminator, or recursive definition whose scrutinee or
/// decreasing argument is a neutral reduces when an in-scope branch equation
/// identifies that neutral with a constructor. Reduction outside conversion
/// has no level; it leaves the same forms stuck.
Value whnfAt(Value value, int level) {
  final previous = _reductionLevel;
  _reductionLevel = level;
  try {
    return whnf(value);
  } finally {
    _reductionLevel = previous;
  }
}

/// The constructor an active equation identifies with [scrutinee], if any.
///
/// Only a neutral scrutinee is resolved, and only an equation with a
/// constructor on the other side qualifies. An equation between two neutrals
/// never fires.
VConstr? _resolution(Value scrutinee) {
  final resolver = _branchEquationResolver;
  final level = _reductionLevel;
  if (resolver == null || level == null || scrutinee is! VNeutral) return null;
  return resolver(scrutinee, level);
}

Value _forceMatch(VMatch value) {
  final original = whnf(value.scrutinee);
  final scrutinee = _resolution(original) ?? original;
  if (scrutinee is VConstr) {
    final data = _activeGlobals.data[scrutinee.dataName];
    if (data == null) {
      throw CheckerError(
        'UnknownInductive',
        'CORE 8.3',
        'no inductive "${scrutinee.dataName}" for a match',
      );
    }
    final specArgs = scrutinee.args.sublist(data.paramCount);
    VMatchArm? explicit;
    VMatchArm? wildcard;
    for (final arm in value.cases) {
      if (arm.ctorName == null) {
        wildcard ??= arm;
      } else if (arm.ctorName == scrutinee.ctorName) {
        explicit ??= arm;
      }
    }
    if (explicit != null) {
      if (explicit.nBinders != specArgs.length) {
        throw CheckerError(
          'MatchArmArity',
          'CORE 8.3',
          'match arm binds ${explicit.nBinders} variables but the constructor '
              'has ${specArgs.length}',
        );
      }
      var env = explicit.env;
      for (final arg in specArgs) {
        env = env.extend(arg);
      }
      var result = eval(explicit.body, env);
      for (final arg in value.spine) {
        result = apply(result, arg);
      }
      return whnf(result);
    }
    if (wildcard != null) {
      if (wildcard.nBinders != 0) {
        throw CheckerError(
          'MatchArmArity',
          'CORE 8.3',
          'wildcard match arm binds ${wildcard.nBinders} variables but the '
              'wildcard expects 0 binders',
        );
      }
      var result = eval(wildcard.body, wildcard.env);
      for (final arg in value.spine) {
        result = apply(result, arg);
      }
      return whnf(result);
    }
    throw CheckerError(
      'NonExhaustiveMatch',
      'CORE 8.3',
      'no match arm handles constructor "${scrutinee.ctorName}"',
    );
  }
  return VMatch(scrutinee, value.cases, level: value.level, spine: value.spine);
}

Value _forceFun(TopDef def, List<Value> spine, List<Level> levels) {
  final arity = def.arity;
  if (arity == null || spine.length < arity) {
    return VFun(def, spine, levels: levels);
  }
  final index = def.decreasingArg;
  if (index == null || index < 0 || index >= arity) {
    throw CheckerError(
      'RecursionMetadata',
      'CORE 8.4',
      'definition "${def.id}" has no usable decreasing argument',
      declaration: def.id,
    );
  }
  final decreasing = whnf(spine[index]);
  if (decreasing is! VConstr) {
    final resolved = _resolution(decreasing);
    if (resolved == null) return VFun(def, spine, levels: levels);
    // An equation may identify the argument with a constructor of any
    // inductive. Unfolding is only sound when that constructor belongs to the
    // parameter's inductive; otherwise the definition stays stuck.
    final inductive = _decreasingInductive(def, index, spine, levels);
    if (inductive == null || inductive.name != resolved.dataName) {
      return VFun(def, spine, levels: levels);
    }
  }
  // The unfold applies the body to the original spine. The equation fires
  // again when the body's own match reduces, so the resolved constructor is
  // only the reducibility test here.
  final globals = _activeGlobals;
  var body = eval(
    levels.isEmpty ? def.body : substituteLevelParams(def.body, levels),
    Env(const <Value>[], globals),
  );
  for (var i = 0; i < arity; i++) {
    try {
      body = apply(body, spine[i]);
    } on CheckerError catch (error) {
      if (error.kind == 'NotAFunction') {
        throw CheckerError(
          'NotAFunction',
          'CORE 8.4',
          '${error.message}; recursive ${def.id}, applying spine $i of '
              '$arity, body ${describeValue(body)}',
          declaration: def.id,
          left: error.left,
          right: error.right,
        );
      }
      rethrow;
    }
  }
  for (var i = arity; i < spine.length; i++) {
    body = apply(body, spine[i]);
  }
  return whnf(body);
}

/// The inductive of [def]'s decreasing parameter, or null when it is unknown.
VData? _decreasingInductive(
  TopDef def,
  int index,
  List<Value> spine,
  List<Level> levels,
) {
  var type = whnf(
    eval(
      levels.isEmpty ? def.type : substituteLevelParams(def.type, levels),
      Env(const <Value>[], _activeGlobals),
    ),
  );
  for (var i = 0; i < index; i++) {
    if (type is! VPi) return null;
    type = whnf(type.codomain.apply(spine[i]));
  }
  if (type is! VPi) return null;
  final domain = whnf(type.domain);
  return domain is VData ? domain : null;
}

/// A recursive value does not carry its globals. The checker always uses a
/// single global environment, so this hook is filled by the callback.
late Globals _activeGlobals;

/// Sets the active globals for reduction. Called once by the checker.
void setActiveGlobals(Globals globals) {
  _activeGlobals = globals;
}

/// The active global environment.
Globals activeGlobals() => _activeGlobals;

Value _forceRec(NRec head, List<Value> spine) {
  final globals = _activeGlobals;
  final rawData = globals.data[head.dataName];
  final data = rawData?.instantiate(head.levels);
  if (data == null) {
    throw CheckerError(
      'UnknownInductive',
      'CORE 8.3',
      'no inductive "${head.dataName}" for a recursor',
    );
  }
  final p = data.paramCount;
  final i = data.indexCount;
  final b = head.branches.length;
  final total = p + 1 + i + b + 1;
  if (spine.length < total) return VNeutral(head, spine);
  final params = spine.sublist(0, p);
  final motive = spine[p];
  final methods = spine.sublist(p + 1 + i, p + 1 + i + b);
  final raw = whnf(spine[p + 1 + i + b]);
  final scrutinee = _resolution(raw) ?? raw;
  final extra = spine.sublist(total);
  if (scrutinee is VConstr) {
    final branchIndex = head.branches.indexOf(scrutinee.ctorName);
    if (branchIndex < 0) {
      throw CheckerError(
        'IotaBranchOutsideSet',
        'CORE 8.3',
        'constructor "${scrutinee.ctorName}" is not in the branch set '
            '${head.branches}',
      );
    }
    final ctor =
        data.ctors.where((c) => c.name == scrutinee.ctorName).firstOrNull;
    if (ctor == null) {
      throw CheckerError(
        'UnknownConstructor',
        'CORE 8.3',
        'no constructor "${scrutinee.ctorName}" in '
            '"${scrutinee.dataName}"',
      );
    }
    final specArgs = scrutinee.args.sublist(p);
    var result = methods[branchIndex];
    for (var i = 0; i < specArgs.length; i++) {
      try {
        result = apply(result, specArgs[i]);
      } on CheckerError catch (error) {
        if (error.kind == 'NotAFunction') {
          throw _iotaApplyError(
            head,
            branchIndex,
            'argument',
            i,
            result,
            error,
          );
        }
        rethrow;
      }
    }
    final ihs = _recursorIHs(
      globals,
      data,
      ctor,
      params,
      motive,
      methods,
      head,
      specArgs,
    );
    for (var i = 0; i < ihs.length; i++) {
      try {
        result = apply(result, ihs[i]);
      } on CheckerError catch (error) {
        if (error.kind == 'NotAFunction') {
          throw _iotaApplyError(head, branchIndex, 'IH', i, result, error);
        }
        rethrow;
      }
    }
    for (var i = 0; i < extra.length; i++) {
      try {
        result = apply(result, extra[i]);
      } on CheckerError catch (error) {
        if (error.kind == 'NotAFunction') {
          throw _iotaApplyError(head, branchIndex, 'extra', i, result, error);
        }
        rethrow;
      }
    }
    return whnf(result);
  }
  // Any non-canonical scrutinee leaves the eliminator stuck. The input
  // spine already contains the over-applied arguments; appending the extra
  // slice again doubles the spine on every re-entry.
  return VNeutral(head, spine);
}

CheckerError _iotaApplyError(
  NRec head,
  int methodIndex,
  String position,
  int index,
  Value value,
  CheckerError error,
) => CheckerError(
  'NotAFunction',
  'CORE 8.3',
  '${error.message}; eliminator ${head.dataName}, branches '
      '${head.branches}, method $methodIndex, $position $index, '
      'value ${describeValue(value)}, origin ${_evalOriginDescription()}',
  declaration: error.declaration,
  left: error.left,
  right: error.right,
);

List<Value> _recursorIHs(
  Globals globals,
  DataDecl data,
  CtorDecl ctor,
  List<Value> params,
  Value motive,
  List<Value> methods,
  NRec head,
  List<Value> specArgs,
) {
  final result = <Value>[];
  for (var j = 0; j < ctor.args.length; j++) {
    final argType = ctor.args[j].type;
    final (piChain, base) = _peelPis(argType);
    if (base is! TData || base.name != data.id) continue;
    final argValue = specArgs[j];
    final priorArgs = specArgs.sublist(0, j);
    final env = Env([...params, ...priorArgs], globals);
    if (piChain.isEmpty) {
      final subIndices = [
        for (final index in base.args.sublist(data.paramCount))
          eval(index, env),
      ];
      result.add(
        _recursiveCall(
          globals,
          data,
          head,
          params,
          motive,
          methods,
          subIndices,
          argValue,
        ),
      );
    } else {
      result.add(
        _buildFunctionIH(
          globals,
          data,
          head,
          params,
          motive,
          methods,
          piChain,
          base,
          argValue,
          priorArgs,
          ctor.name,
          j,
          0,
          const <Value>[],
        ),
      );
    }
  }
  return result;
}

Value _buildFunctionIH(
  Globals globals,
  DataDecl data,
  NRec head,
  List<Value> params,
  Value motive,
  List<Value> methods,
  List<TelescopeEntry> piChain,
  TData base,
  Value argValue,
  List<Value> priorArgs,
  String ctorName,
  int argIndex,
  int index,
  List<Value> bound,
) {
  if (index == piChain.length) {
    final env = Env([...params, ...priorArgs, ...bound], globals);
    final subIndices = [
      for (final idx in base.args.sublist(data.paramCount)) eval(idx, env),
    ];
    var applied = argValue;
    for (final value in bound) {
      try {
        applied = apply(applied, value);
      } on CheckerError catch (error) {
        if (error.kind == 'NotAFunction') {
          throw CheckerError(
            'NotAFunction',
            'CORE 8.3',
            '${error.message}; IH for ${data.id}.$ctorName argument '
                '$argIndex, arg value ${describeValue(argValue)}, '
                'bound ${bound.length}',
            declaration: error.declaration,
            left: error.left,
            right: error.right,
          );
        }
        rethrow;
      }
    }
    return _recursiveCall(
      globals,
      data,
      head,
      params,
      motive,
      methods,
      subIndices,
      applied,
    );
  }
  final env = Env([...params, ...priorArgs, ...bound], globals);
  final domain = eval(piChain[index].type, env);
  return VLam(
    domain,
    FnClosure(
      (value) => _buildFunctionIH(
        globals,
        data,
        head,
        params,
        motive,
        methods,
        piChain,
        base,
        argValue,
        priorArgs,
        ctorName,
        argIndex,
        index + 1,
        [...bound, value],
      ),
    ),
    implicit: piChain[index].implicit,
  );
}

Value _recursiveCall(
  Globals globals,
  DataDecl data,
  NRec head,
  List<Value> params,
  Value motive,
  List<Value> methods,
  List<Value> indices,
  Value scrutinee,
) {
  final spine = <Value>[...params, motive, ...indices, ...methods, scrutinee];
  return whnf(
    VNeutral(
      NRec(head.dataName, head.motiveSort, head.branches, levels: head.levels),
      spine,
    ),
  );
}

/// True when two members have pointwise equal parameter types.
bool _sameMutualParams(DataDecl a, DataDecl b) {
  if (a.paramCount != b.paramCount) return false;
  for (var i = 0; i < a.paramCount; i++) {
    if (a.params[i].type != b.params[i].type) return false;
  }
  return true;
}

/// Selects the shared shape only when every later member matches the first.
bool _hasSharedMutualParams(List<DataDecl> block) {
  final shared = block.first;
  for (final data in block.skip(1)) {
    if (!_sameMutualParams(shared, data)) return false;
  }
  return true;
}

/// Reads the uninstantiated member declarations used by the kernel's shape
/// predicate before applying the concatenated level arguments.
List<DataDecl> _rawMutualBlock(Globals globals, List<String> members) {
  final result = <DataDecl>[];
  for (final member in members) {
    final data = globals.data[member];
    if (data == null) {
      throw CheckerError(
        'UnknownInductive',
        'CORE 2.2',
        'no inductive "$member" for a mutual block',
      );
    }
    result.add(data);
  }
  return result;
}

List<DataDecl> _instantiateBlock(
  Globals globals,
  List<String> members,
  List<Level> levels,
) {
  final result = <DataDecl>[];
  var offset = 0;
  for (final member in members) {
    final decl = globals.data[member];
    if (decl == null) {
      throw CheckerError(
        'UnknownInductive',
        'CORE 2.2',
        'no inductive "$member" for a mutual block',
      );
    }
    final count = decl.levelParamCount;
    final slice =
        offset + count <= levels.length
            ? levels.sublist(offset, offset + count)
            : const <Level>[];
    result.add(decl.instantiate(slice));
    offset += count;
  }
  return result;
}

Value _forceMutualRec(NMutualRec head, List<Value> spine) {
  final globals = _activeGlobals;
  final block = _instantiateBlock(globals, head.members, head.levels);
  final memberPosition = head.members.indexOf(head.member);
  if (memberPosition < 0) {
    throw CheckerError(
      'UnknownInductive',
      'CORE 8.3',
      'no inductive "${head.member}" for a mutual block recursor',
    );
  }
  final rawBlock = _rawMutualBlock(globals, head.members);
  final sharedShape = _hasSharedMutualParams(rawBlock);
  final eliminated = block[memberPosition];
  final n = head.members.length;
  final b = head.branches.length;
  final p = eliminated.paramCount;
  final i = eliminated.indexCount;
  final total = sharedShape ? p + n + i + b + 1 : n + b + p + i + 1;
  if (spine.length < total) return VNeutral(head, spine);
  final List<Value> motives;
  final List<Value> methods;
  final List<Value> params;
  final Value raw;
  if (sharedShape) {
    motives = spine.sublist(p, p + n);
    methods = spine.sublist(p + n + i, p + n + i + b);
    params = spine.sublist(0, p);
    raw = whnf(spine[p + n + i + b]);
  } else {
    motives = spine.sublist(0, n);
    methods = spine.sublist(n, n + b);
    params = spine.sublist(n + b, n + b + p);
    raw = whnf(spine[n + b + p + i]);
  }
  final scrutinee = _resolution(raw) ?? raw;
  final extra = spine.sublist(total);
  if (scrutinee is VConstr) {
    if (scrutinee.dataName != head.member) {
      throw CheckerError(
        'IotaMember',
        'CORE 8.3',
        'constructor "${scrutinee.dataName}.${scrutinee.ctorName}" is not '
            'a value of the eliminated member "${head.member}"',
      );
    }
    final branchIndex = head.branches.indexOf(scrutinee.ctorName);
    if (branchIndex < 0) {
      throw CheckerError(
        'IotaBranchOutsideSet',
        'CORE 8.3',
        'constructor "${scrutinee.ctorName}" is not in the branch set '
            '${head.branches}',
      );
    }
    final ctor =
        block[head.members.indexOf(scrutinee.dataName)].ctors
            .where((c) => c.name == scrutinee.ctorName)
            .firstOrNull;
    if (ctor == null) {
      throw CheckerError(
        'UnknownConstructor',
        'CORE 8.3',
        'no constructor "${scrutinee.ctorName}" in '
            '"${scrutinee.dataName}"',
      );
    }
    final ctorParams = scrutinee.args.sublist(0, eliminated.paramCount);
    final specArgs = scrutinee.args.sublist(eliminated.paramCount);
    var result = methods[branchIndex];
    if (!sharedShape) {
      for (var i = 0; i < params.length; i++) {
        try {
          result = apply(result, params[i]);
        } on CheckerError catch (error) {
          if (error.kind == 'NotAFunction') {
            throw _mutualIotaApplyError(
              head,
              branchIndex,
              'parameter',
              i,
              result,
              error,
            );
          }
          rethrow;
        }
      }
    }
    for (var i = 0; i < specArgs.length; i++) {
      try {
        result = apply(result, specArgs[i]);
      } on CheckerError catch (error) {
        if (error.kind == 'NotAFunction') {
          throw _mutualIotaApplyError(
            head,
            branchIndex,
            'argument',
            i,
            result,
            error,
          );
        }
        rethrow;
      }
    }
    final ihs = _mutualRecursorIHs(
      globals,
      head,
      eliminated,
      ctor,
      sharedShape ? ctorParams : params,
      motives,
      methods,
      specArgs,
      block,
      sharedShape: sharedShape,
    );
    for (var i = 0; i < ihs.length; i++) {
      try {
        result = apply(result, ihs[i]);
      } on CheckerError catch (error) {
        if (error.kind == 'NotAFunction') {
          throw _mutualIotaApplyError(
            head,
            branchIndex,
            'IH',
            i,
            result,
            error,
          );
        }
        rethrow;
      }
    }
    for (var i = 0; i < extra.length; i++) {
      try {
        result = apply(result, extra[i]);
      } on CheckerError catch (error) {
        if (error.kind == 'NotAFunction') {
          throw _mutualIotaApplyError(
            head,
            branchIndex,
            'extra',
            i,
            result,
            error,
          );
        }
        rethrow;
      }
    }
    return whnf(result);
  }
  return VNeutral(head, spine);
}

CheckerError _mutualIotaApplyError(
  NMutualRec head,
  int methodIndex,
  String position,
  int index,
  Value value,
  CheckerError error,
) => CheckerError(
  'NotAFunction',
  'CORE 8.3',
  '${error.message}; mutual eliminator ${head.member}, branches '
      '${head.branches}, method $methodIndex, $position $index, '
      'value ${describeValue(value)}, origin ${_evalOriginDescription()}',
  declaration: error.declaration,
  left: error.left,
  right: error.right,
);

List<Value> _mutualRecursorIHs(
  Globals globals,
  NMutualRec head,
  DataDecl owner,
  CtorDecl ctor,
  List<Value> params,
  List<Value> motives,
  List<Value> methods,
  List<Value> specArgs,
  List<DataDecl> block, {
  bool sharedShape = true,
}) {
  final result = <Value>[];
  for (var j = 0; j < ctor.args.length; j++) {
    final (piChain, base) = _peelPis(ctor.args[j].type);
    if (base is! TData) continue;
    final memberIndex = head.members.indexOf(base.name);
    if (memberIndex < 0) continue;
    final argValue = specArgs[j];
    final priorArgs = specArgs.sublist(0, j);
    final memberData =
        block[memberIndex].levelParamCount == base.levels.length
            ? block[memberIndex]
            : block[memberIndex].instantiate(base.levels);
    if (piChain.isEmpty) {
      final env = Env([...params, ...priorArgs], globals);
      if (!sharedShape) {
        final baseArgs = [for (final index in base.args) eval(index, env)];
        result.add(
          _mutualRecursiveCall(
            head,
            baseArgs.sublist(0, memberData.paramCount),
            memberIndex,
            motives,
            methods,
            baseArgs.sublist(memberData.paramCount),
            argValue,
            sharedShape: false,
          ),
        );
      } else {
        final subIndices = [
          for (final index in base.args.sublist(memberData.paramCount))
            eval(index, env),
        ];
        result.add(
          _mutualRecursiveCall(
            head,
            params,
            memberIndex,
            motives,
            methods,
            subIndices,
            argValue,
          ),
        );
      }
    } else {
      result.add(
        _buildMutualFunctionIH(
          globals,
          head,
          motives,
          methods,
          piChain,
          memberIndex,
          base,
          argValue,
          params,
          priorArgs,
          ctor.name,
          j,
          0,
          const <Value>[],
          block,
          sharedShape: sharedShape,
        ),
      );
    }
  }
  return result;
}

Value _buildMutualFunctionIH(
  Globals globals,
  NMutualRec head,
  List<Value> motives,
  List<Value> methods,
  List<TelescopeEntry> piChain,
  int memberIndex,
  TData base,
  Value argValue,
  List<Value> params,
  List<Value> priorArgs,
  String ctorName,
  int argIndex,
  int index,
  List<Value> bound,
  List<DataDecl> block, {
  bool sharedShape = true,
}) {
  final memberData = block[memberIndex];
  if (index == piChain.length) {
    final env = Env([...params, ...priorArgs, ...bound], globals);
    if (!sharedShape) {
      final baseArgs = [for (final idx in base.args) eval(idx, env)];
      var applied = argValue;
      for (final value in bound) {
        try {
          applied = apply(applied, value);
        } on CheckerError catch (error) {
          if (error.kind == 'NotAFunction') {
            throw CheckerError(
              'NotAFunction',
              'CORE 8.3',
              '${error.message}; mutual IH for ${head.member}.$ctorName '
                  'argument $argIndex, arg value ${describeValue(argValue)}, '
                  'bound ${bound.length}',
              declaration: error.declaration,
              left: error.left,
              right: error.right,
            );
          }
          rethrow;
        }
      }
      return _mutualRecursiveCall(
        head,
        baseArgs.sublist(0, memberData.paramCount),
        memberIndex,
        motives,
        methods,
        baseArgs.sublist(memberData.paramCount),
        applied,
        sharedShape: false,
      );
    }
    final subIndices = [
      for (final idx in base.args.sublist(memberData.paramCount))
        eval(idx, env),
    ];
    var applied = argValue;
    for (final value in bound) {
      try {
        applied = apply(applied, value);
      } on CheckerError catch (error) {
        if (error.kind == 'NotAFunction') {
          throw CheckerError(
            'NotAFunction',
            'CORE 8.3',
            '${error.message}; mutual IH for ${head.member}.$ctorName '
                'argument $argIndex, arg value ${describeValue(argValue)}, '
                'bound ${bound.length}',
            declaration: error.declaration,
            left: error.left,
            right: error.right,
          );
        }
        rethrow;
      }
    }
    return _mutualRecursiveCall(
      head,
      params,
      memberIndex,
      motives,
      methods,
      subIndices,
      applied,
    );
  }
  final env = Env([...params, ...priorArgs, ...bound], globals);
  final domain = eval(piChain[index].type, env);
  return VLam(
    domain,
    FnClosure(
      (value) => _buildMutualFunctionIH(
        globals,
        head,
        motives,
        methods,
        piChain,
        memberIndex,
        base,
        argValue,
        params,
        priorArgs,
        ctorName,
        argIndex,
        index + 1,
        [...bound, value],
        block,
        sharedShape: sharedShape,
      ),
    ),
    implicit: piChain[index].implicit,
  );
}

Value _mutualRecursiveCall(
  NMutualRec head,
  List<Value> params,
  int memberIndex,
  List<Value> motives,
  List<Value> methods,
  List<Value> indices,
  Value scrutinee, {
  bool sharedShape = true,
}) {
  final spine =
      sharedShape
          ? <Value>[...params, ...motives, ...indices, ...methods, scrutinee]
          : <Value>[...motives, ...methods, ...params, ...indices, scrutinee];
  return whnf(
    VNeutral(
      NMutualRec(
        head.members,
        head.members[memberIndex],
        head.motiveSorts,
        head.branches,
        levels: head.levels,
      ),
      spine,
    ),
  );
}

(List<TelescopeEntry>, Term) _peelPis(Term type) {
  final entries = <TelescopeEntry>[];
  var current = type;
  while (current is TPi) {
    entries.add(
      TelescopeEntry(null, current.domain, implicit: current.implicit),
    );
    current = current.codomain;
  }
  return (entries, current);
}

Value _applyFun(TopDef def, List<Value> spine, List<Level> levels) =>
    _forceFun(def, spine, levels);

Value _forceProj(Value expr, String field, List<Value> args) {
  final forced = whnf(expr);
  if (forced is VConstr) {
    final globals = _activeGlobals;
    final data = globals.data[forced.dataName];
    if (data == null) {
      throw CheckerError(
        'UnknownInductive',
        'CORE 4.2',
        'no inductive "${forced.dataName}" for a projection',
      );
    }
    // Field names are nullable in the core metadata; null names no field.
    final index = data.fieldNames.indexWhere((name) => name == field);
    if (index < 0) {
      throw CheckerError(
        'UnknownField',
        'CORE 4.2',
        'inductive "${data.id}" has no field "$field"',
      );
    }
    final position = data.paramCount + index;
    if (position >= forced.args.length) {
      throw CheckerError(
        'ProjectionArity',
        'CORE 4.2',
        'constructor "${forced.ctorName}" has no field "$field"',
      );
    }
    var result = forced.args[position];
    for (final arg in args) {
      result = apply(result, arg);
    }
    return whnf(result);
  }
  return VNeutral(NProj(forced, field), args);
}

/// Quotes a value at [level].
///
/// Evaluation produces a value graph with sharing: a value can appear in
/// several positions, and a closure can rebuild the same value. A tree-shaped
/// quote expands that sharing. The memo is keyed by the value's identity and
/// the level. The key is sound because [quote] is a pure function of those two
/// inputs: the value graph fixes the term shape, and [level] fixes how neutral
/// levels map to de Bruijn indices. The memo is created per call, so a term
/// never crosses a level or a different quoting context.
Term quote(Value value, int level) => _QuoteMemo().quote(value, level);

final class _QuoteMemo {
  final Map<Value, Map<int, Term>> _memo =
      Map<Value, Map<int, Term>>.identity();

  Term quote(Value value, int level) {
    final byLevel = _memo[value];
    final cached = byLevel?[level];
    if (cached != null) return cached;
    final term = _quote(value, level);
    (_memo[value] ??= <int, Term>{})[level] = term;
    return term;
  }

  Term _quote(Value value, int level) => switch (value) {
    VType(:final level) => TType(level),
    VProp() => const TProp(),
    VSProp() => const TSProp(),
    VUnknown() =>
      throw const CheckerError(
        'QuoteUnknown',
        'CORE 8.1',
        'cannot quote the unknown sort marker',
      ),
    VProofType() =>
      throw const CheckerError(
        'QuoteProofType',
        'CORE 8.1',
        'cannot quote the proof-type sentinel',
      ),
    VNeutral(:final head, :final args) => _quoteNeutral(head, args, level),
    VLam(:final domain, :final body, :final implicit) => TLam(
      quote(domain, level),
      quote(body.apply(VNeutral(NVar(level), const <Value>[])), level + 1),
      implicit: implicit,
    ),
    VPi(:final domain, :final codomain, :final implicit) => TPi(
      quote(domain, level),
      quote(codomain.apply(VNeutral(NVar(level), const <Value>[])), level + 1),
      implicit: implicit,
    ),
    VData(:final name, :final args, :final levels) => TData(name, [
      for (final arg in args) quote(arg, level),
    ], levels: levels),
    VConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [
        for (final arg in args) quote(arg, level),
      ], levels: levels),
    VProof(:final term, :final env) => quote(eval(term, env), level),
    VFun(:final def, :final spine, :final levels) => _applyTerm(
      TTop(def.id, levels: levels),
      [for (final arg in spine) quote(arg, level)],
    ),
    VMatch(:final scrutinee, :final cases, :final spine) => _applyTerm(
      TMatch(quote(scrutinee, level), null, [
        for (final arm in cases)
          MatchCase(
            arm.ctorName,
            arm.nBinders,
            quote(
              eval(arm.body, _extendWithFresh(arm.env, level, arm.nBinders)),
              level + arm.nBinders,
            ),
          ),
      ]),
      [for (final arg in spine) quote(arg, level)],
    ),
    VQuot(:final carrier, :final relation, :final sort) => TQuot(
      quote(carrier, level),
      quote(relation, level),
      quote(sort, level),
    ),
    VQuotMk(:final arg, :final sort) => TQuotMk(
      quote(arg, level),
      quote(sort, level),
    ),
    VQuotLift(:final fn, :final proof) => TQuotLift(
      quote(fn, level),
      quote(proof, level),
    ),
    VQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
      quote(lhs, level),
      quote(rhs, level),
      quote(proof, level),
    ),
    VQuotInd(:final motive, :final proof) => TQuotInd(
      quote(motive, level),
      quote(proof, level),
    ),
  };

  Term _quoteNeutral(Neutral head, List<Value> args, int outerLevel) {
    final base = switch (head) {
      NVar(:final level) => TBound(outerLevel - 1 - level),
      NTop(:final name, :final levels) => TTop(name, levels: levels),
      NProj(:final expr, :final field) => TProj(quote(expr, outerLevel), field),
      NRec(
        :final dataName,
        :final motiveSort,
        :final branches,
        :final levels,
      ) =>
        TRec(
          dataName,
          motiveSort: motiveSort,
          branches: branches,
          levels: levels,
        ),
      NMutualRec(
        :final members,
        :final member,
        :final motiveSorts,
        :final branches,
        :final levels,
      ) =>
        TMutualRec(members, member, motiveSorts, branches, levels: levels),
      NQuotLift(:final fn, :final proof) => TQuotLift(
        quote(fn, outerLevel),
        quote(proof, outerLevel),
      ),
      NQuotInd(:final motive, :final proof) => TQuotInd(
        quote(motive, outerLevel),
        quote(proof, outerLevel),
      ),
    };
    return _applyTerm(base, [for (final arg in args) quote(arg, outerLevel)]);
  }

  Term _applyTerm(Term head, List<Term> args) {
    var result = head;
    for (final arg in args) {
      result = TApp(result, arg);
    }
    return result;
  }
}

Env _extendWithFresh(Env env, int level, int count) {
  var result = env;
  for (var i = 0; i < count; i++) {
    result = result.extend(VNeutral(NVar(level + i), const <Value>[]));
  }
  return result;
}
