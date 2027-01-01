/// The independent checker's core type checker.
library;

import 'artifact.dart';
import 'diagnostic.dart';
import 'env.dart';
import 'recursion.dart';
import 'term.dart';
import 'value.dart';

/// The prelude equality declaration id.
const String _eqId = 'doxa_stdlib/stdlib/prelude/Eq';

/// An immutable typing context.
final class Ctx {
  /// Local binder types, innermost last.
  final List<Value> types;

  /// Local binder values, innermost last.
  final List<Value> locals;

  /// The global environment.
  final Globals globals;

  /// Creates a context.
  const Ctx(this.types, this.locals, this.globals);

  /// The number of local binders.
  int get level => types.length;

  /// The evaluation environment.
  Env get env => Env(locals, globals);

  /// Extends the context with a type and a value.
  Ctx extend(Value type, Value value) =>
      Ctx([...types, type], [...locals, value], globals);

  /// Extends the context with a fresh neutral.
  Ctx fresh(Value type) => extend(type, VNeutral(NVar(level), const <Value>[]));
}

/// A type-checking result.
final class CheckResult {
  /// The inferred or checked type.
  final Value type;

  /// The original term.
  final Term term;

  /// Creates a result.
  const CheckResult(this.type, this.term);
}

/// The result of a successful check.
final class CheckSummary {
  /// The format version.
  final int formatVersion;

  /// The fragment.
  final String fragment;

  /// The capabilities.
  final List<String> capabilities;

  /// The number of core declarations.
  final int declarations;

  /// The number of inductive declarations.
  final int inductives;

  /// The number of definition declarations.
  final int definitions;

  /// The number of recursion groups.
  final int groups;

  /// The elapsed time.
  final Duration elapsed;

  /// Creates a summary.
  const CheckSummary({
    required this.formatVersion,
    required this.fragment,
    required this.capabilities,
    required this.declarations,
    required this.inductives,
    required this.definitions,
    required this.groups,
    required this.elapsed,
  });
}

/// Checks an artifact and returns its summary.
CheckSummary checkArtifact(Artifact artifact) {
  final watch = Stopwatch()..start();
  final checker = _Checker(artifact.globals);
  checker.checkInductives();
  checker.checkGroups();
  checker.checkDefinitions();
  watch.stop();
  return CheckSummary(
    formatVersion: artifact.formatVersion,
    fragment: artifact.fragment,
    capabilities: artifact.capabilities,
    declarations: artifact.declarationCount,
    inductives: artifact.globals.data.length,
    definitions: artifact.globals.defs.length,
    groups: artifact.groupCount,
    elapsed: watch.elapsed,
  );
}

final class _Checker {
  final Globals globals;

  _Checker(this.globals);

  void checkInductives() {
    for (final data in globals.data.values) {
      _checkInductive(data);
    }
  }

  void _checkInductive(DataDecl data) {
    try {
      final ctx = Ctx(const <Value>[], const <Value>[], globals);
      final paramCtx = _checkTelescope(
        ctx,
        data.params,
        'inductive "${data.id}" parameters',
      );
      final sort = inferType(paramCtx, data.sort);
      if (!isSort(sort)) {
        throw CheckerError(
          'InductiveSort',
          'CORE 2.2',
          'inductive "${data.id}" sort is not a sort',
          declaration: data.id,
          left: data.sort,
        );
      }
      _checkTelescope(paramCtx, data.indices, 'inductive "${data.id}" indices');
      for (final ctor in data.ctors) {
        _checkConstructor(data, ctor, sort);
      }
    } on CheckerError catch (error) {
      if (error.declaration != null) rethrow;
      throw CheckerError(
        error.kind,
        error.rule,
        error.message,
        declaration: data.id,
        left: error.left,
        right: error.right,
      );
    }
  }

  Ctx _checkTelescope(Ctx ctx, List<TelescopeEntry> entries, String where) {
    var current = ctx;
    for (final entry in entries) {
      final type = inferType(current, entry.type);
      if (!isSort(type)) {
        throw CheckerError(
          'TelescopeSort',
          'CORE 2.2',
          '$where has a binder whose type is not a sort',
          left: entry.type,
        );
      }
      current = current.fresh(eval(entry.type, current.env));
    }
    return current;
  }

  void _checkConstructor(DataDecl data, CtorDecl ctor, Value inductiveSort) {
    final ctx = Ctx(const <Value>[], const <Value>[], globals);
    var current = ctx;
    final paramValues = <Value>[];
    for (var i = 0; i < data.params.length; i++) {
      final type = inferType(current, data.params[i].type);
      if (!isSort(type)) {
        throw CheckerError(
          'CtorParamSort',
          'CORE 2.2',
          'constructor "${ctor.name}" parameter type is not a sort',
          declaration: data.id,
        );
      }
      final value = eval(data.params[i].type, current.env);
      paramValues.add(value);
      current = current.fresh(value);
    }
    // The constructor type's parameter prefix must be verbatim.
    final (piChain, base) = _peelPis(ctor.type);
    if (piChain.length != data.params.length + ctor.args.length) {
      throw CheckerError(
        'CtorArity',
        'CORE 2.2',
        'constructor "${ctor.name}" has the wrong telescope length',
        declaration: data.id,
      );
    }
    for (var j = 0; j < ctor.args.length; j++) {
      final entry = ctor.args[j];
      final type = inferType(current, entry.type);
      if (!isSort(type)) {
        throw CheckerError(
          'CtorArgSort',
          'CORE 2.2',
          'constructor "${ctor.name}" argument ${j + 1} has a non-sort type',
          declaration: data.id,
          left: entry.type,
        );
      }
      _checkCtorArgSort(data, ctor, type, j);
      final value = eval(entry.type, current.env);
      if (data.sort is TSProp && !isSPropSorted(current, value)) {
        final field = entry.name == null ? '${j + 1}' : '"${entry.name}"';
        throw CheckerError(
          'SPropFieldNotProofIrrelevant',
          'CORE 2.2',
          'constructor "${ctor.name}" field $field is not SProp-sorted',
          declaration: data.id,
          left: entry.type,
        );
      }
      current = current.fresh(value);
    }
    // Result shape and verbatim result parameters.
    if (base is! TData || base.name != data.id) {
      throw CheckerError(
        'CtorResultShape',
        'CORE 2.2',
        'constructor "${ctor.name}" does not return "${data.id}"',
        declaration: data.id,
      );
    }
    if (base.args.length != data.params.length + data.indices.length) {
      throw CheckerError(
        'CtorResultShape',
        'CORE 2.2',
        'constructor "${ctor.name}" has the wrong result arity',
        declaration: data.id,
      );
    }
    for (var i = 0; i < data.params.length; i++) {
      if (base.args[i] !=
          TBound(ctor.args.length + data.params.length - 1 - i)) {
        throw CheckerError(
          'CtorResultParam',
          'CORE 2.2',
          'constructor "${ctor.name}" result parameter ${i + 1} is not the '
              'declaration parameter verbatim',
          declaration: data.id,
        );
      }
    }
    if (ctor.resultParams.length != data.params.length) {
      throw CheckerError(
        'CtorResultParam',
        'CORE 2.2',
        'constructor "${ctor.name}" has the wrong resultParams length',
        declaration: data.id,
      );
    }
    for (var i = 0; i < data.params.length; i++) {
      if (ctor.resultParams[i] != base.args[i]) {
        throw CheckerError(
          'CtorResultParam',
          'CORE 2.2',
          'constructor "${ctor.name}" resultParams do not match its result',
          declaration: data.id,
        );
      }
    }
    _checkPositivity(data, ctor);
    _checkPropElimination(data, ctor, inductiveSort);
  }

  void _checkCtorArgSort(
    DataDecl data,
    CtorDecl ctor,
    Value argSort,
    int index,
  ) {
    // Match the kernel's `_ctorArgSortAllowed`: Prop- and SProp-sorted
    // inductives admit arguments of any sort (Prop is impredicative, and an
    // SProp inductive's fields are checked separately in _checkConstructor),
    // and a `Type n` inductive admits an argument of sort `Type m` when
    // `m <= n`.
    final dataSort = data.sort;
    if (dataSort is TProp || dataSort is TSProp) return;
    if (dataSort is! TType) return;
    if (argSort is VType && levelLeq(argSort.level, dataSort.level)) {
      return;
    }
    if (argSort is VProp || argSort is VSProp) return;
    throw CheckerError(
      'CtorArgSort',
      'CORE 2.2',
      'constructor "${ctor.name}" argument ${index + 1} has a larger sort '
          'than the inductive',
      declaration: data.id,
    );
  }

  void _checkPositivity(DataDecl data, CtorDecl ctor) {
    final ctx = Ctx(const <Value>[], const <Value>[], globals);
    var current = ctx;
    for (final param in data.params) {
      current = current.fresh(eval(param.type, current.env));
    }
    for (final arg in ctor.args) {
      if (!_strictlyPositive(
        arg.type,
        data,
        0,
        current.env,
        allowCovariant: true,
      )) {
        throw CheckerError(
          'PositivityViolation',
          'CORE 2.2',
          'constructor "${ctor.name}" has a non-positive occurrence of '
              '"${data.id}"',
          declaration: data.id,
          left: arg.type,
        );
      }
      current = current.fresh(eval(arg.type, current.env));
    }
  }

  bool _strictlyPositive(
    Term type,
    DataDecl data,
    int depth,
    Env env, {
    required bool allowCovariant,
  }) {
    if (type is TData && type.name == data.id) return true;
    if (type is TApp) {
      final (head, args) = _unapply(type);
      if (head is TData && head.name == data.id) {
        if (args.isEmpty) return true;
        return _strictlyPositive(
          args.first,
          data,
          depth,
          env,
          allowCovariant: false,
        );
      }
      return _strictlyPositive(
            head,
            data,
            depth,
            env,
            allowCovariant: allowCovariant,
          ) &&
          args.every((arg) => _noOccurrence(arg, data, depth));
    }
    if (type is TPi) {
      return _noOccurrence(type.domain, data, depth) &&
          _strictlyPositive(
            type.codomain,
            data,
            depth + 1,
            env,
            allowCovariant: allowCovariant,
          );
    }
    if (type is TData) {
      for (final arg in type.args) {
        if (!_noOccurrence(arg, data, depth)) return false;
      }
      return true;
    }
    return _noOccurrence(type, data, depth);
  }

  bool _noOccurrence(Term type, DataDecl data, int depth) {
    if (type is TData && type.name == data.id) return false;
    if (type is TApp) {
      return _noOccurrence(type.fn, data, depth) &&
          _noOccurrence(type.arg, data, depth);
    }
    if (type is TPi) {
      return _noOccurrence(type.domain, data, depth) &&
          _noOccurrence(type.codomain, data, depth + 1);
    }
    if (type is TLam) {
      return _noOccurrence(type.domain, data, depth) &&
          _noOccurrence(type.body, data, depth + 1);
    }
    if (type is TData) {
      return type.args.every((arg) => _noOccurrence(arg, data, depth));
    }
    if (type is TConstr) {
      return type.args.every((arg) => _noOccurrence(arg, data, depth));
    }
    if (type is TQuot) {
      return _noOccurrence(type.carrier, data, depth) &&
          _noOccurrence(type.relation, data, depth) &&
          _noOccurrence(type.sort, data, depth);
    }
    if (type is TQuotMk) {
      return _noOccurrence(type.arg, data, depth) &&
          _noOccurrence(type.sort, data, depth);
    }
    if (type is TQuotLift) {
      return _noOccurrence(type.fn, data, depth) &&
          _noOccurrence(type.proof, data, depth);
    }
    if (type is TQuotSound) {
      return _noOccurrence(type.lhs, data, depth) &&
          _noOccurrence(type.rhs, data, depth) &&
          _noOccurrence(type.proof, data, depth);
    }
    if (type is TQuotInd) {
      return _noOccurrence(type.motive, data, depth) &&
          _noOccurrence(type.proof, data, depth);
    }
    return true;
  }

  void _checkPropElimination(
    DataDecl data,
    CtorDecl ctor,
    Value inductiveSort,
  ) {
    if (inductiveSort is! VProp) return;
    // The large-elimination restriction is checked when a Prop-sorted
    // inductive is used with a Type motive. The default recursor stays in
    // Prop, so only the structural restrictions on constructors apply here.
    if (data.ctors.length > 1) {
      // Multiple constructors are allowed; large elimination is refused at
      // use sites, not at declaration time.
      return;
    }
    // Single-constructor Prop inductives may carry informative arguments
    // only when those arguments are index-determined or Prop/SProp-sorted.
    // The use-site check is conservative; declaration-time shape is fine.
  }

  void checkGroups() {
    for (final group in globals.groups.values) {
      if (group.members.isEmpty) {
        throw CheckerError(
          'EmptyGroup',
          'CORE 7.1',
          'group "${group.id}" has no members',
          declaration: group.id,
        );
      }
      for (final member in group.members) {
        final def = globals.defsByBareName[member];
        if (def == null) {
          throw CheckerError(
            'UnknownGroupMember',
            'CORE 7.1',
            'group "${group.id}" names "$member", which is not a definition',
            declaration: group.id,
          );
        }
        if (def.group != group.id) {
          throw CheckerError(
            'GroupMismatch',
            'CORE 8.4',
            'definition "${def.id}" is listed in group "${group.id}" but its '
                'recursion group is "${def.group}"',
            declaration: def.id,
          );
        }
      }
    }
    for (final def in globals.defs.values) {
      if (!def.recursive) continue;
      final group = globals.groups[def.group];
      if (group == null) {
        throw CheckerError(
          'MissingGroup',
          'CORE 7.1',
          'definition "${def.id}" names group "${def.group}", which is absent',
          declaration: def.id,
        );
      }
      final bare = def.id.substring(def.id.lastIndexOf('/') + 1);
      if (!group.members.contains(bare)) {
        throw CheckerError(
          'MissingGroup',
          'CORE 7.1',
          'definition "${def.id}" is not listed in its group',
          declaration: def.id,
        );
      }
      final arity = def.arity;
      if (arity == null || arity <= 0) {
        throw CheckerError(
          'RecursionMetadata',
          'CORE 8.4',
          'definition "${def.id}" has no positive arity',
          declaration: def.id,
        );
      }
      final dec = def.decreasingArg;
      if (dec == null || dec < 0 || dec >= arity) {
        throw CheckerError(
          'RecursionMetadata',
          'CORE 8.4',
          'definition "${def.id}" has decreasingArg $dec outside 0..${arity - 1}',
          declaration: def.id,
        );
      }
      final lambdas = _lambdaCount(def.body);
      if (lambdas != arity) {
        throw CheckerError(
          'RecursionArity',
          'CORE 8.4',
          'definition "${def.id}" body has $lambdas lambdas, metadata says '
              '$arity',
          declaration: def.id,
        );
      }
    }
  }

  void checkDefinitions() {
    verifyRecursion(globals);
    for (final def in globals.defs.values) {
      try {
        final ctx = Ctx(const <Value>[], const <Value>[], globals);
        final type = inferType(ctx, def.type);
        if (!isSort(type)) {
          throw CheckerError(
            'DefinitionType',
            'CORE 8.1',
            'definition "${def.id}" type is not a sort',
            declaration: def.id,
            left: def.type,
          );
        }
        final expected = eval(def.type, ctx.env);
        checkType(ctx, def.body, expected, declaration: def.id);
      } on CheckerError catch (error) {
        if (error.declaration != null) rethrow;
        throw CheckerError(
          error.kind,
          error.rule,
          error.message,
          declaration: def.id,
          left: error.left,
          right: error.right,
        );
      }
    }
  }
}

// ---------------------------------------------------------------------------
// Sorts and conversion.
// ---------------------------------------------------------------------------

/// True when [value] is a sort.
bool isSort(Value value) => value is VType || value is VProp || value is VSProp;

/// The level of a sort.
Level levelOf(Value sort) => switch (sort) {
  VType(:final level) => level,
  VProp() || VSProp() => const LConst(0),
  _ =>
    throw const CheckerError('NotASort', 'CORE 8.1', 'the value is not a sort'),
};

/// The sort of a Pi type.
Value piSort(Value domainSort, Value codomainSort) {
  if (codomainSort is VProp) return const VProp();
  if (codomainSort is VSProp) return const VSProp();
  if (codomainSort is VType) {
    final a = levelOf(domainSort);
    return VType(levelMax(a, codomainSort.level));
  }
  throw const CheckerError(
    'PiSort',
    'CORE 8.1',
    'the codomain sort is not a sort',
  );
}

/// Cumulativity: `got` is a subtype of `expected`.
///
/// Universes compare by entailment (`Type u <= Type v` iff `levelLeq(u, v)`),
/// Pi types are contravariant in the domain and covariant in the codomain,
/// and everything else delegates to strict conversion.
bool subtype(Ctx ctx, Value got, Value expected) {
  final left = whnf(got);
  final right = whnf(expected);
  if (left is VType && right is VType) {
    return levelLeq(left.level, right.level);
  }
  if (left is VProp && right is VProp) return true;
  if (left is VSProp && right is VSProp) return true;
  if (left is VSProp && right is VProp) return true;
  if (left is VPi && right is VPi) {
    if (left.implicit != right.implicit) return false;
    if (!subtype(ctx, right.domain, left.domain)) return false;
    final fresh = VNeutral(NVar(ctx.level), const <Value>[]);
    return subtype(
      ctx.extend(right.domain, fresh),
      left.codomain.apply(fresh),
      right.codomain.apply(fresh),
    );
  }
  return conv(ctx, got, expected);
}

final class _Equation {
  final Value left;
  final Value right;
  final int level;

  const _Equation(this.left, this.right, this.level);
}

final List<_Equation> _equations = [];

void _pushEquations(List<_Equation> equations) {
  _equations.addAll(equations);
  setBranchEquationResolver(_constructorFromEquation);
}

void _popEquations(int count) {
  _equations.removeRange(_equations.length - count, _equations.length);
}

/// Test hook: push one branch equation at [level].
void debugPushEquation(Value left, Value right, int level) {
  _pushEquations([_Equation(left, right, level)]);
}

/// Test hook: clear all branch equations.
void debugClearEquations() {
  _equations.clear();
}

/// Rewrites [value] along the in-scope branch equations.
///
/// Each step replaces a neutral with the other side of an equation that names
/// it, preferring a rewrite that yields a constructor. The walk stops when no
/// equation applies or the next value was already visited, so a cycle
/// terminates. Only equations at or below [level] are used, and only a neutral
/// is rewritten, so a constructor or a lambda is left as it is.
List<Value> _equationChain(Value value, int level) {
  final chain = <Value>[value];
  while (true) {
    final next = _equationRewrites(chain.last, level, chain);
    if (next == null) return chain;
    chain.add(next);
  }
}

Value? _equationRewrites(Value value, int level, List<Value> visited) {
  if (value is! VNeutral) return null;
  Value? candidate;
  for (var i = _equations.length - 1; i >= 0; i--) {
    final equation = _equations[i];
    if (equation.level > level) continue;
    final Value? next;
    if (_valueEquals(value, equation.left)) {
      next = equation.right;
    } else if (_valueEquals(value, equation.right)) {
      next = equation.left;
    } else {
      continue;
    }
    if (next is! VNeutral && next is! VConstr) continue;
    if (_containsValue(visited, next)) continue;
    if (next is VConstr) return next;
    candidate ??= next;
  }
  return candidate;
}

/// True when the two chains share a neutral or a constructor.
///
/// A value on both chains is connected to both compared values by a chain of
/// equations, so transitivity accepts the comparison. Values of other forms
/// are not compared here; the structural dispatch handles them.
bool _chainsIntersect(List<Value> left, List<Value> right) {
  for (final a in left) {
    if (a is! VNeutral && a is! VConstr) continue;
    for (final b in right) {
      if (b is! VNeutral && b is! VConstr) continue;
      if (_valueEquals(a, b)) return true;
    }
  }
  return false;
}

bool _containsValue(List<Value> values, Value value) {
  for (final candidate in values) {
    // Identity alone bounds a walk between two stored equation sides, even if
    // _valueEquals is not reflexive for a value form it does not inspect.
    if (identical(candidate, value) || _valueEquals(candidate, value)) {
      return true;
    }
  }
  return false;
}

/// The constructor an active branch equation identifies with [scrutinee].
///
/// Only an equation carrying a constructor on one side identifies a neutral
/// with that constructor; an equation between two neutrals never fires. The
/// equation is used only when its level is at or below [level], the conversion
/// level of the reduction in progress.
VConstr? _constructorFromEquation(Value scrutinee, int level) {
  for (var i = _equations.length - 1; i >= 0; i--) {
    final equation = _equations[i];
    if (equation.level > level) continue;
    final left = equation.left;
    final right = equation.right;
    if (right is VConstr && _valueEquals(left, scrutinee)) return right;
    if (left is VConstr && _valueEquals(right, scrutinee)) return left;
  }
  return null;
}

/// Definitional equality.
bool conv(Ctx ctx, Value a, Value b) {
  final leftChain = _equationChain(whnfAt(a, ctx.level), ctx.level);
  final rightChain = _equationChain(whnfAt(b, ctx.level), ctx.level);
  if ((leftChain.length > 1 || rightChain.length > 1) &&
      _chainsIntersect(leftChain, rightChain)) {
    return true;
  }
  final left = leftChain.last;
  final right = rightChain.last;
  if (left is VLam && right is VLam) {
    final fresh = VNeutral(NVar(ctx.level), const <Value>[]);
    return conv(ctx, left.body.apply(fresh), right.body.apply(fresh));
  }
  if (left is VLam || right is VLam) {
    final VLam lam = left is VLam ? left : (right as VLam);
    final other = left is VLam ? right : left;
    if (other is VConstr ||
        other is VData ||
        other is VType ||
        other is VProp ||
        other is VSProp ||
        other is VQuot ||
        other is VQuotMk ||
        other is VQuotSound ||
        other is VUnknown ||
        other is VProofType) {
      return false;
    }
    final fresh = VNeutral(NVar(ctx.level), const <Value>[]);
    final opened = apply(other, fresh);
    return conv(ctx, lam.body.apply(fresh), opened);
  }
  if (left is VType && right is VType) {
    return levelEq(left.level, right.level);
  }
  if (left is VProp && right is VProp) return true;
  if (left is VSProp && right is VSProp) return true;
  if (left is VProof && right is VProof) return true;
  if (left is VPi && right is VPi) {
    if (left.implicit != right.implicit) return false;
    if (!conv(ctx, left.domain, right.domain)) return false;
    final fresh = VNeutral(NVar(ctx.level), const <Value>[]);
    return conv(ctx, left.codomain.apply(fresh), right.codomain.apply(fresh));
  }
  if (left is VData && right is VData) {
    if (left.name != right.name ||
        left.args.length != right.args.length ||
        !_levelsEqual(left.levels, right.levels)) {
      return _mismatch(ctx, left, right);
    }
    for (var i = 0; i < left.args.length; i++) {
      if (!conv(ctx, left.args[i], right.args[i])) return false;
    }
    return true;
  }
  if (left is VConstr && right is VConstr) {
    if (left.dataName != right.dataName ||
        left.ctorName != right.ctorName ||
        left.args.length != right.args.length ||
        !_levelsEqual(left.levels, right.levels)) {
      return _mismatch(ctx, left, right);
    }
    final data = ctx.globals.data[left.dataName];
    final ctor =
        data == null ? null : ctx.globals.ctor(left.dataName, left.ctorName);
    if (data == null || ctor == null) {
      for (var i = 0; i < left.args.length; i++) {
        if (!conv(ctx, left.args[i], right.args[i])) return false;
      }
      return true;
    }
    final p = data.paramCount;
    for (var i = 0; i < left.args.length; i++) {
      if (i < p) {
        if (!conv(ctx, left.args[i], right.args[i])) return false;
        continue;
      }
      final j = i - p;
      if (j >= ctor.args.length) {
        if (!conv(ctx, left.args[i], right.args[i])) return false;
        continue;
      }
      final env = Env([
        ...left.args.sublist(0, p),
        ...left.args.sublist(p, p + j),
      ], ctx.globals);
      final argType = eval(ctor.args[j].type, env);
      if (isPropSorted(ctx, argType) || isSPropSorted(ctx, argType)) continue;
      if (!conv(ctx, left.args[i], right.args[i])) return false;
    }
    return true;
  }
  if (left is VQuot && right is VQuot) {
    return conv(ctx, left.carrier, right.carrier) &&
        conv(ctx, left.relation, right.relation) &&
        conv(ctx, left.sort, right.sort);
  }
  if (left is VQuotMk && right is VQuotMk) {
    final sort1 = left.sort;
    final sort2 = right.sort;
    if (sort1 is VProp && sort2 is VProp) return true;
    if (sort1 is VSProp && sort2 is VSProp) return true;
    if (sort1 is VType && sort2 is VType) {
      if (!levelEq(sort1.level, sort2.level)) return false;
      return conv(ctx, left.arg, right.arg);
    }
    return false;
  }
  if (left is VQuotLift && right is VQuotLift) {
    // The compatibility proof is proof-irrelevant.
    return conv(ctx, left.fn, right.fn);
  }
  if (left is VQuotInd && right is VQuotInd) {
    // The injection proof is proof-irrelevant.
    return conv(ctx, left.motive, right.motive);
  }
  if (left is VUnknown && right is VUnknown) return true;
  if (left is VProofType && right is VProofType) return true;
  if (left is VNeutral && right is VNeutral) {
    final leftHead = left.head;
    final rightHead = right.head;
    if (leftHead is NProj || rightHead is NProj) {
      if (leftHead is! NProj || rightHead is! NProj) {
        return _mismatch(ctx, left, right);
      }
      if (leftHead.field != rightHead.field ||
          !conv(ctx, leftHead.expr, rightHead.expr)) {
        return false;
      }
    } else if (leftHead is NQuotLift || rightHead is NQuotLift) {
      if (leftHead is! NQuotLift || rightHead is! NQuotLift) {
        return _mismatch(ctx, left, right);
      }
      // The compatibility proof is proof-irrelevant.
      if (!conv(ctx, leftHead.fn, rightHead.fn)) return false;
    } else if (leftHead is NQuotInd || rightHead is NQuotInd) {
      if (leftHead is! NQuotInd || rightHead is! NQuotInd) {
        return _mismatch(ctx, left, right);
      }
      // The injection proof is proof-irrelevant.
      if (!conv(ctx, leftHead.motive, rightHead.motive)) return false;
    } else if (!_sameHead(leftHead, rightHead)) {
      return _mismatch(ctx, left, right);
    }
    if (left.args.length != right.args.length) {
      return _mismatch(ctx, left, right);
    }
    for (var i = 0; i < left.args.length; i++) {
      if (!conv(ctx, left.args[i], right.args[i])) return false;
    }
    return true;
  }
  if (left is VFun && right is VFun) {
    if (left.def.id != right.def.id ||
        left.spine.length != right.spine.length ||
        !_levelsEqual(left.levels, right.levels)) {
      return _mismatch(ctx, left, right);
    }
    for (var i = 0; i < left.spine.length; i++) {
      if (!conv(ctx, left.spine[i], right.spine[i])) return false;
    }
    return true;
  }
  if (left is VMatch && right is VMatch) {
    // Values use absolute de Bruijn levels. VMatch.level is only the
    // construction context size; it is not a coordinate system. Two matches
    // with the same scrutinee and alpha-equivalent arms convert regardless of
    // their levels. Compare the scrutinees directly (no shift: v1 at level 4
    // and v1 at level 29 are the same absolute value), then align the arm
    // bodies by prepending placeholders to the shorter captured environment.
    // Prepending keeps the tail (innermost) entries at the same de Bruijn
    // index, so no free variable is rewritten to a different variable.
    if (!conv(ctx, left.scrutinee, right.scrutinee)) return false;
    if (left.cases.length != right.cases.length) return false;
    final matchLevel = left.level > right.level ? left.level : right.level;
    for (var i = 0; i < left.cases.length; i++) {
      final a = left.cases[i];
      final b = right.cases[i];
      if (a.ctorName != b.ctorName || a.nBinders != b.nBinders) return false;
      var common = matchLevel;
      if (a.env.locals.length > common) common = a.env.locals.length;
      if (b.env.locals.length > common) common = b.env.locals.length;
      // The binders are abstract, so only freshness relative to the
      // comparison context matters. A match constructed at a shallower level
      // would otherwise bind its pattern variables to in-scope variables.
      if (ctx.level > common) common = ctx.level;
      var envA = padEnvToLevel(a.env, common);
      var envB = padEnvToLevel(b.env, common);
      for (var j = 0; j < a.nBinders; j++) {
        final fresh = VNeutral(NVar(common + j), const <Value>[]);
        envA = envA.extend(fresh);
        envB = envB.extend(fresh);
      }
      if (!conv(ctx, eval(a.body, envA), eval(b.body, envB))) return false;
    }
    if (left.spine.length != right.spine.length) return false;
    for (var i = 0; i < left.spine.length; i++) {
      if (!conv(ctx, left.spine[i], right.spine[i])) return false;
    }
    return true;
  }
  return _mismatch(ctx, left, right);
}

bool _mismatch(Ctx ctx, Value left, Value right) =>
    _equationHolds(left, right, ctx.level) || _irrelevance(ctx, left, right);

bool _equationHolds(Value left, Value right, int level) {
  for (var i = _equations.length - 1; i >= 0; i--) {
    final equation = _equations[i];
    if (equation.level > level) continue;
    if ((_valueEquals(left, equation.left) &&
            _valueEquals(right, equation.right)) ||
        (_valueEquals(left, equation.right) &&
            _valueEquals(right, equation.left))) {
      return true;
    }
  }
  return false;
}

String _equationDiagnostics(int level) {
  final entries = <String>[];
  for (final equation in _equations) {
    if (equation.level > level) continue;
    entries.add(
      '${prettyTerm(quote(equation.left, level))} = '
      '${prettyTerm(quote(equation.right, level))}',
    );
  }
  return entries.isEmpty ? '' : '; equations at $level: ${entries.join(', ')}';
}

bool _valueEquals(Value a, Value b) {
  if (a is VType && b is VType) return levelEq(a.level, b.level);
  if (a is VProp && b is VProp) return true;
  if (a is VSProp && b is VSProp) return true;
  if (a is VProof && b is VProof) return true;
  if (a is VNeutral && b is VNeutral) {
    return _neutralEquals(a.head, b.head) && _valueListsEqual(a.args, b.args);
  }
  if (a is VData && b is VData) {
    return a.name == b.name &&
        _levelsEqual(a.levels, b.levels) &&
        _valueListsEqual(a.args, b.args);
  }
  if (a is VConstr && b is VConstr) {
    return a.dataName == b.dataName &&
        a.ctorName == b.ctorName &&
        _levelsEqual(a.levels, b.levels) &&
        _valueListsEqual(a.args, b.args);
  }
  if (a is VFun && b is VFun) {
    return a.def.id == b.def.id &&
        _levelsEqual(a.levels, b.levels) &&
        _valueListsEqual(a.spine, b.spine);
  }
  if (a is VMatch && b is VMatch) {
    return _valueEquals(a.scrutinee, b.scrutinee) &&
        a.cases.length == b.cases.length &&
        _valueListsEqual(a.spine, b.spine);
  }
  if (a is VQuot && b is VQuot) {
    return _valueEquals(a.carrier, b.carrier) &&
        _valueEquals(a.relation, b.relation) &&
        _valueEquals(a.sort, b.sort);
  }
  if (a is VQuotMk && b is VQuotMk) {
    return _valueEquals(a.arg, b.arg) && _valueEquals(a.sort, b.sort);
  }
  if (a is VQuotLift && b is VQuotLift) {
    return _valueEquals(a.fn, b.fn) && _valueEquals(a.proof, b.proof);
  }
  if (a is VQuotSound && b is VQuotSound) {
    return _valueEquals(a.lhs, b.lhs) &&
        _valueEquals(a.rhs, b.rhs) &&
        _valueEquals(a.proof, b.proof);
  }
  if (a is VQuotInd && b is VQuotInd) {
    return _valueEquals(a.motive, b.motive) && _valueEquals(a.proof, b.proof);
  }
  if (a is VUnknown && b is VUnknown) return true;
  if (a is VProofType && b is VProofType) return true;
  return false;
}

bool _neutralEquals(Neutral a, Neutral b) {
  if (a is NVar && b is NVar) return a.level == b.level;
  if (a is NTop && b is NTop) {
    return a.name == b.name && _levelsEqual(a.levels, b.levels);
  }
  if (a is NProj && b is NProj) {
    return a.field == b.field && _valueEquals(a.expr, b.expr);
  }
  if (a is NRec && b is NRec) {
    return a.dataName == b.dataName &&
        a.motiveSort == b.motiveSort &&
        _listEquals(a.branches, b.branches);
  }
  if (a is NMutualRec && b is NMutualRec) {
    return _listEquals(a.members, b.members) &&
        a.member == b.member &&
        _levelsEqual(a.levels, b.levels);
  }
  if (a is NQuotLift && b is NQuotLift) {
    return _valueEquals(a.fn, b.fn) && _valueEquals(a.proof, b.proof);
  }
  if (a is NQuotInd && b is NQuotInd) {
    return _valueEquals(a.motive, b.motive) && _valueEquals(a.proof, b.proof);
  }
  return false;
}

bool _valueListsEqual(List<Value> a, List<Value> b) {
  if (a.length != b.length) return false;
  for (var i = 0; i < a.length; i++) {
    if (!_valueEquals(a[i], b[i])) return false;
  }
  return true;
}

bool _sameHead(Neutral a, Neutral b) {
  if (a is NVar && b is NVar) return a.level == b.level;
  if (a is NTop && b is NTop) {
    return a.name == b.name && _levelsEqual(a.levels, b.levels);
  }
  if (a is NRec && b is NRec) {
    return a.dataName == b.dataName &&
        a.motiveSort == b.motiveSort &&
        _listEquals(a.branches, b.branches);
  }
  if (a is NMutualRec && b is NMutualRec) {
    return _listEquals(a.members, b.members) &&
        a.member == b.member &&
        _levelsEqual(a.levels, b.levels);
  }
  if (a is NQuotLift && b is NQuotLift) {
    return _valueEquals(a.fn, b.fn) && _valueEquals(a.proof, b.proof);
  }
  if (a is NQuotInd && b is NQuotInd) {
    return _valueEquals(a.motive, b.motive) && _valueEquals(a.proof, b.proof);
  }
  return false;
}

bool _listEquals<T>(List<T> a, List<T> b) {
  if (a.length != b.length) return false;
  for (var i = 0; i < a.length; i++) {
    if (a[i] != b[i]) return false;
  }
  return true;
}

bool _levelsEqual(List<Level> a, List<Level> b) {
  if (a.length != b.length) return false;
  for (var i = 0; i < a.length; i++) {
    if (!levelEq(a[i], b[i])) return false;
  }
  return true;
}

bool _irrelevance(Ctx ctx, Value a, Value b) {
  final typeA = inferValueType(ctx, a);
  if (typeA == null) return false;
  final sortA = proofSortOf(ctx.globals, ctx.level, typeA);
  if (sortA == ProofSort.none) return false;
  final typeB = inferValueType(ctx, b);
  return typeB != null && proofSortOf(ctx.globals, ctx.level, typeB) == sortA;
}

/// Infers enough of a value's type to classify its sort.
Value? inferValueType(Ctx ctx, Value value) => switch (value) {
  VType(:final level) => VType(levelSucc(level)),
  VProp() => const VType(LConst(1)),
  VSProp() => const VType(LConst(1)),
  VUnknown() => null,
  VProofType() => null,
  VData(:final name, :final levels) => _sortOfData(ctx, name, levels),
  VConstr(:final dataName, :final levels, :final args) => _dataType(
    ctx,
    dataName,
    args,
    levels,
  ),
  VProof(:final type) => type,
  VPi(:final codomain) => _inferPiType(ctx, codomain),
  VQuot(:final sort) => sort,
  VQuotMk() => null,
  VQuotLift() => null,
  VQuotSound() => const VProofType(),
  VQuotInd() => null,
  _ => null,
};

Value _inferPiType(Ctx ctx, Closure codomain) {
  final fresh = VNeutral(NVar(ctx.level), const <Value>[]);
  final body = codomain.apply(fresh);
  if (isPropSorted(ctx, body)) return const VProp();
  if (isSPropSorted(ctx, body)) return const VSProp();
  return const VType(LConst(0));
}

Value? _sortOfData(
  Ctx ctx,
  String name, [
  List<Level> levels = const <Level>[],
]) {
  final data = ctx.globals.data[name];
  if (data == null) return null;
  final instantiated =
      levels.length == data.levelParamCount ? data.instantiate(levels) : data;
  return eval(instantiated.sort, Env(const <Value>[], ctx.globals));
}

Value? _dataType(
  Ctx ctx,
  String dataName,
  List<Value> args, [
  List<Level> levels = const <Level>[],
]) {
  final data = ctx.globals.data[dataName];
  if (data == null) return null;
  final p = data.paramCount;
  return VData(
    dataName,
    args.length >= p ? args.sublist(0, p) : args,
    levels: levels,
  );
}

/// True when [type] is a Prop-sorted type.
///
/// The constructor-argument mask uses this predicate together with
/// `isSPropSorted`; a field is skipped when its declared type is `Prop`- or
/// `SProp`-sorted. The proof-irrelevance fallback compares the two proof sorts
/// and fires only when they match, so a `Prop`/`SProp` pair stays unequal.
bool isPropSorted(Ctx ctx, Value type) =>
    proofSortOf(ctx.globals, ctx.level, type) == ProofSort.prop;

/// True when [type] is an SProp-sorted type.
bool isSPropSorted(Ctx ctx, Value type) =>
    proofSortOf(ctx.globals, ctx.level, type) == ProofSort.sprop;

// ---------------------------------------------------------------------------
// Inference.
// ---------------------------------------------------------------------------

/// Infers the type of [term].
Value inferType(Ctx ctx, Term term) => switch (term) {
  TType(:final level) => VType(levelSucc(level)),
  TProp() => const VType(LConst(1)),
  TSProp() => const VType(LConst(1)),
  TBound(:final index) => ctx.types[ctx.types.length - 1 - index],
  TTop(:final name, :final levels) => _inferTop(ctx, name, levels),
  TApp(:final fn, :final arg) => _inferApp(ctx, fn, arg),
  TLam(:final domain, :final body, :final implicit) => _inferLam(
    ctx,
    domain,
    body,
    implicit,
  ),
  TPi(:final domain, :final codomain, :final implicit) => _inferPi(
    ctx,
    domain,
    codomain,
    implicit,
  ),
  TData(:final name, :final args, :final levels) => _inferData(
    ctx,
    name,
    args,
    levels,
  ),
  TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
    _inferConstr(ctx, dataName, ctorName, args, levels),
  TRec(:final dataName, :final motiveSort, :final branches, :final levels) =>
    _inferRec(ctx, dataName, motiveSort, branches, levels),
  TMutualRec(
    :final members,
    :final member,
    :final motiveSorts,
    :final branches,
    :final levels,
  ) =>
    _inferMutualRec(ctx, members, member, motiveSorts, branches, levels),
  TMatch(:final scrutinee, :final motive, :final cases) => _inferMatch(
    ctx,
    scrutinee,
    motive,
    cases,
  ),
  TProj(:final expr, :final field) => _inferProj(ctx, expr, field),
  TQuot(:final carrier, :final relation, :final sort) => _inferQuot(
    ctx,
    carrier,
    relation,
    sort,
  ),
  TQuotMk() =>
    throw const CheckerError(
      'QuotMkInInferMode',
      'CORE 2.4',
      'a quotient injection needs an expected quotient type',
    ),
  TQuotLift() =>
    throw const CheckerError(
      'QuotLiftInInferMode',
      'CORE 2.4',
      'a quotient lift needs an expected function type',
    ),
  TQuotSound() =>
    throw const CheckerError(
      'QuotSoundInInferMode',
      'CORE 2.4',
      'a quotient soundness proof needs an expected equality',
    ),
  TQuotInd() =>
    throw const CheckerError(
      'QuotIndInInferMode',
      'CORE 2.4',
      'a quotient eliminator needs an expected propositional function type',
    ),
};

Value _inferTop(Ctx ctx, String name, List<Level> levels) {
  final def = ctx.globals.defs[name];
  if (def == null) {
    throw CheckerError(
      'UnknownDeclaration',
      'CORE 2.1',
      'no declaration "$name"',
    );
  }
  if (levels.length != def.levelParamCount) {
    throw CheckerError(
      'LevelInstantiationArity',
      'CORE 3',
      'declaration "$name" expects ${def.levelParamCount} level arguments, '
          'got ${levels.length}',
    );
  }
  return eval(
    substituteLevelParams(def.type, levels),
    Env(const <Value>[], ctx.globals),
  );
}

Value _inferApp(Ctx ctx, Term fn, Term arg) {
  final fnType = whnf(inferType(ctx, fn));
  if (fnType is! VPi) {
    throw CheckerError(
      'NotAFunction',
      'CORE 8.2',
      'the function position is not a function',
      left: fn,
    );
  }
  checkType(ctx, arg, fnType.domain);
  final argValue = eval(arg, ctx.env);
  return fnType.codomain.apply(argValue);
}

Value _inferLam(Ctx ctx, Term domain, Term body, bool implicit) {
  final domainType = inferType(ctx, domain);
  if (!isSort(domainType)) {
    throw CheckerError(
      'LambdaDomain',
      'CORE 8.2',
      'the lambda domain is not a sort',
      left: domain,
    );
  }
  final domainValue = eval(domain, ctx.env);
  final inner = ctx.fresh(domainValue);
  final bodyType = inferType(inner, body);
  final quoted = quote(bodyType, inner.level);
  return VPi(domainValue, TermClosure(quoted, ctx.env), implicit: implicit);
}

Value _inferPi(Ctx ctx, Term domain, Term codomain, bool implicit) {
  final domainSort = inferType(ctx, domain);
  if (!isSort(domainSort)) {
    throw CheckerError(
      'PiDomain',
      'CORE 8.1',
      'the Pi domain is not a sort',
      left: domain,
    );
  }
  final domainValue = eval(domain, ctx.env);
  final inner = ctx.fresh(domainValue);
  final codomainSort = inferType(inner, codomain);
  if (!isSort(codomainSort)) {
    throw CheckerError(
      'PiCodomain',
      'CORE 8.1',
      'the Pi codomain is not a sort',
      left: codomain,
    );
  }
  return piSort(domainSort, codomainSort);
}

Value _inferData(Ctx ctx, String name, List<Term> args, List<Level> levels) {
  final rawData = ctx.globals.data[name];
  if (rawData == null) {
    throw CheckerError('UnknownInductive', 'CORE 2.2', 'no inductive "$name"');
  }
  if (levels.length != rawData.levelParamCount) {
    throw CheckerError(
      'LevelInstantiationArity',
      'CORE 3',
      'inductive "$name" expects ${rawData.levelParamCount} level arguments, '
          'got ${levels.length}',
    );
  }
  final data = rawData.instantiate(levels);
  final values = <Value>[];
  final entries = [...data.params, ...data.indices];
  if (args.length != entries.length) {
    throw CheckerError(
      'DataArity',
      'CORE 2.2',
      'inductive "$name" expects ${entries.length} arguments, got '
          '${args.length}',
    );
  }
  var env = ctx.env;
  for (var i = 0; i < args.length; i++) {
    final expected = eval(entries[i].type, env);
    checkType(ctx, args[i], expected);
    final value = eval(args[i], ctx.env);
    values.add(value);
    env = env.extend(value);
  }
  return eval(data.sort, Env(const <Value>[], ctx.globals));
}

Value _inferConstr(
  Ctx ctx,
  String dataName,
  String ctorName,
  List<Term> args,
  List<Level> levels,
) {
  final rawData = ctx.globals.data[dataName];
  final rawCtor = ctx.globals.ctor(dataName, ctorName);
  if (rawData == null || rawCtor == null) {
    throw CheckerError(
      'UnknownConstructor',
      'CORE 2.2',
      'no constructor "$dataName.$ctorName"',
    );
  }
  if (levels.length != rawData.levelParamCount) {
    throw CheckerError(
      'LevelInstantiationArity',
      'CORE 3',
      'inductive "$dataName" expects ${rawData.levelParamCount} level '
          'arguments, got ${levels.length}',
    );
  }
  final data = rawData.instantiate(levels);
  final ctor = data.ctors.firstWhere(
    (c) => c.name == ctorName,
    orElse: () => rawCtor,
  );
  final entries = [
    for (final p in data.params) p,
    for (final a in ctor.args) a,
  ];
  if (args.length != entries.length) {
    throw CheckerError(
      'ConstructorArity',
      'CORE 2.2',
      'constructor "$ctorName" expects ${entries.length} arguments, got '
          '${args.length}',
    );
  }
  final values = <Value>[];
  var env = ctx.env;
  for (var i = 0; i < args.length; i++) {
    final expected = eval(entries[i].type, env);
    checkType(ctx, args[i], expected);
    final value = eval(args[i], ctx.env);
    values.add(value);
    env = env.extend(value);
  }
  final params = values.sublist(0, data.paramCount);
  final specArgs = values.sublist(data.paramCount);
  final resultEnv = Env([...params, ...specArgs], ctx.globals);
  final indices = [
    for (final index in ctor.resultIndices) eval(index, resultEnv),
  ];
  return VData(dataName, [...params, ...indices], levels: levels);
}

Value _inferRec(
  Ctx ctx,
  String dataName,
  Term? motiveSort,
  List<String> branches,
  List<Level> levels,
) {
  final rawData = ctx.globals.data[dataName];
  if (rawData == null) {
    throw CheckerError(
      'UnknownInductive',
      'CORE 2.3',
      'no inductive "$dataName" for a recursor',
    );
  }
  if (levels.length != rawData.levelParamCount) {
    throw CheckerError(
      'LevelInstantiationArity',
      'CORE 3',
      'inductive "$dataName" expects ${rawData.levelParamCount} level '
          'arguments, got ${levels.length}',
    );
  }
  final data = rawData.instantiate(levels);
  return recursorType(data, motiveSort, branches, levels: levels);
}

Value _inferMutualRec(
  Ctx ctx,
  List<String> members,
  String member,
  List<Term?> motiveSorts,
  List<String> branches,
  List<Level> levels,
) {
  final globals = ctx.globals;
  if (globals.blockFor(members) == null) {
    throw CheckerError(
      'UnknownBlock',
      'CORE 2.3',
      'no block record for ${members.join(', ')}',
    );
  }
  if (!members.contains(member)) {
    throw CheckerError(
      'MutualRecursorMember',
      'CORE 2.3',
      'eliminated member "$member" is not in the block member list',
    );
  }
  if (motiveSorts.length != members.length) {
    throw CheckerError(
      'MutualRecursorSorts',
      'CORE 2.3',
      'the motive-sort list has ${motiveSorts.length} entries for '
          '${members.length} block members',
    );
  }
  final rawBlock = <DataDecl>[];
  var expectedLevelCount = 0;
  for (final id in members) {
    final data = globals.data[id];
    if (data == null) {
      throw CheckerError(
        'UnknownInductive',
        'CORE 2.3',
        'no inductive "$id" for a block member',
      );
    }
    rawBlock.add(data);
    expectedLevelCount += data.levelParamCount;
  }
  if (levels.length != expectedLevelCount) {
    throw CheckerError(
      'MutualLevelArity',
      'CORE 3',
      'mutual block ${members.join(', ')} expects $expectedLevelCount level '
          'arguments, got ${levels.length}',
    );
  }
  final block = <DataDecl>[];
  var levelOffset = 0;
  for (final data in rawBlock) {
    final count = data.levelParamCount;
    block.add(
      data.instantiate(levels.sublist(levelOffset, levelOffset + count)),
    );
    levelOffset += count;
  }
  final expectedBranches = [
    for (final data in block)
      for (final ctor in data.ctors) ctor.name,
  ];
  if (branches.length != expectedBranches.length) {
    throw CheckerError(
      'MutualRecursorBranches',
      'CORE 2.3',
      'the branch list has ${branches.length} entries; the block has '
          '${expectedBranches.length} constructors',
    );
  }
  for (var i = 0; i < branches.length; i++) {
    if (branches[i] != expectedBranches[i]) {
      throw CheckerError(
        'MutualRecursorBranches',
        'CORE 2.3',
        'branch ${i + 1} is "${branches[i]}"; the block order is '
            '"${expectedBranches[i]}"',
      );
    }
  }
  return mutualRecursorType(
    rawBlock,
    members.indexOf(member),
    motiveSorts,
    levels: levels,
  );
}

Value _inferMatch(
  Ctx ctx,
  Term scrutinee,
  Term? motive,
  List<MatchCase> cases,
) {
  final scrutineeType = whnf(inferType(ctx, scrutinee));
  if (scrutineeType is! VData) {
    throw const CheckerError(
      'MatchScrutinee',
      'CORE 8.3',
      'the match scrutinee is not an inductive value',
    );
  }
  final rawData = ctx.globals.data[scrutineeType.name];
  if (rawData == null) {
    throw const CheckerError(
      'MatchScrutinee',
      'CORE 8.3',
      'the match scrutinee has no inductive declaration',
    );
  }
  final data = rawData.instantiate(scrutineeType.levels);
  if (motive == null) {
    return _inferNullMotiveMatch(
      ctx,
      data,
      scrutineeType,
      eval(scrutinee, ctx.env),
      cases,
    );
  }
  final motiveValue = eval(motive, ctx.env);
  if (!_functionMotive(motiveValue)) {
    return motiveValue;
  }
  return _matchResultType(
    ctx,
    data,
    scrutineeType,
    motiveValue,
    cases,
    scrutinee,
  );
}

bool _functionMotive(Value value) => value is VLam || value is VFun;

final class _OpenedArm {
  final Ctx ctx;
  final List<Value> values;
  final VConstr ctorValue;

  const _OpenedArm(this.ctx, this.values, this.ctorValue);
}

/// Binds a match arm's constructor arguments at the arm's level.
///
/// The arm body stays a term; its de Bruijn indices are relative to the
/// extended context. Surface `TMatch` arms have no induction-hypothesis
/// binders, so no shift is applied here. The derived-eliminator method
/// expansion owns that shift.
_OpenedArm _openArm(
  Ctx ctx,
  DataDecl data,
  List<Value> params,
  CtorDecl ctor,
  int nBinders,
) {
  if (nBinders != ctor.args.length) {
    throw CheckerError(
      'MatchArmArity',
      'CORE 8.3',
      'match arm "${ctor.name}" binds $nBinders variables, the constructor '
          'has ${ctor.args.length}',
    );
  }
  var armCtx = ctx;
  final values = <Value>[];
  for (var j = 0; j < ctor.args.length; j++) {
    final env = Env([...params, ...values], ctx.globals);
    final argType = eval(ctor.args[j].type, env);
    final fresh = VNeutral(NVar(armCtx.level), const <Value>[]);
    armCtx = armCtx.extend(argType, fresh);
    values.add(fresh);
  }
  return _OpenedArm(
    armCtx,
    values,
    VConstr(data.id, ctor.name, [
      ...params,
      ...values,
    ], levels: data.instantiatedLevels),
  );
}

/// Rejects malformed wildcard arms in a match.
void _validateWildcardArms(List<MatchCase> cases, {String? declaration}) {
  var wildcards = 0;
  for (final arm in cases) {
    if (arm.ctorName != null) continue;
    wildcards++;
    if (arm.nBinders != 0) {
      throw CheckerError(
        'MatchArmArity',
        'CORE 8.3',
        'wildcard match arm binds ${arm.nBinders} variables but the wildcard '
            'expects 0 binders',
        declaration: declaration,
      );
    }
    if (wildcards > 1) {
      throw CheckerError(
        'DuplicateWildcardArm',
        'CORE 8.3',
        'a match has more than one wildcard arm',
        declaration: declaration,
      );
    }
  }
}

Value _inferNullMotiveMatch(
  Ctx ctx,
  DataDecl data,
  VData scrutineeType,
  Value scrutineeValue,
  List<MatchCase> cases,
) {
  if (data.indexCount > 0) {
    throw const CheckerError(
      'NullMotiveInferPosition',
      'CORE 8.3',
      'an indexed match in inference position needs a returning clause',
    );
  }
  _validateWildcardArms(cases);
  final p = data.paramCount;
  final params = scrutineeType.args.sublist(0, p);
  final first = cases.first;
  final checked = <String>{};
  Value result;
  if (first.ctorName == null) {
    result = inferType(ctx, first.body);
    if (_containsLevelAtOrAbove(result, ctx.level) ||
        _mentionsScrutinee(result, scrutineeValue)) {
      throw const CheckerError(
        'NullMotiveDependentResult',
        'CORE 8.3',
        'a null-motive match arm type depends on the scrutinee or its '
            'pattern binders',
      );
    }
  } else {
    final ctor = ctx.globals.ctor(data.id, first.ctorName!)!;
    final opened = _openArm(ctx, data, params, ctor, first.nBinders);
    checked.add(ctor.name);
    result = inferType(opened.ctx, first.body);
    if (_containsLevelAtOrAbove(result, ctx.level) ||
        _mentionsScrutinee(result, scrutineeValue)) {
      throw const CheckerError(
        'NullMotiveDependentResult',
        'CORE 8.3',
        'a null-motive match arm type depends on the scrutinee or its '
            'pattern binders',
      );
    }
  }
  final hasWildcard = cases.any((arm) => arm.ctorName == null);
  for (final arm in cases) {
    if (identical(arm, first)) continue;
    if (arm.ctorName == null) {
      checkType(ctx, arm.body, result);
      continue;
    }
    final ctor = ctx.globals.ctor(data.id, arm.ctorName!);
    if (ctor == null) {
      throw CheckerError(
        'UnknownConstructor',
        'CORE 8.3',
        'match arm names unknown constructor "${arm.ctorName}"',
      );
    }
    checked.add(ctor.name);
    final opened = _openArm(ctx, data, params, ctor, arm.nBinders);
    checkType(opened.ctx, arm.body, result);
  }
  if (!hasWildcard && checked.length != data.ctors.length) {
    throw const CheckerError(
      'NonExhaustiveMatch',
      'CORE 8.3',
      'a null-motive match omits a constructor',
    );
  }
  return result;
}

bool _containsLevelAtOrAbove(Value value, int level) =>
    _containsLevelWhere(value, (candidate) => candidate >= level);

bool _containsLevel(Value value, int target) =>
    _containsLevelWhere(value, (candidate) => candidate == target);

bool _mentionsScrutinee(Value result, Value scrutinee) {
  final head = scrutinee is VNeutral ? scrutinee.head : null;
  if (head is NVar) return _containsLevel(result, head.level);
  return false;
}

bool _containsLevelWhere(
  Value value,
  bool Function(int) test,
) => switch (value) {
  VType() || VProp() || VSProp() || VUnknown() || VProofType() => false,
  VNeutral(:final head, :final args) =>
    _headContainsLevelWhere(head, test) ||
        args.any((arg) => _containsLevelWhere(arg, test)),
  VData(:final args) ||
  VConstr(:final args) => args.any((arg) => _containsLevelWhere(arg, test)),
  VProof(:final type, :final env) =>
    _containsLevelWhere(type, test) ||
        env.locals.any((arg) => _containsLevelWhere(arg, test)),
  VFun(:final spine) => spine.any((arg) => _containsLevelWhere(arg, test)),
  VMatch(:final scrutinee, :final cases, :final spine) =>
    _containsLevelWhere(scrutinee, test) ||
        spine.any((arg) => _containsLevelWhere(arg, test)) ||
        cases.any(
          (arm) =>
              arm.env.locals.any((local) => _containsLevelWhere(local, test)),
        ),
  VLam(:final domain, :final body) =>
    _containsLevelWhere(domain, test) ||
        _containsLevelWhere(
          body.apply(const VNeutral(NVar(100000), <Value>[])),
          test,
        ),
  VPi(:final domain, :final codomain) =>
    _containsLevelWhere(domain, test) ||
        _containsLevelWhere(
          codomain.apply(const VNeutral(NVar(100000), <Value>[])),
          test,
        ),
  VQuot(:final carrier, :final relation, :final sort) =>
    _containsLevelWhere(carrier, test) ||
        _containsLevelWhere(relation, test) ||
        _containsLevelWhere(sort, test),
  VQuotMk(:final arg, :final sort) =>
    _containsLevelWhere(arg, test) || _containsLevelWhere(sort, test),
  VQuotLift(:final fn, :final proof) =>
    _containsLevelWhere(fn, test) || _containsLevelWhere(proof, test),
  VQuotSound(:final lhs, :final rhs, :final proof) =>
    _containsLevelWhere(lhs, test) ||
        _containsLevelWhere(rhs, test) ||
        _containsLevelWhere(proof, test),
  VQuotInd(:final motive, :final proof) =>
    _containsLevelWhere(motive, test) || _containsLevelWhere(proof, test),
};

bool _headContainsLevelWhere(Neutral head, bool Function(int) test) =>
    switch (head) {
      NVar(:final level) => test(level),
      NTop() => false,
      NProj(:final expr) => _containsLevelWhere(expr, test),
      NRec() || NMutualRec() => false,
      NQuotLift(:final fn, :final proof) =>
        _containsLevelWhere(fn, test) || _containsLevelWhere(proof, test),
      NQuotInd(:final motive, :final proof) =>
        _containsLevelWhere(motive, test) || _containsLevelWhere(proof, test),
    };

Value _matchResultType(
  Ctx ctx,
  DataDecl data,
  VData scrutineeType,
  Value motive,
  List<MatchCase> cases,
  Term scrutinee,
) {
  final p = data.paramCount;
  final indices = scrutineeType.args.sublist(p);
  var result = motive;
  for (final index in indices) {
    result = apply(result, index);
  }
  return apply(result, eval(scrutinee, ctx.env));
}

Value _inferProj(Ctx ctx, Term expr, String field) {
  final exprType = whnf(inferType(ctx, expr));
  if (exprType is! VData) {
    throw CheckerError(
      'ProjectionNotRecord',
      'CORE 4.2',
      'the projection expression is not a record value',
      left: expr,
    );
  }
  final data = ctx.globals.data[exprType.name];
  if (data == null) {
    throw CheckerError(
      'UnknownInductive',
      'CORE 4.2',
      'no inductive "${exprType.name}" for a projection',
    );
  }
  final index = data.fieldNames.indexOf(field);
  if (index < 0 || index >= data.ctors.first.args.length) {
    throw CheckerError(
      'UnknownField',
      'CORE 4.2',
      'inductive "${data.id}" has no field "$field"',
      left: expr,
    );
  }
  final ctor = data.ctors.first;
  var env = Env(exprType.args, ctx.globals);
  for (var k = 0; k < index; k++) {
    final previousName = data.fieldNames[k];
    final value =
        previousName == null
            ? VNeutral(NVar(1000 + k), const <Value>[])
            : eval(TProj(expr, previousName), ctx.env);
    env = env.extend(value);
  }
  return eval(ctor.args[index].type, env);
}

// ---------------------------------------------------------------------------
// Quotient typing helpers.
// ---------------------------------------------------------------------------

Value _quotSortValue(Term sort, Env env) {
  final value = eval(sort, env);
  if (value is VType || value is VProp || value is VSProp) return value;
  throw CheckerError(
    'TypeMismatch',
    'CORE 2.4',
    'the stored quotient sort is not a sort',
    left: sort,
    right: quote(value, env.locals.length),
  );
}

bool _sortValuesEqual(Value a, Value b) => switch ((a, b)) {
  (VType(level: final l1), VType(level: final l2)) => levelEq(l1, l2),
  (VProp(), VProp()) => true,
  (VSProp(), VSProp()) => true,
  _ => false,
};

Value _quotRelationType(Value carrier) => VPi(
  carrier,
  FnClosure((_) => VPi(carrier, FnClosure((_) => const VProp()))),
);

Value _quotResultSort(Ctx ctx, Value binderType, Closure codomain) {
  if (codomain is TermClosure) {
    final env = codomain.env;
    final depth = env.locals.length;
    var matches = depth <= ctx.level;
    if (matches) {
      for (var i = 0; i < depth; i++) {
        if (!identical(env.locals[i], ctx.locals[i])) {
          matches = false;
          break;
        }
      }
    }
    if (matches) {
      final prefix = Ctx(
        ctx.types.sublist(0, depth),
        ctx.locals.sublist(0, depth),
        ctx.globals,
      );
      return inferType(prefix.fresh(binderType), codomain.body);
    }
  }
  final q = VNeutral(NVar(ctx.level), const <Value>[]);
  final pq = codomain.apply(q);
  return inferValueType(ctx, pq) ?? const VUnknown();
}

Value _quotLiftCompatibilityType(
  Ctx ctx, {
  required Value carrier,
  required Value relation,
  required Value fn,
  required Value body,
  required Level resultLevel,
}) => VPi(
  carrier,
  FnClosure(
    (x) => VPi(
      carrier,
      FnClosure((y) {
        final relationXY = apply(apply(relation, x), y);
        return VPi(
          relationXY,
          FnClosure(
            (_) => VData(
              _eqId,
              [body, apply(fn, x), apply(fn, y)],
              levels: [resultLevel],
            ),
          ),
        );
      }),
    ),
  ),
);

Value _quotIndProofType(VQuot quot, Closure codomain) =>
    VPi(quot.carrier, FnClosure((a) => codomain.apply(VQuotMk(a, quot.sort))));

({VQuot quot, Value lhs, Value rhs})? _quotSoundShape(Value expected) {
  if (expected is! VData ||
      expected.name != _eqId ||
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
  if (!_sortValuesEqual(lhs.sort, quotSort) ||
      !_sortValuesEqual(rhs.sort, quotSort)) {
    return null;
  }
  if (!levelEq(expected.levels.single, quotSort.level)) return null;
  return (quot: quot, lhs: lhs.arg, rhs: rhs.arg);
}

Value _inferQuot(Ctx ctx, Term carrier, Term relation, Term sort) {
  final carrierType = inferType(ctx, carrier);
  if (!isSort(carrierType)) {
    throw CheckerError(
      'NotAType',
      'CORE 2.4',
      'the quotient carrier is not a type',
      left: carrier,
    );
  }
  final storedSort = _quotSortValue(sort, ctx.env);
  if (!_sortValuesEqual(storedSort, carrierType)) {
    throw CheckerError(
      'TypeMismatch',
      'CORE 2.4',
      'the stored quotient sort does not match the carrier sort',
      left: quote(storedSort, ctx.level),
      right: quote(carrierType, ctx.level),
    );
  }
  final carrierValue = eval(carrier, ctx.env);
  checkType(ctx, relation, _quotRelationType(carrierValue));
  return carrierType;
}

// ---------------------------------------------------------------------------
// Checking.
// ---------------------------------------------------------------------------

/// Checks [term] against [expected].
void checkType(Ctx ctx, Term term, Value expected, {String? declaration}) {
  if (term is TLam) {
    final target = whnf(expected);
    if (target is VPi) {
      final domainType = inferType(ctx, term.domain);
      if (!isSort(domainType)) {
        throw CheckerError(
          'LambdaDomain',
          'CORE 8.2',
          'the lambda domain is not a sort',
          declaration: declaration,
          left: term.domain,
        );
      }
      final domainValue = eval(term.domain, ctx.env);
      if (!conv(ctx, domainValue, target.domain)) {
        throw CheckerError(
          'LambdaDomainMismatch',
          'CORE 8.2',
          'the lambda domain does not convert to the expected domain',
          declaration: declaration,
          left: term.domain,
          right: quote(target.domain, ctx.level),
        );
      }
      if (term.implicit != target.implicit) {
        throw CheckerError(
          'BinderIcity',
          'CORE 8.2',
          'the lambda and expected Pi disagree on binder icity',
          declaration: declaration,
        );
      }
      final fresh = VNeutral(NVar(ctx.level), const <Value>[]);
      final inner = ctx.extend(target.domain, fresh);
      checkType(
        inner,
        term.body,
        target.codomain.apply(fresh),
        declaration: declaration,
      );
      return;
    }
  }
  if (term is TMatch) {
    _checkMatch(ctx, term, expected, declaration: declaration);
    return;
  }
  if (term is TQuotMk) {
    final expectedV = whnf(expected);
    if (expectedV is! VQuot) {
      throw CheckerError(
        'NotAQuotient',
        'CORE 2.4',
        'a quotient injection must check against a quotient type',
        declaration: declaration,
        left: term.arg,
      );
    }
    final storedSort = _quotSortValue(term.sort, ctx.env);
    if (!_sortValuesEqual(storedSort, expectedV.sort)) {
      throw CheckerError(
        'TypeMismatch',
        'CORE 2.4',
        'the stored quotient injection sort does not match the quotient sort',
        declaration: declaration,
        left: quote(storedSort, ctx.level),
        right: quote(expectedV.sort, ctx.level),
      );
    }
    checkType(ctx, term.arg, expectedV.carrier, declaration: declaration);
    return;
  }
  if (term is TQuotLift) {
    final expectedV = whnf(expected);
    if (expectedV is! VPi) {
      throw CheckerError(
        'NotAFunction',
        'CORE 2.4',
        'a quotient lift must check against a function type',
        declaration: declaration,
        left: term.fn,
      );
    }
    final quotV = expectedV.domain;
    if (quotV is! VQuot) {
      throw CheckerError(
        'NotAQuotient',
        'CORE 2.4',
        'the domain of a quotient lift must be a quotient type',
        declaration: declaration,
        left: term.fn,
      );
    }
    final codomain = expectedV.codomain;
    if (codomain is TermClosure && mentionsEnclosingBinder(codomain.body)) {
      throw CheckerError(
        'QuotLiftNeedsConstantResult',
        'CORE 2.4',
        'quotient elimination needs a constant result type',
        declaration: declaration,
        left: term.fn,
      );
    }
    final resultSort = _quotResultSort(ctx, quotV, expectedV.codomain);
    if (resultSort is! VType) {
      throw CheckerError(
        'QuotLiftNeedsTypeResult',
        'CORE 2.4',
        'quotient elimination needs a Type-sorted result',
        declaration: declaration,
        left: term.fn,
      );
    }
    final bodyV = expectedV.codomain.apply(
      VNeutral(NVar(ctx.level), const <Value>[]),
    );
    checkType(
      ctx,
      term.fn,
      VPi(quotV.carrier, FnClosure((_) => bodyV)),
      declaration: declaration,
    );
    final fnValue = eval(term.fn, ctx.env);
    final compat = _quotLiftCompatibilityType(
      ctx,
      carrier: quotV.carrier,
      relation: quotV.relation,
      fn: fnValue,
      body: bodyV,
      resultLevel: resultSort.level,
    );
    try {
      checkType(ctx, term.proof, compat, declaration: declaration);
    } on CheckerError catch (error) {
      if (error.kind == 'TypeMismatch') {
        throw CheckerError(
          'QuotFnNotRespectingRelation',
          'CORE 2.4',
          'the quotient lift function does not respect the relation',
          declaration: declaration,
          left: error.left,
          right: error.right,
        );
      }
      rethrow;
    }
    return;
  }
  if (term is TQuotSound) {
    final expectedV = whnf(expected);
    final shape = _quotSoundShape(expectedV);
    if (shape == null) {
      throw CheckerError(
        'QuotSoundNeedsInjection',
        'CORE 2.4',
        'quotient soundness needs an equality of injections',
        declaration: declaration,
        left: term.proof,
      );
    }
    final lhsV = eval(term.lhs, ctx.env);
    if (!conv(ctx, lhsV, shape.lhs)) {
      throw CheckerError(
        'TypeMismatch',
        'CORE 2.4',
        'the stored left quotient element does not match the equation',
        declaration: declaration,
        left: quote(lhsV, ctx.level),
        right: quote(shape.lhs, ctx.level),
      );
    }
    final rhsV = eval(term.rhs, ctx.env);
    if (!conv(ctx, rhsV, shape.rhs)) {
      throw CheckerError(
        'TypeMismatch',
        'CORE 2.4',
        'the stored right quotient element does not match the equation',
        declaration: declaration,
        left: quote(rhsV, ctx.level),
        right: quote(shape.rhs, ctx.level),
      );
    }
    final witnessType = apply(apply(shape.quot.relation, shape.lhs), shape.rhs);
    checkType(ctx, term.proof, witnessType, declaration: declaration);
    return;
  }
  if (term is TQuotInd) {
    final expectedV = whnf(expected);
    if (expectedV is! VPi) {
      throw CheckerError(
        'NotAFunction',
        'CORE 2.4',
        'a quotient eliminator must check against a function type',
        declaration: declaration,
        left: term.proof,
      );
    }
    final quotV = expectedV.domain;
    if (quotV is! VQuot) {
      throw CheckerError(
        'NotAQuotient',
        'CORE 2.4',
        'the domain of a quotient eliminator must be a quotient type',
        declaration: declaration,
        left: term.proof,
      );
    }
    final resultSort = _quotResultSort(ctx, quotV, expectedV.codomain);
    if (resultSort is! VProp) {
      throw CheckerError(
        'QuotIndNeedsPropResult',
        'CORE 2.4',
        'quotient eliminator needs a propositional result',
        declaration: declaration,
        left: term.proof,
      );
    }
    final motiveV = eval(term.motive, ctx.env);
    final expectedMotiveV = VLam(quotV, expectedV.codomain);
    if (!conv(ctx, motiveV, expectedMotiveV)) {
      throw CheckerError(
        'TypeMismatch',
        'CORE 2.4',
        'the stored quotient motive does not match the expected family',
        declaration: declaration,
        left: quote(motiveV, ctx.level),
        right: quote(expectedMotiveV, ctx.level),
      );
    }
    final proofType = _quotIndProofType(quotV, expectedV.codomain);
    checkType(ctx, term.proof, proofType, declaration: declaration);
    return;
  }
  if (term is TApp) {
    final (head, args) = _unapply(term);
    if (head is TLam && _leadingLambdas(head) >= args.length) {
      var curCtx = ctx;
      var curExpected = expected;
      Term fnTerm = head;
      for (final arg in args) {
        final fn = fnTerm as TLam;
        final domainValue = eval(fn.domain, curCtx.env);
        checkType(ctx, arg, domainValue, declaration: declaration);
        final argValue = eval(arg, ctx.env);
        final binderLevel = curCtx.level;
        curExpected = _substLevel(
          curExpected,
          binderLevel,
          argValue,
          binderLevel,
        );
        curCtx = curCtx.extend(domainValue, argValue);
        fnTerm = fn.body;
      }
      checkType(curCtx, fnTerm, curExpected, declaration: declaration);
      return;
    }
  }
  final actual = inferType(ctx, term);
  if (!subtype(ctx, actual, expected)) {
    throw CheckerError(
      'TypeMismatch',
      'CORE 8.2',
      'the inferred type does not match the expected type at '
          '${prettyTerm(term)}${_equationDiagnostics(ctx.level)}',
      declaration: declaration,
      left: quote(actual, ctx.level),
      right: quote(expected, ctx.level),
    );
  }
}

void _checkMatch(Ctx ctx, TMatch match, Value expected, {String? declaration}) {
  final scrutineeType = whnf(inferType(ctx, match.scrutinee));
  if (scrutineeType is! VData) {
    throw CheckerError(
      'MatchScrutinee',
      'CORE 8.3',
      'the match scrutinee is not an inductive value',
      declaration: declaration,
    );
  }
  final data = ctx.globals.data[scrutineeType.name];
  if (data == null) {
    throw CheckerError(
      'MatchScrutinee',
      'CORE 8.3',
      'the match scrutinee has no inductive declaration',
      declaration: declaration,
    );
  }
  final p = data.paramCount;
  final params = scrutineeType.args.sublist(0, p);
  final indices = scrutineeType.args.sublist(p);
  final scrutineeValue = eval(match.scrutinee, ctx.env);
  Value? motiveValue;
  Value resultType;
  if (match.motive != null) {
    motiveValue = eval(match.motive!, ctx.env);
    if (_functionMotive(motiveValue)) {
      var result = motiveValue;
      for (final index in indices) {
        result = apply(result, index);
      }
      resultType = apply(result, scrutineeValue);
    } else {
      resultType = motiveValue;
    }
  } else {
    resultType = expected;
  }
  _validateWildcardArms(match.cases, declaration: declaration);
  final seen = <String>{};
  final hasWildcard = match.cases.any((arm) => arm.ctorName == null);
  for (final arm in match.cases) {
    if (arm.ctorName == null) {
      checkType(ctx, arm.body, resultType, declaration: declaration);
      continue;
    }
    final ctor = ctx.globals.ctor(data.id, arm.ctorName!);
    if (ctor == null) {
      throw CheckerError(
        'UnknownConstructor',
        'CORE 8.3',
        'match arm names unknown constructor "${arm.ctorName}"',
        declaration: declaration,
      );
    }
    seen.add(ctor.name);
    if (arm.nBinders != ctor.args.length) {
      throw CheckerError(
        'MatchArmArity',
        'CORE 8.3',
        'match arm "${ctor.name}" binds ${arm.nBinders} variables, the '
            'constructor has ${ctor.args.length}',
        declaration: declaration,
      );
    }
    final opened = _openArm(ctx, data, params, ctor, arm.nBinders);
    final armCtx = opened.ctx;
    final armValues = opened.values;
    final ctorValue = opened.ctorValue;
    final equationLevel = armCtx.level;
    final equations = <_Equation>[
      _Equation(scrutineeValue, ctorValue, equationLevel),
    ];
    if (scrutineeValue is VConstr &&
        scrutineeValue.ctorName == ctorValue.ctorName) {
      final count =
          scrutineeValue.args.length < ctorValue.args.length
              ? scrutineeValue.args.length
              : ctorValue.args.length;
      for (var i = 0; i < count; i++) {
        equations.add(
          _Equation(scrutineeValue.args[i], ctorValue.args[i], equationLevel),
        );
      }
    }
    // The index equation r(C)_j = i_j, with the constructor's result index
    // evaluated under the arm's pattern binders.
    final resultEnv = Env([...params, ...armValues], ctx.globals);
    for (var j = 0; j < ctor.resultIndices.length && j < indices.length; j++) {
      _addInjectiveEquation(
        equations,
        eval(ctor.resultIndices[j], resultEnv),
        indices[j],
        equationLevel,
      );
    }
    _pushEquations(equations);
    try {
      Value armExpected;
      if (motiveValue != null && _functionMotive(motiveValue)) {
        final env = Env([...params, ...armValues], ctx.globals);
        final resultIndices = [
          for (final index in ctor.resultIndices) eval(index, env),
        ];
        var result = motiveValue;
        for (final index in resultIndices) {
          result = apply(result, index);
        }
        armExpected = apply(result, ctorValue);
      } else if (motiveValue != null) {
        // Present type motive: lift the expected type across the arm's
        // pattern binders, then refine it with this constructor pattern.
        final shifted = _shiftExpectedAcrossArm(
          armCtx,
          resultType,
          ctor.args.length,
        );
        armExpected = _substVar(
          shifted,
          scrutineeValue,
          ctorValue,
          armCtx.level,
        );
      } else {
        // Null motive in a checking position: the expected type is the
        // result. Lift it across the arm's pattern binders.
        armExpected = _shiftExpectedAcrossArm(
          armCtx,
          resultType,
          ctor.args.length,
        );
      }
      checkType(armCtx, arm.body, armExpected, declaration: declaration);
    } finally {
      _popEquations(equations.length);
    }
  }
  // Omitted branches must clash by constructor head. A wildcard arm covers
  // every uncovered non-clashing constructor.
  if (!hasWildcard) {
    for (final ctor in data.ctors) {
      if (seen.contains(ctor.name)) continue;
      if (!_omittedBranchClashes(ctx, data, ctor, params, indices)) {
        throw CheckerError(
          'NonExhaustiveMatch',
          'CORE 2.3',
          'constructor "${ctor.name}" is omitted but its result indices do not '
              'clash with the scrutinee indices',
          declaration: declaration,
        );
      }
    }
  }
}

/// Adds `left ≡ right` and, when both are the same constructor, the argument
/// equations by constructor injectivity.
void _addInjectiveEquation(
  List<_Equation> equations,
  Value left,
  Value right,
  int level,
) {
  equations.add(_Equation(left, right, level));
  if (left is! VConstr ||
      right is! VConstr ||
      left.dataName != right.dataName ||
      left.ctorName != right.ctorName) {
    return;
  }
  final count =
      left.args.length < right.args.length
          ? left.args.length
          : right.args.length;
  for (var i = 0; i < count; i++) {
    _addInjectiveEquation(equations, left.args[i], right.args[i], level);
  }
}

/// Re-bases [expected] at the arm's level across its pattern binders.
///
/// The value is re-based directly; no term is quoted and no arm body is
/// evaluated. Captured environments are padded at the front, which keeps their
/// tail de Bruijn indices on the same absolute values, and every match is
/// recorded at the arm level.
Value _shiftExpectedAcrossArm(Ctx armCtx, Value expected, int binders) {
  if (binders == 0) return expected;
  return reliftValue(expected, armCtx.level);
}

bool _omittedBranchClashes(
  Ctx ctx,
  DataDecl data,
  CtorDecl ctor,
  List<Value> params,
  List<Value> indices,
) {
  var current = Env(params, ctx.globals);
  final argValues = <Value>[];
  for (var j = 0; j < ctor.args.length; j++) {
    final fresh = VNeutral(NVar(ctx.level + j), const <Value>[]);
    argValues.add(fresh);
    current = current.extend(fresh);
  }
  for (var k = 0; k < ctor.resultIndices.length; k++) {
    final ctorIndex = whnf(eval(ctor.resultIndices[k], current));
    final actual = whnf(indices[k]);
    if (ctorIndex is VConstr && actual is VConstr) {
      if (ctorIndex.ctorName != actual.ctorName) return true;
    }
  }
  return false;
}

Value _substVar(Value value, Value target, Value replacement, int level) {
  if (target is VNeutral && target.head is NVar) {
    return _substLevel(value, (target.head as NVar).level, replacement, level);
  }
  return value;
}

/// Whether [value] can read the absolute de Bruijn level [target].
///
/// The walk is conservative. A value the checker cannot inspect reports true,
/// so the substitution keeps its eager path instead of guessing. Shared values
/// are visited once.
bool _mayReadLevel(Value value, int target, Set<Object> seen) {
  if (!seen.add(value)) return false;
  switch (value) {
    case VType() || VProp() || VSProp() || VUnknown() || VProofType():
      return false;
    case VProof():
      return true;
    case VNeutral(:final head, :final args):
      for (final arg in args) {
        if (_mayReadLevel(arg, target, seen)) return true;
      }
      return switch (head) {
        NVar(:final level) => level == target,
        NProj(:final expr) => _mayReadLevel(expr, target, seen),
        NRec() || NMutualRec() => true,
        NTop() => false,
        NQuotLift(:final fn, :final proof) =>
          _mayReadLevel(fn, target, seen) || _mayReadLevel(proof, target, seen),
        NQuotInd(:final motive, :final proof) =>
          _mayReadLevel(motive, target, seen) ||
              _mayReadLevel(proof, target, seen),
      };
    case VData(:final args):
      for (final arg in args) {
        if (_mayReadLevel(arg, target, seen)) return true;
      }
      return false;
    case VConstr(:final args):
      for (final arg in args) {
        if (_mayReadLevel(arg, target, seen)) return true;
      }
      return false;
    case VFun(:final spine):
      for (final arg in spine) {
        if (_mayReadLevel(arg, target, seen)) return true;
      }
      return false;
    case VMatch(:final scrutinee, :final cases, :final spine):
      if (_mayReadLevel(scrutinee, target, seen)) return true;
      for (final arg in spine) {
        if (_mayReadLevel(arg, target, seen)) return true;
      }
      for (final arm in cases) {
        for (final local in arm.env.locals) {
          if (_mayReadLevel(local, target, seen)) return true;
        }
        if (_termMayReadLevel(
          arm.body,
          0,
          arm.env,
          arm.nBinders,
          target,
          seen,
        )) {
          return true;
        }
      }
      return false;
    case VLam(:final domain, :final body):
      return _mayReadLevel(domain, target, seen) ||
          _closureMayReadLevel(body, target, seen);
    case VPi(:final domain, :final codomain):
      return _mayReadLevel(domain, target, seen) ||
          _closureMayReadLevel(codomain, target, seen);
    case VQuot(:final carrier, :final relation, :final sort):
      return _mayReadLevel(carrier, target, seen) ||
          _mayReadLevel(relation, target, seen) ||
          _mayReadLevel(sort, target, seen);
    case VQuotMk(:final arg, :final sort):
      return _mayReadLevel(arg, target, seen) ||
          _mayReadLevel(sort, target, seen);
    case VQuotLift(:final fn, :final proof):
      return _mayReadLevel(fn, target, seen) ||
          _mayReadLevel(proof, target, seen);
    case VQuotSound(:final lhs, :final rhs, :final proof):
      return _mayReadLevel(lhs, target, seen) ||
          _mayReadLevel(rhs, target, seen) ||
          _mayReadLevel(proof, target, seen);
    case VQuotInd(:final motive, :final proof):
      return _mayReadLevel(motive, target, seen) ||
          _mayReadLevel(proof, target, seen);
  }
}

/// Whether [term] can read [target] when evaluated in [env].
///
/// [extra] counts the binders the consumer adds above [env], for a closure body
/// or a match arm. A bound index below [depth] names one of the term's own
/// binders. A free index names one of the [extra] binders or an entry of [env];
/// an entry is followed into the value it holds.
bool _termMayReadLevel(
  Term term,
  int depth,
  Env env,
  int extra,
  int target,
  Set<Object> seen,
) {
  switch (term) {
    case TType() || TProp() || TSProp() || TTop():
      return false;
    case TBound(:final index):
      if (index < depth) return false;
      final outer = index - depth;
      final position = env.locals.length + extra - 1 - outer;
      if (position < 0 || position >= env.locals.length + extra) return true;
      if (position >= env.locals.length) return position == target;
      return _mayReadLevel(env.locals[position], target, seen);
    case TApp(:final fn, :final arg):
      return _termMayReadLevel(fn, depth, env, extra, target, seen) ||
          _termMayReadLevel(arg, depth, env, extra, target, seen);
    case TLam(:final domain, :final body):
      return _termMayReadLevel(domain, depth, env, extra, target, seen) ||
          _termMayReadLevel(body, depth + 1, env, extra, target, seen);
    case TPi(:final domain, :final codomain):
      return _termMayReadLevel(domain, depth, env, extra, target, seen) ||
          _termMayReadLevel(codomain, depth + 1, env, extra, target, seen);
    case TData(:final args):
      for (final arg in args) {
        if (_termMayReadLevel(arg, depth, env, extra, target, seen)) {
          return true;
        }
      }
      return false;
    case TConstr(:final args):
      for (final arg in args) {
        if (_termMayReadLevel(arg, depth, env, extra, target, seen)) {
          return true;
        }
      }
      return false;
    case TRec(:final motiveSort):
      return motiveSort != null &&
          _termMayReadLevel(motiveSort, depth, env, extra, target, seen);
    case TMutualRec(:final motiveSorts):
      for (final sort in motiveSorts) {
        if (sort != null &&
            _termMayReadLevel(sort, depth, env, extra, target, seen)) {
          return true;
        }
      }
      return false;
    case TMatch(:final scrutinee, :final motive, :final cases):
      if (_termMayReadLevel(scrutinee, depth, env, extra, target, seen)) {
        return true;
      }
      if (motive != null &&
          _termMayReadLevel(motive, depth, env, extra, target, seen)) {
        return true;
      }
      for (final c in cases) {
        if (_termMayReadLevel(
          c.body,
          depth + c.nBinders,
          env,
          extra,
          target,
          seen,
        )) {
          return true;
        }
      }
      return false;
    case TProj(:final expr):
      return _termMayReadLevel(expr, depth, env, extra, target, seen);
    case TQuot(:final carrier, :final relation, :final sort):
      return _termMayReadLevel(carrier, depth, env, extra, target, seen) ||
          _termMayReadLevel(relation, depth, env, extra, target, seen) ||
          _termMayReadLevel(sort, depth, env, extra, target, seen);
    case TQuotMk(:final arg, :final sort):
      return _termMayReadLevel(arg, depth, env, extra, target, seen) ||
          _termMayReadLevel(sort, depth, env, extra, target, seen);
    case TQuotLift(:final fn, :final proof):
      return _termMayReadLevel(fn, depth, env, extra, target, seen) ||
          _termMayReadLevel(proof, depth, env, extra, target, seen);
    case TQuotSound(:final lhs, :final rhs, :final proof):
      return _termMayReadLevel(lhs, depth, env, extra, target, seen) ||
          _termMayReadLevel(rhs, depth, env, extra, target, seen) ||
          _termMayReadLevel(proof, depth, env, extra, target, seen);
    case TQuotInd(:final motive, :final proof):
      return _termMayReadLevel(motive, depth, env, extra, target, seen) ||
          _termMayReadLevel(proof, depth, env, extra, target, seen);
  }
}

/// Whether [closure] can read [target].
///
/// A term closure is inspected term by term. A function closure is opaque; it
/// reports true, and the substitution opens it the way it always has. The
/// exported values built by evaluation are term closures, so the bound covers
/// them and an opaque closure only costs the old path.
bool _closureMayReadLevel(Closure closure, int target, Set<Object> seen) {
  if (closure is TermClosure) {
    return _termMayReadLevel(closure.body, 0, closure.env, 1, target, seen);
  }
  return true;
}

/// The number of value nodes the level substitution has visited.
///
/// A test resets it before a measurement and reads it after. The occurrence
/// check that skips a binder is not counted.
int debugSubstitutionVisits = 0;

/// Substitutes [replacement] for the value at [targetLevel] in [value].
///
/// A test hook: the checker calls the substitution directly.
Value debugSubstituteAt(
  Value value,
  int targetLevel,
  Value replacement,
  int level,
) => _substLevel(value, targetLevel, replacement, level);

/// Returns [value] with [replacement] substituted for the value at
/// [targetLevel].
///
/// A binder is skipped when its body and captured environment cannot read
/// [targetLevel]. Skipping is sound because the closure keeps the same term and
/// environment: applying it evaluates the same term with the same captured
/// values, and the substitution would have replaced nothing in either. A binder
/// that can read the target is opened and substituted as before.
Value _substLevel(Value value, int targetLevel, Value replacement, int level) {
  debugSubstitutionVisits++;
  switch (value) {
    case VType() || VProp() || VSProp() || VUnknown() || VProofType():
      return value;
    case VNeutral(:final head, :final args):
      final newArgs = [
        for (final arg in args)
          _substLevel(arg, targetLevel, replacement, level),
      ];
      if (head is NVar && head.level == targetLevel) {
        var result = replacement;
        for (final arg in newArgs) {
          result = apply(result, arg);
        }
        return result;
      }
      if (head is NProj) {
        return VNeutral(
          NProj(
            _substLevel(head.expr, targetLevel, replacement, level),
            head.field,
          ),
          newArgs,
        );
      }
      if (head is NQuotLift) {
        return VNeutral(
          NQuotLift(
            _substLevel(head.fn, targetLevel, replacement, level),
            _substLevel(head.proof, targetLevel, replacement, level),
          ),
          newArgs,
        );
      }
      if (head is NQuotInd) {
        return VNeutral(
          NQuotInd(
            _substLevel(head.motive, targetLevel, replacement, level),
            _substLevel(head.proof, targetLevel, replacement, level),
          ),
          newArgs,
        );
      }
      return VNeutral(head, newArgs);
    case VData(:final name, :final args, :final levels):
      return VData(name, [
        for (final arg in args)
          _substLevel(arg, targetLevel, replacement, level),
      ], levels: levels);
    case VConstr(:final dataName, :final ctorName, :final args, :final levels):
      return VConstr(dataName, ctorName, [
        for (final arg in args)
          _substLevel(arg, targetLevel, replacement, level),
      ], levels: levels);
    case VProof(:final type, :final term, :final env):
      return VProof(
        _substLevel(type, targetLevel, replacement, level),
        term,
        Env([
          for (final value in env.locals)
            _substLevel(value, targetLevel, replacement, level),
        ], env.globals),
      );
    case VFun(:final def, :final spine, :final levels):
      return VFun(def, [
        for (final arg in spine)
          _substLevel(arg, targetLevel, replacement, level),
      ], levels: levels);
    case VMatch(
      :final scrutinee,
      :final cases,
      :final spine,
      level: final matchLevel,
    ):
      return VMatch(
        _substLevel(scrutinee, targetLevel, replacement, level),
        [
          for (final arm in cases)
            VMatchArm(
              arm.ctorName,
              arm.nBinders,
              arm.body,
              Env([
                for (final value in arm.env.locals)
                  _substLevel(value, targetLevel, replacement, level),
              ], arm.env.globals),
            ),
        ],
        level: matchLevel,
        spine: [
          for (final arg in spine)
            _substLevel(arg, targetLevel, replacement, level),
        ],
      );
    case VLam(:final domain, :final body, :final implicit):
      final newDomain = _substLevel(domain, targetLevel, replacement, level);
      if (!_closureMayReadLevel(body, targetLevel, Set<Object>.identity())) {
        return VLam(newDomain, body, implicit: implicit);
      }
      final fresh = VNeutral(NVar(level), const <Value>[]);
      final opened = _substLevel(
        body.apply(fresh),
        targetLevel,
        replacement,
        level + 1,
      );
      return VLam(
        newDomain,
        FnClosure((arg) => _substLevel(opened, level, arg, level)),
        implicit: implicit,
      );
    case VPi(:final domain, :final codomain, :final implicit):
      final newDomain = _substLevel(domain, targetLevel, replacement, level);
      if (!_closureMayReadLevel(
        codomain,
        targetLevel,
        Set<Object>.identity(),
      )) {
        return VPi(newDomain, codomain, implicit: implicit);
      }
      final fresh = VNeutral(NVar(level), const <Value>[]);
      final opened = _substLevel(
        codomain.apply(fresh),
        targetLevel,
        replacement,
        level + 1,
      );
      return VPi(
        newDomain,
        FnClosure((arg) => _substLevel(opened, level, arg, level)),
        implicit: implicit,
      );
    case VQuot(:final carrier, :final relation, :final sort):
      return VQuot(
        _substLevel(carrier, targetLevel, replacement, level),
        _substLevel(relation, targetLevel, replacement, level),
        _substLevel(sort, targetLevel, replacement, level),
      );
    case VQuotMk(:final arg, :final sort):
      return VQuotMk(
        _substLevel(arg, targetLevel, replacement, level),
        _substLevel(sort, targetLevel, replacement, level),
      );
    case VQuotLift(:final fn, :final proof):
      return VQuotLift(
        _substLevel(fn, targetLevel, replacement, level),
        _substLevel(proof, targetLevel, replacement, level),
      );
    case VQuotSound(:final lhs, :final rhs, :final proof):
      return VQuotSound(
        _substLevel(lhs, targetLevel, replacement, level),
        _substLevel(rhs, targetLevel, replacement, level),
        _substLevel(proof, targetLevel, replacement, level),
      );
    case VQuotInd(:final motive, :final proof):
      return VQuotInd(
        _substLevel(motive, targetLevel, replacement, level),
        _substLevel(proof, targetLevel, replacement, level),
      );
  }
}

// ---------------------------------------------------------------------------
// Recursor types.
// ---------------------------------------------------------------------------

/// The full Pi type of a derived eliminator.
Value recursorType(
  DataDecl data,
  Term? motiveSort,
  List<String> branches, {
  List<Level>? levels,
}) {
  final used =
      levels != null && data.levelParamCount == levels.length
          ? data.instantiate(levels)
          : data;
  final globals = _globalsFromActive();
  final env = Env(const <Value>[], globals);
  return _buildRecursor(
    used,
    motiveSort,
    branches,
    const <Value>[],
    null,
    const <Value>[],
    const <Value>[],
    env,
  );
}

Globals _globalsFromActive() => activeGlobals();

Value _buildRecursor(
  DataDecl data,
  Term? motiveSort,
  List<String> branches,
  List<Value> params,
  Value? motive,
  List<Value> indices,
  List<Value> methods,
  Env env,
) {
  if (params.length < data.paramCount) {
    final i = params.length;
    final domain = eval(data.params[i].type, env);
    return VPi(
      domain,
      FnClosure(
        (value) => _buildRecursor(
          data,
          motiveSort,
          branches,
          [...params, value],
          motive,
          indices,
          methods,
          Env([...params, value], env.globals),
        ),
      ),
      implicit: data.params[i].implicit,
    );
  }
  if (motive == null) {
    final motiveType = _motiveType(data, motiveSort, params);
    return VPi(
      motiveType,
      FnClosure(
        (value) => _buildRecursor(
          data,
          motiveSort,
          branches,
          params,
          value,
          indices,
          methods,
          env,
        ),
      ),
    );
  }
  if (indices.length < data.indexCount) {
    final i = indices.length;
    final domain = eval(
      data.indices[i].type,
      Env([...params, ...indices], env.globals),
    );
    return VPi(
      domain,
      FnClosure(
        (value) => _buildRecursor(
          data,
          motiveSort,
          branches,
          params,
          motive,
          [...indices, value],
          methods,
          Env([...params, ...indices, value], env.globals),
        ),
      ),
      implicit: data.indices[i].implicit,
    );
  }
  if (methods.length < branches.length) {
    final ctorName = branches[methods.length];
    final ctor = data.ctors.firstWhere(
      (c) => c.name == ctorName,
      orElse:
          () =>
              throw CheckerError(
                'UnknownBranch',
                'CORE 2.3',
                'recursor names branch "$ctorName" which is not a constructor',
              ),
    );
    final methodType = _methodType(data, ctor, params, motive);
    return VPi(
      methodType,
      FnClosure(
        (value) => _buildRecursor(
          data,
          motiveSort,
          branches,
          params,
          motive,
          indices,
          [...methods, value],
          env,
        ),
      ),
    );
  }
  final scrutineeType = VData(data.id, [
    ...params,
    ...indices,
  ], levels: data.instantiatedLevels);
  return VPi(
    scrutineeType,
    FnClosure((scrutinee) => _applyMotive(motive, indices, scrutinee)),
  );
}

Value _motiveType(DataDecl data, Term? motiveSort, List<Value> params) {
  final globals = _globalsFromActive();
  final sort = eval(motiveSort ?? data.sort, Env(params, globals));
  return _buildMotiveIndices(data, params, const <Value>[], sort);
}

/// The full Pi type of a combined block eliminator.
///
/// The shape is derived from the member declarations. Shared telescopes keep
/// the original outer parameter prefix; differing telescopes use one motive
/// and method telescope per owner.
Value mutualRecursorType(
  List<DataDecl> block,
  int memberIndex,
  List<Term?> motiveSorts, {
  List<Level>? levels,
}) {
  final sharedShape = hasSharedMutualParams(block);
  final usedBlock = <DataDecl>[];
  var offset = 0;
  for (final data in block) {
    final count = data.levelParamCount;
    if (levels != null &&
        levels.length >= offset + count &&
        data.instantiatedLevels.isEmpty) {
      usedBlock.add(data.instantiate(levels.sublist(offset, offset + count)));
    } else {
      usedBlock.add(data);
    }
    offset += count;
  }
  final branches = [
    for (final data in usedBlock)
      for (final ctor in data.ctors) ctor.name,
  ];
  return _buildMutualRecursor(
    usedBlock,
    memberIndex,
    branches,
    motiveSorts,
    const <Value>[],
    const <Value>[],
    const <Value>[],
    const <Value>[],
    sharedShape: sharedShape,
  );
}

Value _buildMutualRecursor(
  List<DataDecl> block,
  int memberIndex,
  List<String> branches,
  List<Term?> motiveSorts,
  List<Value> params,
  List<Value> motives,
  List<Value> indices,
  List<Value> methods, {
  bool? sharedShape,
}) {
  final isShared = sharedShape ?? hasSharedMutualParams(block);
  if (!isShared) {
    return _buildMutualRecursorPerMember(
      block,
      memberIndex,
      branches,
      motiveSorts,
      params,
      motives,
      indices,
      methods,
    );
  }
  final globals = _globalsFromActive();
  final shared = block.first;
  if (params.length < shared.paramCount) {
    final i = params.length;
    final domain = eval(shared.params[i].type, Env(params, globals));
    return VPi(
      domain,
      FnClosure(
        (value) => _buildMutualRecursor(
          block,
          memberIndex,
          branches,
          motiveSorts,
          [...params, value],
          motives,
          indices,
          methods,
          sharedShape: isShared,
        ),
      ),
      implicit: shared.params[i].implicit,
    );
  }
  if (motives.length < block.length) {
    final i = motives.length;
    final motiveType = _motiveType(block[i], motiveSorts[i], params);
    return VPi(
      motiveType,
      FnClosure(
        (value) => _buildMutualRecursor(
          block,
          memberIndex,
          branches,
          motiveSorts,
          params,
          [...motives, value],
          indices,
          methods,
          sharedShape: isShared,
        ),
      ),
    );
  }
  final eliminated = block[memberIndex];
  if (indices.length < eliminated.indexCount) {
    final i = indices.length;
    final domain = eval(
      eliminated.indices[i].type,
      Env([...params, ...indices], globals),
    );
    return VPi(
      domain,
      FnClosure(
        (value) => _buildMutualRecursor(
          block,
          memberIndex,
          branches,
          motiveSorts,
          params,
          motives,
          [...indices, value],
          methods,
          sharedShape: isShared,
        ),
      ),
      implicit: eliminated.indices[i].implicit,
    );
  }
  if (methods.length < branches.length) {
    final global = methods.length;
    var offset = 0;
    var ownerIndex = -1;
    CtorDecl? ctor;
    for (var i = 0; i < block.length && ctor == null; i++) {
      final data = block[i];
      if (global < offset + data.ctors.length) {
        ownerIndex = i;
        ctor = data.ctors[global - offset];
      }
      offset += data.ctors.length;
    }
    if (ctor == null || ownerIndex < 0) {
      throw CheckerError(
        'UnknownBranch',
        'CORE 2.3',
        'mutual recursor method $global is outside the constructor list',
      );
    }
    final methodType = _mutualMethodType(
      block,
      ownerIndex,
      ctor,
      params,
      motives,
    );
    return VPi(
      methodType,
      FnClosure(
        (value) => _buildMutualRecursor(
          block,
          memberIndex,
          branches,
          motiveSorts,
          params,
          motives,
          indices,
          [...methods, value],
          sharedShape: isShared,
        ),
      ),
    );
  }
  return VPi(
    VData(eliminated.id, [
      ...params,
      ...indices,
    ], levels: eliminated.instantiatedLevels),
    FnClosure(
      (scrutinee) => _applyMotive(motives[memberIndex], indices, scrutinee),
    ),
  );
}

/// Builds the per-member shape: motives and methods first, then the
/// eliminated member's own parameters, indices, and scrutinee.
Value _buildMutualRecursorPerMember(
  List<DataDecl> block,
  int memberIndex,
  List<String> branches,
  List<Term?> motiveSorts,
  List<Value> params,
  List<Value> motives,
  List<Value> indices,
  List<Value> methods,
) {
  final globals = _globalsFromActive();
  if (motives.length < block.length) {
    final i = motives.length;
    return VPi(
      _buildPerMemberMotive(block[i], motiveSorts[i]),
      FnClosure(
        (value) => _buildMutualRecursor(
          block,
          memberIndex,
          branches,
          motiveSorts,
          params,
          [...motives, value],
          indices,
          methods,
          sharedShape: false,
        ),
      ),
    );
  }
  if (methods.length < branches.length) {
    final global = methods.length;
    var offset = 0;
    var ownerIndex = -1;
    CtorDecl? ctor;
    for (var i = 0; i < block.length && ctor == null; i++) {
      final data = block[i];
      if (global < offset + data.ctors.length) {
        ownerIndex = i;
        ctor = data.ctors[global - offset];
      }
      offset += data.ctors.length;
    }
    if (ctor == null || ownerIndex < 0) {
      throw CheckerError(
        'UnknownBranch',
        'CORE 2.3',
        'mutual recursor method $global is outside the constructor list',
      );
    }
    final methodType = _mutualMethodType(
      block,
      ownerIndex,
      ctor,
      params,
      motives,
      sharedShape: false,
    );
    return VPi(
      methodType,
      FnClosure(
        (value) => _buildMutualRecursor(
          block,
          memberIndex,
          branches,
          motiveSorts,
          params,
          motives,
          indices,
          [...methods, value],
          sharedShape: false,
        ),
      ),
    );
  }
  final eliminated = block[memberIndex];
  if (params.length < eliminated.paramCount) {
    final i = params.length;
    final domain = eval(eliminated.params[i].type, Env(params, globals));
    return VPi(
      domain,
      FnClosure(
        (value) => _buildMutualRecursor(
          block,
          memberIndex,
          branches,
          motiveSorts,
          [...params, value],
          motives,
          indices,
          methods,
          sharedShape: false,
        ),
      ),
      implicit: eliminated.params[i].implicit,
    );
  }
  if (indices.length < eliminated.indexCount) {
    final i = indices.length;
    final domain = eval(
      eliminated.indices[i].type,
      Env([...params, ...indices], globals),
    );
    return VPi(
      domain,
      FnClosure(
        (value) => _buildMutualRecursor(
          block,
          memberIndex,
          branches,
          motiveSorts,
          params,
          motives,
          [...indices, value],
          methods,
          sharedShape: false,
        ),
      ),
      implicit: eliminated.indices[i].implicit,
    );
  }
  return VPi(
    VData(eliminated.id, [
      ...params,
      ...indices,
    ], levels: eliminated.instantiatedLevels),
    FnClosure(
      (scrutinee) => _applyMutualMotivePerMember(motives[memberIndex], [
        ...params,
        ...indices,
      ], scrutinee),
    ),
  );
}

/// Builds one motive with its owner's parameters and indices inside the
/// motive type, rather than in an outer shared parameter prefix.
Value _buildPerMemberMotive(
  DataDecl data,
  Term? motiveSort, [
  List<Value> params = const <Value>[],
  List<Value> indices = const <Value>[],
]) {
  final globals = _globalsFromActive();
  if (params.length < data.paramCount) {
    final i = params.length;
    final domain = eval(data.params[i].type, Env(params, globals));
    return VPi(
      domain,
      FnClosure(
        (value) => _buildPerMemberMotive(data, motiveSort, [
          ...params,
          value,
        ], indices),
      ),
      implicit: data.params[i].implicit,
    );
  }
  if (indices.length < data.indexCount) {
    final i = indices.length;
    final domain = eval(
      data.indices[i].type,
      Env([...params, ...indices], globals),
    );
    return VPi(
      domain,
      FnClosure(
        (value) => _buildPerMemberMotive(data, motiveSort, params, [
          ...indices,
          value,
        ]),
      ),
      implicit: data.indices[i].implicit,
    );
  }
  final sort = eval(
    motiveSort ?? data.sort,
    Env([...params, ...indices], globals),
  );
  return VPi(
    VData(data.id, [...params, ...indices], levels: data.instantiatedLevels),
    FnClosure((_) => sort),
  );
}

/// Applies a per-member motive to its owner parameters, indices, and value.
Value _applyMutualMotivePerMember(
  Value motive,
  List<Value> paramsAndIndices,
  Value scrutinee,
) {
  var result = motive;
  for (final value in paramsAndIndices) {
    result = apply(result, value);
  }
  return apply(result, scrutinee);
}

Value _mutualMethodType(
  List<DataDecl> block,
  int ownerIndex,
  CtorDecl ctor,
  List<Value> params,
  List<Value> motives, {
  bool sharedShape = true,
}) => _buildMutualMethodArgs(
  block,
  ownerIndex,
  ctor,
  params,
  motives,
  const <Value>[],
  sharedShape: sharedShape,
);

Value _buildMutualMethodArgs(
  List<DataDecl> block,
  int ownerIndex,
  CtorDecl ctor,
  List<Value> params,
  List<Value> motives,
  List<Value> args, {
  bool sharedShape = true,
}) {
  final globals = _globalsFromActive();
  if (!sharedShape && params.length < block[ownerIndex].paramCount) {
    final i = params.length;
    final owner = block[ownerIndex];
    final domain = eval(owner.params[i].type, Env(params, globals));
    return VPi(
      domain,
      FnClosure(
        (value) => _buildMutualMethodArgs(
          block,
          ownerIndex,
          ctor,
          [...params, value],
          motives,
          args,
          sharedShape: false,
        ),
      ),
      implicit: owner.params[i].implicit,
    );
  }
  if (args.length < ctor.args.length) {
    final i = args.length;
    final domain = eval(ctor.args[i].type, Env([...params, ...args], globals));
    return VPi(
      domain,
      FnClosure(
        (value) => _buildMutualMethodArgs(
          block,
          ownerIndex,
          ctor,
          params,
          motives,
          [...args, value],
          sharedShape: sharedShape,
        ),
      ),
      implicit: ctor.args[i].implicit,
    );
  }
  final recursive = <int>[];
  for (var j = 0; j < ctor.args.length; j++) {
    final (_, base) = _peelPis(ctor.args[j].type);
    if (base is TData && block.any((data) => data.id == base.name)) {
      recursive.add(j);
    }
  }
  return _buildMutualMethodIHs(
    block,
    ownerIndex,
    ctor,
    params,
    motives,
    args,
    recursive,
    0,
    sharedShape: sharedShape,
  );
}

Value _buildMutualMethodIHs(
  List<DataDecl> block,
  int ownerIndex,
  CtorDecl ctor,
  List<Value> params,
  List<Value> motives,
  List<Value> args,
  List<int> recursive,
  int index, {
  bool sharedShape = true,
}) {
  if (index < recursive.length) {
    final j = recursive[index];
    final ihType = _mutualIHType(
      block,
      ctor,
      j,
      params,
      motives,
      args,
      sharedShape: sharedShape,
    );
    return VPi(
      ihType,
      FnClosure(
        (_) => _buildMutualMethodIHs(
          block,
          ownerIndex,
          ctor,
          params,
          motives,
          args,
          recursive,
          index + 1,
          sharedShape: sharedShape,
        ),
      ),
    );
  }
  final globals = _globalsFromActive();
  final env = Env([...params, ...args], globals);
  final resultIndices = [
    for (final index in ctor.resultIndices) eval(index, env),
  ];
  var result = motives[ownerIndex];
  if (!sharedShape) {
    for (final param in params) {
      result = apply(result, param);
    }
  }
  for (final index in resultIndices) {
    result = apply(result, index);
  }
  return apply(
    result,
    VConstr(block[ownerIndex].id, ctor.name, [
      ...params,
      ...args,
    ], levels: block[ownerIndex].instantiatedLevels),
  );
}

Value _mutualIHType(
  List<DataDecl> block,
  CtorDecl ctor,
  int j,
  List<Value> params,
  List<Value> motives,
  List<Value> args, {
  bool sharedShape = true,
}) {
  final globals = _globalsFromActive();
  final (piChain, base) = _peelPis(ctor.args[j].type);
  if (base is! TData) {
    throw CheckerError(
      'RecursorMethod',
      'CORE 2.3',
      'constructor "${ctor.name}" argument ${j + 1} is not recursive',
    );
  }
  final memberIndex = block.indexWhere((data) => data.id == base.name);
  if (memberIndex < 0) {
    throw CheckerError(
      'RecursorMethod',
      'CORE 2.3',
      'constructor "${ctor.name}" argument ${j + 1} is not a block member',
    );
  }
  final priorArgs = args.sublist(0, j);
  final memberData = block[memberIndex];
  if (piChain.isEmpty) {
    final env = Env([...params, ...priorArgs], globals);
    if (!sharedShape) {
      final baseArgs = [for (final index in base.args) eval(index, env)];
      return _applyMutualMotivePerMember(
        motives[memberIndex],
        baseArgs,
        args[j],
      );
    }
    final subIndices = [
      for (final index in base.args.sublist(memberData.paramCount))
        eval(index, env),
    ];
    return _applyMotive(motives[memberIndex], subIndices, args[j]);
  }
  return _buildMutualIHFunction(
    block,
    motives,
    piChain,
    base,
    memberIndex,
    args[j],
    params,
    priorArgs,
    0,
    const <Value>[],
    sharedShape: sharedShape,
  );
}

Value _buildMutualIHFunction(
  List<DataDecl> block,
  List<Value> motives,
  List<TelescopeEntry> piChain,
  TData base,
  int memberIndex,
  Value arg,
  List<Value> params,
  List<Value> priorArgs,
  int index,
  List<Value> bound, {
  bool sharedShape = true,
}) {
  final globals = _globalsFromActive();
  final memberData = block[memberIndex];
  if (index == piChain.length) {
    final env = Env([...params, ...priorArgs, ...bound], globals);
    if (!sharedShape) {
      final baseArgs = [for (final idx in base.args) eval(idx, env)];
      var applied = arg;
      for (final value in bound) {
        applied = apply(applied, value);
      }
      return _applyMutualMotivePerMember(
        motives[memberIndex],
        baseArgs,
        applied,
      );
    }
    final subIndices = [
      for (final idx in base.args.sublist(memberData.paramCount))
        eval(idx, env),
    ];
    var applied = arg;
    for (final value in bound) {
      applied = apply(applied, value);
    }
    return _applyMotive(motives[memberIndex], subIndices, applied);
  }
  final env = Env([...params, ...priorArgs, ...bound], globals);
  final domain = eval(piChain[index].type, env);
  return VPi(
    domain,
    FnClosure(
      (value) => _buildMutualIHFunction(
        block,
        motives,
        piChain,
        base,
        memberIndex,
        arg,
        params,
        priorArgs,
        index + 1,
        [...bound, value],
        sharedShape: sharedShape,
      ),
    ),
    implicit: piChain[index].implicit,
  );
}

Value _buildMotiveIndices(
  DataDecl data,
  List<Value> params,
  List<Value> indices,
  Value sort,
) {
  final globals = _globalsFromActive();
  if (indices.length < data.indexCount) {
    final i = indices.length;
    final domain = eval(
      data.indices[i].type,
      Env([...params, ...indices], globals),
    );
    return VPi(
      domain,
      FnClosure(
        (value) => _buildMotiveIndices(data, params, [...indices, value], sort),
      ),
      implicit: data.indices[i].implicit,
    );
  }
  final scrutineeType = VData(data.id, [
    ...params,
    ...indices,
  ], levels: data.instantiatedLevels);
  return VPi(scrutineeType, FnClosure((_) => sort));
}

Value _methodType(
  DataDecl data,
  CtorDecl ctor,
  List<Value> params,
  Value motive,
) => _buildMethodArgs(data, ctor, params, motive, const <Value>[]);

Value _buildMethodArgs(
  DataDecl data,
  CtorDecl ctor,
  List<Value> params,
  Value motive,
  List<Value> args,
) {
  final globals = _globalsFromActive();
  if (args.length < ctor.args.length) {
    final i = args.length;
    final domain = eval(ctor.args[i].type, Env([...params, ...args], globals));
    return VPi(
      domain,
      FnClosure(
        (value) =>
            _buildMethodArgs(data, ctor, params, motive, [...args, value]),
      ),
      implicit: ctor.args[i].implicit,
    );
  }
  final recursive = <int>[];
  for (var j = 0; j < ctor.args.length; j++) {
    final (_, base) = _peelPis(ctor.args[j].type);
    if (base is TData && base.name == data.id) recursive.add(j);
  }
  return _buildMethodIHs(data, ctor, params, motive, args, recursive, 0);
}

Value _buildMethodIHs(
  DataDecl data,
  CtorDecl ctor,
  List<Value> params,
  Value motive,
  List<Value> args,
  List<int> recursive,
  int index,
) {
  final globals = _globalsFromActive();
  if (index < recursive.length) {
    final j = recursive[index];
    final ihType = _ihType(data, ctor, j, params, motive, args);
    return VPi(
      ihType,
      FnClosure(
        (_) => _buildMethodIHs(
          data,
          ctor,
          params,
          motive,
          args,
          recursive,
          index + 1,
        ),
      ),
    );
  }
  final env = Env([...params, ...args], globals);
  final resultIndices = [for (final idx in ctor.resultIndices) eval(idx, env)];
  var result = motive;
  for (final idx in resultIndices) {
    result = apply(result, idx);
  }
  return apply(
    result,
    VConstr(data.id, ctor.name, [
      ...params,
      ...args,
    ], levels: data.instantiatedLevels),
  );
}

Value _ihType(
  DataDecl data,
  CtorDecl ctor,
  int j,
  List<Value> params,
  Value motive,
  List<Value> args,
) {
  final globals = _globalsFromActive();
  final (piChain, base) = _peelPis(ctor.args[j].type);
  if (base is! TData || base.name != data.id) {
    throw CheckerError(
      'RecursorMethod',
      'CORE 2.3',
      'constructor "${ctor.name}" argument ${j + 1} is not recursive',
    );
  }
  final priorArgs = args.sublist(0, j);
  if (piChain.isEmpty) {
    final env = Env([...params, ...priorArgs], globals);
    final subIndices = [
      for (final idx in base.args.sublist(data.paramCount)) eval(idx, env),
    ];
    return _applyMotive(motive, subIndices, args[j]);
  }
  return _buildIHFunction(
    data,
    motive,
    piChain,
    base,
    args[j],
    params,
    priorArgs,
    0,
    const <Value>[],
  );
}

Value _buildIHFunction(
  DataDecl data,
  Value motive,
  List<TelescopeEntry> piChain,
  TData base,
  Value arg,
  List<Value> params,
  List<Value> priorArgs,
  int index,
  List<Value> bound,
) {
  final globals = _globalsFromActive();
  if (index == piChain.length) {
    final env = Env([...params, ...priorArgs, ...bound], globals);
    final subIndices = [
      for (final idx in base.args.sublist(data.paramCount)) eval(idx, env),
    ];
    var applied = arg;
    for (final value in bound) {
      applied = apply(applied, value);
    }
    return _applyMotive(motive, subIndices, applied);
  }
  final env = Env([...params, ...priorArgs, ...bound], globals);
  final domain = eval(piChain[index].type, env);
  return VPi(
    domain,
    FnClosure(
      (value) => _buildIHFunction(
        data,
        motive,
        piChain,
        base,
        arg,
        params,
        priorArgs,
        index + 1,
        [...bound, value],
      ),
    ),
    implicit: piChain[index].implicit,
  );
}

Value _applyMotive(Value motive, List<Value> indices, Value scrutinee) {
  var result = motive;
  for (final index in indices) {
    result = apply(result, index);
  }
  return apply(result, scrutinee);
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

int _lambdaCount(Term term) {
  var count = 0;
  var current = term;
  while (current is TLam) {
    count++;
    current = current.body;
  }
  return count;
}

int _leadingLambdas(Term term) => _lambdaCount(term);

(Term, List<Term>) _unapply(Term term) {
  final args = <Term>[];
  var current = term;
  while (current is TApp) {
    args.add(current.arg);
    current = current.fn;
  }
  return (current, args.reversed.toList());
}
