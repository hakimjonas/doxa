/// The independent checker's universe levels and entailment.
///
/// This module implements the level algebra from CORE.md section 3 without
/// importing the Doxa kernel. Levels are constants, variable indices into a
/// declaration's level-parameter list, successor, maximum, and impredicative
/// maximum. Entailment and equality are decided by canonical max-plus forms;
/// an expression containing imax is decided by enumerating the zero/positive
/// guards of the variables in the right operands of its imax nodes.
library;

/// A universe level.
sealed class Level {
  /// Base constructor.
  const Level();
}

/// A constant level.
final class LConst extends Level {
  /// The constant value.
  final int value;

  /// Creates a constant level.
  const LConst(this.value);

  @override
  bool operator ==(Object other) => other is LConst && other.value == value;

  @override
  int get hashCode => Object.hash('LConst', value);

  @override
  String toString() => '$value';
}

/// A level variable index into the enclosing declaration's level list.
final class LVar extends Level {
  /// The variable index.
  final int index;

  /// Creates a level variable.
  const LVar(this.index);

  @override
  bool operator ==(Object other) => other is LVar && other.index == index;

  @override
  int get hashCode => Object.hash('LVar', index);

  @override
  String toString() => 'u$index';
}

/// A level successor.
final class LSucc extends Level {
  /// The operand.
  final Level of;

  /// Creates a successor level.
  const LSucc(this.of);

  @override
  bool operator ==(Object other) => other is LSucc && other.of == of;

  @override
  int get hashCode => Object.hash('LSucc', of);

  @override
  String toString() => 'succ $of';
}

/// A level maximum.
final class LMax extends Level {
  /// Left operand.
  final Level lhs;

  /// Right operand.
  final Level rhs;

  /// Creates a maximum.
  const LMax(this.lhs, this.rhs);

  @override
  bool operator ==(Object other) =>
      other is LMax && other.lhs == lhs && other.rhs == rhs;

  @override
  int get hashCode => Object.hash('LMax', lhs, rhs);

  @override
  String toString() => 'max $lhs $rhs';
}

/// An impredicative maximum.
final class LImax extends Level {
  /// Left operand.
  final Level lhs;

  /// Right operand.
  final Level rhs;

  /// Creates an impredicative maximum.
  const LImax(this.lhs, this.rhs);

  @override
  bool operator ==(Object other) =>
      other is LImax && other.lhs == lhs && other.rhs == rhs;

  @override
  int get hashCode => Object.hash('LImax', lhs, rhs);

  @override
  String toString() => 'imax $lhs $rhs';
}

/// The zero level.
const Level levelZero = LConst(0);

/// Whether [level] contains an imax node.
bool levelHasImax(Level level) => switch (level) {
  LConst() || LVar() => false,
  LSucc(:final of) => levelHasImax(of),
  LMax(:final lhs, :final rhs) => levelHasImax(lhs) || levelHasImax(rhs),
  LImax() => true,
};

/// Whether [level] contains a variable index at or above [bound].
bool levelHasOutOfRangeVar(Level level, int bound) => switch (level) {
  LConst() => false,
  LVar(:final index) => index < 0 || index >= bound,
  LSucc(:final of) => levelHasOutOfRangeVar(of, bound),
  LMax(:final lhs, :final rhs) || LImax(:final lhs, :final rhs) =>
    levelHasOutOfRangeVar(lhs, bound) || levelHasOutOfRangeVar(rhs, bound),
};

final class _Atoms {
  int constant = 0;
  final Map<int, int> offsets = <int, int>{};

  bool get isZero => constant == 0 && offsets.isEmpty;
  bool get isPositive => constant > 0 || offsets.values.any((d) => d > 0);
}

_Atoms _atomsOf(Level level) {
  switch (level) {
    case LConst(:final value):
      return _Atoms()..constant = value;
    case LVar(:final index):
      return _Atoms()..offsets[index] = 0;
    case LSucc(:final of):
      final inner = _atomsOf(of);
      final offsets = <int, int>{
        for (final entry in inner.offsets.entries) entry.key: entry.value + 1,
      };
      return _Atoms()
        ..constant = _clampedConstant(inner.constant + 1, offsets)
        ..offsets.addAll(offsets);
    case LMax(:final lhs, :final rhs):
      return _mergeAtoms(_atomsOf(lhs), _atomsOf(rhs));
    case LImax(:final lhs, :final rhs):
      final right = _atomsOf(rhs);
      if (right.isZero) return _Atoms();
      if (right.isPositive) return _mergeAtoms(_atomsOf(lhs), right);
      throw StateError('internal: undecided imax in canonical form');
  }
}

int _clampedConstant(int constant, Map<int, int> offsets) {
  if (constant <= 0) return constant;
  for (final offset in offsets.values) {
    if (offset >= constant) return 0;
  }
  return constant;
}

_Atoms _mergeAtoms(_Atoms a, _Atoms b) {
  final result =
      _Atoms()
        ..constant = _clampedConstant(
          a.constant > b.constant ? a.constant : b.constant,
          {...a.offsets, ...b.offsets},
        );
  result.offsets.addAll(a.offsets);
  for (final entry in b.offsets.entries) {
    final prior = result.offsets[entry.key];
    if (prior == null || entry.value > prior) {
      result.offsets[entry.key] = entry.value;
    }
  }
  result.constant = _clampedConstant(result.constant, result.offsets);
  return result;
}

bool _atomsLeq(_Atoms a, _Atoms b) {
  var minB = b.constant;
  for (final offset in b.offsets.values) {
    if (offset > minB) minB = offset;
  }
  if (a.constant > minB) return false;
  for (final entry in a.offsets.entries) {
    final offset = b.offsets[entry.key];
    if (offset == null || offset < entry.value) return false;
  }
  return true;
}

bool _atomsEqual(_Atoms a, _Atoms b) {
  if (a.constant != b.constant) return false;
  if (a.offsets.length != b.offsets.length) return false;
  for (final entry in a.offsets.entries) {
    if (b.offsets[entry.key] != entry.value) return false;
  }
  return true;
}

enum _ZeroClass { alwaysZero, alwaysPositive, depends }

_ZeroClass _zeroClass(Level level) => switch (level) {
  LConst(:final value) =>
    value == 0 ? _ZeroClass.alwaysZero : _ZeroClass.alwaysPositive,
  LVar() => _ZeroClass.depends,
  LSucc() => _ZeroClass.alwaysPositive,
  LMax(:final lhs, :final rhs) => () {
    final a = _zeroClass(lhs);
    final b = _zeroClass(rhs);
    if (a == _ZeroClass.alwaysPositive || b == _ZeroClass.alwaysPositive) {
      return _ZeroClass.alwaysPositive;
    }
    if (a == _ZeroClass.alwaysZero && b == _ZeroClass.alwaysZero) {
      return _ZeroClass.alwaysZero;
    }
    return _ZeroClass.depends;
  }(),
  LImax(:final rhs) => _zeroClass(rhs),
};

Level _guardSubstitute(
  Level level,
  Set<int> positiveVars,
  Map<int, int> freshIndex,
) {
  Level walk(Level l) => switch (l) {
    LConst() => l,
    LVar(:final index) =>
      freshIndex.containsKey(index)
          ? (positiveVars.contains(index)
              ? LSucc(LVar(freshIndex[index]!))
              : levelZero)
          : l,
    LSucc(:final of) => _normalize(LSucc(walk(of))),
    LMax(:final lhs, :final rhs) => _normalize(LMax(walk(lhs), walk(rhs))),
    LImax(:final lhs, :final rhs) => () {
      final left = _normalize(walk(lhs));
      final right = _normalize(walk(rhs));
      if (_zeroClass(right) == _ZeroClass.alwaysZero) return levelZero;
      return _normalize(LMax(left, right));
    }(),
  };
  return walk(level);
}

Level _normalize(Level level) {
  switch (level) {
    case LConst() || LVar():
      return level;
    case LSucc(:final of):
      final inner = _normalize(of);
      if (levelHasImax(inner)) return LSucc(inner);
      final atoms = _atomsOf(LSucc(inner));
      return _rebuildAtoms(atoms);
    case LMax(:final lhs, :final rhs):
      final left = _normalize(lhs);
      final right = _normalize(rhs);
      if (left is LImax) {
        final cls = _zeroClass(left.rhs);
        if (cls == _ZeroClass.alwaysZero) return right;
        if (cls == _ZeroClass.alwaysPositive) {
          return _normalize(LMax(left.lhs, LMax(left.rhs, right)));
        }
      }
      if (right is LImax) {
        final cls = _zeroClass(right.rhs);
        if (cls == _ZeroClass.alwaysZero) return left;
        if (cls == _ZeroClass.alwaysPositive) {
          return _normalize(LMax(left, LMax(right.lhs, right.rhs)));
        }
      }
      if (levelHasImax(left) || levelHasImax(right)) return LMax(left, right);
      return _rebuildAtoms(_mergeAtoms(_atomsOf(left), _atomsOf(right)));
    case LImax(:final lhs, :final rhs):
      final left = _normalize(lhs);
      final right = _normalize(rhs);
      if (right == levelZero) return levelZero;
      final cls = _zeroClass(right);
      if (cls == _ZeroClass.alwaysZero) return levelZero;
      if (cls == _ZeroClass.alwaysPositive) {
        return _normalize(LMax(left, right));
      }
      return LImax(left, right);
  }
}

Level _rebuildAtoms(_Atoms atoms) {
  final keys = atoms.offsets.keys.toList()..sort();
  final components = <Level>[];
  if (atoms.constant > 0) components.add(LConst(atoms.constant));
  for (final key in keys) {
    Level term = LVar(key);
    final offset = atoms.offsets[key]!;
    for (var i = 0; i < offset; i++) {
      term = LSucc(term);
    }
    components.add(term);
  }
  if (components.isEmpty) return levelZero;
  var result = components.last;
  for (var i = components.length - 2; i >= 0; i--) {
    result = LMax(components[i], result);
  }
  return result;
}

Set<int> _guardVariablesOf(Level a, Level b) {
  final vars = <int>{};
  void collectAll(Level l, Set<int> out) {
    switch (l) {
      case LConst():
        break;
      case LVar(:final index):
        out.add(index);
      case LSucc(:final of):
        collectAll(of, out);
      case LMax(:final lhs, :final rhs) || LImax(:final lhs, :final rhs):
        collectAll(lhs, out);
        collectAll(rhs, out);
    }
  }

  void walk(Level l) {
    switch (l) {
      case LImax(:final lhs, :final rhs):
        collectAll(rhs, vars);
        walk(lhs);
        walk(rhs);
      case LSucc(:final of):
        walk(of);
      case LMax(:final lhs, :final rhs):
        walk(lhs);
        walk(rhs);
      case LConst() || LVar():
        break;
    }
  }

  walk(a);
  walk(b);
  return vars;
}

int _maxVariableIndex(Level a, Level b) {
  var maxVar = -1;
  void walk(Level l) {
    switch (l) {
      case LConst():
        break;
      case LVar(:final index):
        if (index > maxVar) maxVar = index;
      case LSucc(:final of):
        walk(of);
      case LMax(:final lhs, :final rhs) || LImax(:final lhs, :final rhs):
        walk(lhs);
        walk(rhs);
    }
  }

  walk(a);
  walk(b);
  return maxVar;
}

bool _withGuards(Level a, Level b, bool Function(Level, Level) decide) {
  final vars = _guardVariablesOf(a, b).toList()..sort();
  // Fresh guard variables avoid every variable already present, not just the
  // guard set, so a non-guard variable is never captured.
  final maxVar = _maxVariableIndex(a, b);
  final fresh = <int, int>{
    for (var i = 0; i < vars.length; i++) vars[i]: maxVar + 1 + i,
  };
  final count = 1 << vars.length;
  for (var mask = 0; mask < count; mask++) {
    final positive = <int>{
      for (var i = 0; i < vars.length; i++)
        if ((mask & (1 << i)) != 0) vars[i],
    };
    final left = _guardSubstitute(a, positive, fresh);
    final right = _guardSubstitute(b, positive, fresh);
    if (!decide(_normalize(left), _normalize(right))) return false;
  }
  return true;
}

bool _plainLeq(Level a, Level b) =>
    _atomsLeq(_atomsOf(_normalize(a)), _atomsOf(_normalize(b)));

bool _plainEqual(Level a, Level b) =>
    _atomsEqual(_atomsOf(_normalize(a)), _atomsOf(_normalize(b)));

/// Whether `a <= b` holds for every non-negative valuation of the variables.
bool levelLeq(Level a, Level b) {
  final left = _normalize(a);
  final right = _normalize(b);
  if (!levelHasImax(left) && !levelHasImax(right)) {
    return _plainLeq(left, right);
  }
  return _withGuards(left, right, _plainLeq);
}

/// Whether `a = b` holds for every non-negative valuation of the variables.
bool levelEq(Level a, Level b) {
  final left = _normalize(a);
  final right = _normalize(b);
  if (!levelHasImax(left) && !levelHasImax(right)) {
    return _plainEqual(left, right);
  }
  return _withGuards(left, right, _plainEqual);
}

/// Substitute variable indices in [level] using [vars]. Missing keys stay
/// unchanged.
Level substituteLevel(Level level, Map<int, Level> vars) {
  if (vars.isEmpty) return level;
  Level walk(Level l) => switch (l) {
    LConst() => l,
    LVar(:final index) => vars[index] ?? l,
    LSucc(:final of) => LSucc(walk(of)),
    LMax(:final lhs, :final rhs) => LMax(walk(lhs), walk(rhs)),
    LImax(:final lhs, :final rhs) => LImax(walk(lhs), walk(rhs)),
  };
  return _normalize(walk(level));
}

/// A small pretty rendering used in diagnostics.
String prettyLevel(Level level) => switch (level) {
  LConst(:final value) => '$value',
  LVar(:final index) => 'u$index',
  LSucc(:final of) => 'succ ${prettyLevel(of)}',
  LMax(:final lhs, :final rhs) => 'max ${prettyLevel(lhs)} ${prettyLevel(rhs)}',
  LImax(:final lhs, :final rhs) =>
    'imax ${prettyLevel(lhs)} ${prettyLevel(rhs)}',
};

/// Pick the maximum of two levels.
Level levelMax(Level a, Level b) => _normalize(LMax(a, b));

/// The successor of a level.
Level levelSucc(Level level) => _normalize(LSucc(level));
