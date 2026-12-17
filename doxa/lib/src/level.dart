/// Universe level algebra: normalization, entailment, and substitution.
///
/// Levels denote natural numbers built from constants, declaration-scoped
/// variables (de Bruijn indices into a declaration's level-parameter list),
/// level metavariables (opaque atoms until finalization), successor, maximum,
/// and impredicative maximum.
///
/// An imax-free level normalizes to a canonical maximum of a constant and
/// atoms with successor offsets:
///
/// ```text
/// max(c, x1 + d1, ..., xn + dn)
/// ```
///
/// where `c == 0` is the empty constant and every `di >= 0`. Atom order is
/// total: variables by index, then metavariables by id. Duplicate atoms keep
/// the larger offset. `levelLeq` and `levelEq` compare the canonical forms.
/// A level containing `imax` keeps its compound structure during
/// normalization. Entailment and equality are decided by exhaustive guard
/// enumeration over the variables in the right operands of the `imax`
/// nodes: each guard variable is either zero or positive, a positive variable
/// is replaced by a fresh `y + 1`, and the result is normalized and compared
/// canonically. Variables outside the guard set stay symbolic. The decision is
/// exact for the natural-number interpretation.
library;

import 'term.dart';

/// The zero level.
const LLevel lZero = LLevel(0);

/// The successor of a level, normalized.
Level levelSucc(Level level) => normalizeLevel(LSucc(level));

/// Canonical maximum of two levels, normalized.
Level levelMax(Level lhs, Level rhs) => normalizeLevel(LMax(lhs, rhs));

/// Whether [level] contains a level metavariable anywhere.
bool levelContainsMeta(Level level) => switch (level) {
  LLevel() || LVar() => false,
  LMeta() => true,
  LSucc(:final of) => levelContainsMeta(of),
  LMax(:final lhs, :final rhs) || LImax(:final lhs, :final rhs) =>
    levelContainsMeta(lhs) || levelContainsMeta(rhs),
};

/// Whether [level] contains an impredicative maximum anywhere.
bool levelContainsImax(Level level) => switch (level) {
  LLevel() || LVar() || LMeta() => false,
  LSucc(:final of) => levelContainsImax(of),
  LMax(:final lhs, :final rhs) =>
    levelContainsImax(lhs) || levelContainsImax(rhs),
  LImax() => true,
};

/// Collect the ids of every level metavariable occurring in [level].
Set<int> levelMetaIds(Level level) {
  final ids = <int>{};
  void walk(Level l) {
    switch (l) {
      case LMeta(:final id):
        ids.add(id);
      case LLevel() || LVar():
        break;
      case LSucc(:final of):
        walk(of);
      case LMax(:final lhs, :final rhs) || LImax(:final lhs, :final rhs):
        walk(lhs);
        walk(rhs);
    }
  }

  walk(level);
  return ids;
}

/// Collect every variable index occurring in [level].
Set<int> levelVarIndices(Level level) {
  final ids = <int>{};
  void walk(Level l) {
    switch (l) {
      case LVar(:final index):
        ids.add(index);
      case LLevel() || LMeta():
        break;
      case LSucc(:final of):
        walk(of);
      case LMax(:final lhs, :final rhs) || LImax(:final lhs, :final rhs):
        walk(lhs);
        walk(rhs);
    }
  }

  walk(level);
  return ids;
}

/// Substitute variable indices ([vars]) and metavariable ids ([metas]).
///
/// Values are substituted structurally and the result is normalized. A
/// missing key leaves the atom unchanged.
Level substituteLevel(
  Level level, {
  Map<int, Level> vars = const <int, Level>{},
  Map<int, Level> metas = const <int, Level>{},
}) {
  Level walk(Level l) => switch (l) {
    LLevel() => l,
    LVar(:final index) => vars[index] ?? l,
    LMeta(:final id) => metas[id] ?? l,
    LSucc(:final of) => LSucc(walk(of)),
    LMax(:final lhs, :final rhs) => LMax(walk(lhs), walk(rhs)),
    LImax(:final lhs, :final rhs) => LImax(walk(lhs), walk(rhs)),
  };
  return normalizeLevel(walk(level));
}

/// Replace every occurrence of [from] with [to] in [level].
Level replaceLevel(Level level, Level from, Level to) => switch (level) {
  LLevel() || LVar() || LMeta() => level == from ? to : level,
  LSucc(:final of) => LSucc(replaceLevel(of, from, to)),
  LMax(:final lhs, :final rhs) => LMax(
    replaceLevel(lhs, from, to),
    replaceLevel(rhs, from, to),
  ),
  LImax(:final lhs, :final rhs) => LImax(
    replaceLevel(lhs, from, to),
    replaceLevel(rhs, from, to),
  ),
};

/// Resolve solved level metavariables through [resolve].
///
/// [resolve] returns the solution for a solved meta id, or null when the
/// meta is still unsolved. Resolution follows chains and normalizes.
Level resolveLevelMetas(Level level, Level? Function(int id) resolve) {
  Level walk(Level l) => switch (l) {
    LLevel() || LVar() => l,
    LMeta(:final id) => () {
      final solution = resolve(id);
      return solution == null ? l : walk(solution);
    }(),
    LSucc(:final of) => LSucc(walk(of)),
    LMax(:final lhs, :final rhs) => LMax(walk(lhs), walk(rhs)),
    LImax(:final lhs, :final rhs) => LImax(walk(lhs), walk(rhs)),
  };
  return normalizeLevel(walk(level));
}

// ---------------------------------------------------------------------------
// Canonical max-plus form.
// ---------------------------------------------------------------------------

/// An atom in canonical form: variable index or metavariable id.
final class _Atom implements Comparable<_Atom> {
  /// 0 for a variable, 1 for a metavariable.
  final int kind;

  /// The variable index or metavariable id.
  final int id;

  const _Atom.variable(this.id) : kind = 0;

  const _Atom.metavariable(this.id) : kind = 1;

  @override
  int compareTo(_Atom other) {
    final k = kind.compareTo(other.kind);
    if (k != 0) return k;
    return id.compareTo(other.id);
  }

  @override
  bool operator ==(Object other) =>
      other is _Atom && other.kind == kind && other.id == id;

  @override
  int get hashCode => Object.hash(kind, id);
}

final class _Canonical {
  int constant;
  final Map<_Atom, int> offsets;

  _Canonical(this.constant, this.offsets);

  bool get isZero => constant == 0 && offsets.isEmpty;

  bool get isAlwaysPositive => constant > 0 || offsets.values.any((d) => d > 0);

  _Canonical copy() => _Canonical(constant, Map<_Atom, int>.of(offsets));
}

_Canonical _zeroCanonical() => _Canonical(0, <_Atom, int>{});

/// Canonical form of an imax-free level expression.
_Canonical _canonical(Level level) {
  switch (level) {
    case LLevel(:final level):
      return _Canonical(level, <_Atom, int>{});
    case LVar(:final index):
      return _Canonical(0, <_Atom, int>{_Atom.variable(index): 0});
    case LMeta(:final id):
      return _Canonical(0, <_Atom, int>{_Atom.metavariable(id): 0});
    case LSucc(:final of):
      final inner = _canonical(of);
      final offsets = <_Atom, int>{
        for (final entry in inner.offsets.entries) entry.key: entry.value + 1,
      };
      return _Canonical(_clampedConstant(inner.constant + 1, offsets), offsets);
    case LMax(:final lhs, :final rhs):
      return _mergeCanonical(_canonical(lhs), _canonical(rhs));
    case LImax(:final lhs, :final rhs):
      final right = _canonical(rhs);
      if (right.isZero) return _zeroCanonical();
      if (right.isAlwaysPositive) {
        return _mergeCanonical(_canonical(lhs), right);
      }
      throw StateError(
        'internal: _canonical reached an undecided imax($lhs, $rhs)',
      );
  }
}

_Canonical _mergeCanonical(_Canonical a, _Canonical b) {
  final result = a.copy();
  if (b.constant > result.constant) result.constant = b.constant;
  for (final entry in b.offsets.entries) {
    final prior = result.offsets[entry.key];
    if (prior == null || entry.value > prior) {
      result.offsets[entry.key] = entry.value;
    }
  }
  result.constant = _clampedConstant(result.constant, result.offsets);
  return result;
}

/// Drop a constant dominated by a variable or meta term `atom + d`.
///
/// Since atoms are non-negative, when some offset `d` is at least the
/// constant `c` the term `atom + d` is at least `c` for every valuation,
/// so the constant contributes nothing to the maximum. Clamping keeps the
/// canonical form minimal (for example `succ u` stays `succ u` instead of
/// `max 1 (succ u)`).
int _clampedConstant(int constant, Map<_Atom, int> offsets) {
  if (constant <= 0) return constant;
  for (final offset in offsets.values) {
    if (offset >= constant) return 0;
  }
  return constant;
}

Level _rebuildCanonical(_Canonical canonical) {
  final atoms = canonical.offsets.keys.toList()..sort();
  final components = <Level>[];
  if (canonical.constant > 0) {
    components.add(LLevel(canonical.constant));
  }
  for (final atom in atoms) {
    Level term = atom.kind == 0 ? LVar(atom.id) : LMeta(atom.id);
    final offset = canonical.offsets[atom]!;
    for (var i = 0; i < offset; i++) {
      term = LSucc(term);
    }
    components.add(term);
  }
  if (components.isEmpty) return lZero;
  var result = components.last;
  for (var i = components.length - 2; i >= 0; i--) {
    result = LMax(components[i], result);
  }
  return result;
}

/// Normalize [level] to its canonical form.
///
/// An imax-free level becomes a maximum of its constant and variable/meta
/// atoms with successor offsets. An `imax(lhs, rhs)` whose right side is
/// always zero collapses to zero; one whose right side is always positive
/// becomes `max(lhs, rhs)`. A symbolic `imax` whose right side may be zero
/// stays as a normalized `LImax`; `levelLeq` and `levelEq` decide it by guard
/// enumeration.
Level normalizeLevel(Level level) {
  switch (level) {
    case LLevel() || LVar() || LMeta():
      return level;
    case LSucc(:final of):
      final inner = normalizeLevel(of);
      if (levelContainsImax(inner)) return LSucc(inner);
      return _rebuildCanonical(_canonical(LSucc(inner)));
    case LMax(:final lhs, :final rhs):
      final left = normalizeLevel(lhs);
      final right = normalizeLevel(rhs);
      if (levelContainsImax(left) || levelContainsImax(right)) {
        if (left is LImax) {
          final r = _zeroPredicate(left.rhs);
          if (r == _ZeroKind.alwaysZero) {
            return normalizeLevel(right);
          }
          if (r == _ZeroKind.alwaysPositive) {
            return normalizeLevel(LMax(left.lhs, LMax(left.rhs, right)));
          }
        }
        if (right is LImax) {
          final r = _zeroPredicate(right.rhs);
          if (r == _ZeroKind.alwaysZero) {
            return normalizeLevel(left);
          }
          if (r == _ZeroKind.alwaysPositive) {
            return normalizeLevel(LMax(left, LMax(right.lhs, right.rhs)));
          }
        }
        return LMax(left, right);
      }
      return _rebuildCanonical(
        _mergeCanonical(_canonical(left), _canonical(right)),
      );
    case LImax(:final lhs, :final rhs):
      final left = normalizeLevel(lhs);
      final right = normalizeLevel(rhs);
      if (right == lZero) return lZero;
      final pred = _zeroPredicate(right);
      if (pred == _ZeroKind.alwaysZero) return lZero;
      if (pred == _ZeroKind.alwaysPositive) {
        return normalizeLevel(LMax(left, right));
      }
      return LImax(left, right);
  }
}

enum _ZeroKind { alwaysZero, alwaysPositive, depends }

_ZeroKind _zeroPredicate(Level level) {
  switch (level) {
    case LLevel(:final level):
      return level == 0 ? _ZeroKind.alwaysZero : _ZeroKind.alwaysPositive;
    case LVar() || LMeta():
      return _ZeroKind.depends;
    case LSucc():
      return _ZeroKind.alwaysPositive;
    case LMax(:final lhs, :final rhs):
      final a = _zeroPredicate(lhs);
      final b = _zeroPredicate(rhs);
      if (a == _ZeroKind.alwaysPositive || b == _ZeroKind.alwaysPositive) {
        return _ZeroKind.alwaysPositive;
      }
      if (a == _ZeroKind.alwaysZero && b == _ZeroKind.alwaysZero) {
        return _ZeroKind.alwaysZero;
      }
      return _ZeroKind.depends;
    case LImax(:final rhs):
      final inner = _zeroPredicate(rhs);
      return switch (inner) {
        _ZeroKind.alwaysZero => _ZeroKind.alwaysZero,
        _ZeroKind.alwaysPositive => _ZeroKind.alwaysPositive,
        _ZeroKind.depends => _ZeroKind.depends,
      };
  }
}

final class _AtomRef {
  final int kind;
  final int id;
  const _AtomRef(this.kind, this.id);
  @override
  bool operator ==(Object other) =>
      other is _AtomRef && other.kind == kind && other.id == id;
  @override
  int get hashCode => Object.hash(kind, id);
}

List<_AtomRef> _collectGuardAtoms(Level a, Level b) {
  final atoms = <_AtomRef>{};
  void collectAll(Level l, Set<_AtomRef> out) {
    switch (l) {
      case LVar(:final index):
        out.add(_AtomRef(0, index));
      case LMeta(:final id):
        out.add(_AtomRef(1, id));
      case LLevel():
        break;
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
        collectAll(rhs, atoms);
        walk(lhs);
        walk(rhs);
      case LSucc(:final of):
        walk(of);
      case LMax(:final lhs, :final rhs):
        walk(lhs);
        walk(rhs);
      case LLevel() || LVar() || LMeta():
        break;
    }
  }

  walk(a);
  walk(b);
  final list =
      atoms.toList()..sort((x, y) {
        final k = x.kind.compareTo(y.kind);
        return k != 0 ? k : x.id.compareTo(y.id);
      });
  return list;
}

Level _substituteGuard(
  Level level,
  Set<_AtomRef> positive,
  Map<_AtomRef, int> fresh,
) {
  Level walk(Level l) => switch (l) {
    LLevel() => l,
    LVar(:final index) => () {
      final atom = _AtomRef(0, index);
      if (!fresh.containsKey(atom)) return l;
      if (positive.contains(atom)) return LSucc(LVar(fresh[atom]!));
      return lZero;
    }(),
    LMeta(:final id) => () {
      final atom = _AtomRef(1, id);
      if (!fresh.containsKey(atom)) return l;
      if (positive.contains(atom)) return LSucc(LVar(fresh[atom]!));
      return lZero;
    }(),
    LSucc(:final of) => normalizeLevel(LSucc(walk(of))),
    LMax(:final lhs, :final rhs) => normalizeLevel(LMax(walk(lhs), walk(rhs))),
    LImax(:final lhs, :final rhs) => () {
      final left = normalizeLevel(walk(lhs));
      final right = normalizeLevel(walk(rhs));
      if (_zeroPredicate(right) == _ZeroKind.alwaysZero) return lZero;
      return normalizeLevel(LMax(left, right));
    }(),
  };
  return walk(level);
}

bool _canonicalLeq(_Canonical a, _Canonical b) {
  var minB = b.constant;
  for (final offset in b.offsets.values) {
    if (offset > minB) minB = offset;
  }
  if (a.constant > minB) return false;
  for (final entry in a.offsets.entries) {
    final offsetB = b.offsets[entry.key];
    if (offsetB == null || offsetB < entry.value) return false;
  }
  return true;
}

bool _canonicalEqual(_Canonical a, _Canonical b) {
  if (a.constant != b.constant) return false;
  if (a.offsets.length != b.offsets.length) return false;
  for (final entry in a.offsets.entries) {
    if (b.offsets[entry.key] != entry.value) return false;
  }
  return true;
}

int _maxLevelVarIndex(Level a, Level b) {
  var maxVar = 0;
  void walk(Level l) {
    switch (l) {
      case LLevel() || LMeta():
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
  final atoms = _collectGuardAtoms(a, b);
  // Fresh guard variables must avoid every variable already present, not
  // just the guard set, or a symbolic variable outside the guards would be
  // captured by a fresh index.
  final maxVar = _maxLevelVarIndex(a, b);
  final fresh = <_AtomRef, int>{
    for (var i = 0; i < atoms.length; i++) atoms[i]: maxVar + 1 + i,
  };
  final count = 1 << atoms.length;
  for (var mask = 0; mask < count; mask++) {
    final positive = <_AtomRef>{};
    for (var i = 0; i < atoms.length; i++) {
      if ((mask & (1 << i)) != 0) positive.add(atoms[i]);
    }
    final left = _substituteGuard(a, positive, fresh);
    final right = _substituteGuard(b, positive, fresh);
    if (!decide(normalizeLevel(left), normalizeLevel(right))) return false;
  }
  return true;
}

/// Whether `a <= b` is entailed for every valuation of the atoms.
bool levelLeq(Level a, Level b) {
  if (!levelContainsImax(a) && !levelContainsImax(b)) {
    return _canonicalLeq(
      _canonical(normalizeLevel(a)),
      _canonical(normalizeLevel(b)),
    );
  }
  return _withGuards(
    normalizeLevel(a),
    normalizeLevel(b),
    (left, right) => _canonicalLeq(
      _canonical(normalizeLevel(left)),
      _canonical(normalizeLevel(right)),
    ),
  );
}

/// Whether `a = b` for every valuation of the atoms.
bool levelEq(Level a, Level b) {
  if (!levelContainsImax(a) && !levelContainsImax(b)) {
    return _canonicalEqual(
      _canonical(normalizeLevel(a)),
      _canonical(normalizeLevel(b)),
    );
  }
  return _withGuards(
    normalizeLevel(a),
    normalizeLevel(b),
    (left, right) => _canonicalEqual(
      _canonical(normalizeLevel(left)),
      _canonical(normalizeLevel(right)),
    ),
  );
}

/// A total, deterministic order on normalized levels.
///
/// Variables order before metavariables, constants before variable
/// components, and larger offsets after smaller ones. The comparison has no
/// fallback: every pair of level forms returns -1, 0, or 1.
int levelCompare(Level a, Level b) {
  final na = normalizeLevel(a);
  final nb = normalizeLevel(b);
  if (levelContainsImax(na) || levelContainsImax(nb)) {
    final sa = na.toString();
    final sb = nb.toString();
    return sa.compareTo(sb);
  }
  final ca = _canonical(na);
  final cb = _canonical(nb);
  if (ca.isZero != cb.isZero) return ca.isZero ? -1 : 1;
  if (ca.constant != cb.constant) {
    return ca.constant.compareTo(cb.constant);
  }
  final aa = ca.offsets.keys.toList()..sort();
  final bb = cb.offsets.keys.toList()..sort();
  final len = aa.length < bb.length ? aa.length : bb.length;
  for (var i = 0; i < len; i++) {
    final k = aa[i].compareTo(bb[i]);
    if (k != 0) return k;
    final o = ca.offsets[aa[i]]!.compareTo(cb.offsets[bb[i]]!);
    if (o != 0) return o;
  }
  if (aa.length != bb.length) return aa.length.compareTo(bb.length);
  return 0;
}

/// Build a level expression for a constant.
Level levelConst(int value) => LLevel(value);

/// The metavariable id when [level] normalizes to a bare metavariable.
int? bareLevelMetaId(Level level) {
  final n = normalizeLevel(level);
  return n is LMeta ? n.id : null;
}

/// Whether [level]'s normalized form is a max with a zero-offset component
/// for metavariable [id].
bool hasBareLevelMetaComponent(Level level, int id) {
  if (levelContainsImax(level)) return false;
  final c = _canonical(normalizeLevel(level));
  return c.offsets[_Atom.metavariable(id)] == 0;
}

/// Remove the zero-offset component for metavariable [id] from [level]'s
/// normalized form. Returns `null` when the component is not present at
/// offset zero.
Level? withoutBareLevelMetaComponent(Level level, int id) {
  if (levelContainsImax(level)) return null;
  final c = _canonical(normalizeLevel(level)).copy();
  final atom = _Atom.metavariable(id);
  if (c.offsets[atom] != 0) return null;
  c.offsets.remove(atom);
  return _rebuildCanonical(c);
}

/// Substitute declaration level parameters (by index) into a term.
///
/// Every level expression in a sort, reference level list, or recursor head
/// is rewritten with [substituteLevel]. A missing index is left unchanged.
Term substituteLevelParams(Term term, List<Level> levels) {
  if (levels.isEmpty) return term;
  final vars = <int, Level>{
    for (var i = 0; i < levels.length; i++) i: levels[i],
  };
  Level lv(Level l) => substituteLevel(l, vars: vars);
  Term walk(Term t) => switch (t) {
    TType(:final level) => TType(lv(level)),
    TUnknown() || TProp() || TSProp() || TBound() || TFree() || TMeta() => t,
    TApp(:final fn, :final arg) => TApp(walk(fn), walk(arg)),
    TLam(:final domain, :final body, :final name, :final icit) => TLam(
      walk(domain),
      walk(body),
      name: name,
      icit: icit,
    ),
    TPi(:final domain, :final codomain, :final name, :final icit) => TPi(
      walk(domain),
      walk(codomain),
      name: name,
      icit: icit,
    ),
    TLet(
      :final domain,
      :final bound,
      :final body,
      :final name,
      :final isRec,
      recDecreasingArg: final dec,
      recArity: final arity,
    ) =>
      TLet(
        walk(domain),
        walk(bound),
        walk(body),
        name: name,
        isRec: isRec,
        recDecreasingArg: dec,
        recArity: arity,
      ),
    TData(:final name, :final args, :final levels) => TData(
      name,
      [for (final a in args) walk(a)],
      levels: [for (final l in levels) lv(l)],
    ),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(
        dataName,
        ctorName,
        [for (final a in args) walk(a)],
        levels: [for (final l in levels) lv(l)],
      ),
    TProj(:final expr, :final fieldName) => TProj(walk(expr), fieldName),
    TRec(:final dataName, :final motiveSort, :final levels) => TRec(
      dataName,
      motiveSort: motiveSort == null ? null : walk(motiveSort),
      levels: [for (final l in levels) lv(l)],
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
        levels: [for (final l in levels) lv(l)],
      ),
    TTop(:final name, :final levels) => TTop(
      name,
      levels: [for (final l in levels) lv(l)],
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
  };
  return walk(term);
}

/// Rewrite every level expression in [term] with [f].
Term mapTermLevels(Term term, Level Function(Level) f) {
  Term walk(Term t) => switch (t) {
    TType(:final level) => TType(f(level)),
    TUnknown() || TProp() || TSProp() || TBound() || TFree() || TMeta() => t,
    TApp(:final fn, :final arg) => TApp(walk(fn), walk(arg)),
    TLam(:final domain, :final body, :final name, :final icit) => TLam(
      walk(domain),
      walk(body),
      name: name,
      icit: icit,
    ),
    TPi(:final domain, :final codomain, :final name, :final icit) => TPi(
      walk(domain),
      walk(codomain),
      name: name,
      icit: icit,
    ),
    TLet(
      :final domain,
      :final bound,
      :final body,
      :final name,
      :final isRec,
      recDecreasingArg: final dec,
      recArity: final arity,
    ) =>
      TLet(
        walk(domain),
        walk(bound),
        walk(body),
        name: name,
        isRec: isRec,
        recDecreasingArg: dec,
        recArity: arity,
      ),
    TData(:final name, :final args, :final levels) => TData(
      name,
      [for (final a in args) walk(a)],
      levels: [for (final l in levels) f(l)],
    ),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(
        dataName,
        ctorName,
        [for (final a in args) walk(a)],
        levels: [for (final l in levels) f(l)],
      ),
    TProj(:final expr, :final fieldName) => TProj(walk(expr), fieldName),
    TRec(:final dataName, :final motiveSort, :final levels) => TRec(
      dataName,
      motiveSort: motiveSort == null ? null : walk(motiveSort),
      levels: [for (final l in levels) f(l)],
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
        levels: [for (final l in levels) f(l)],
      ),
    TTop(:final name, :final levels) => TTop(
      name,
      levels: [for (final l in levels) f(l)],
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
  };
  return walk(term);
}

/// Whether [term] mentions any level metavariable.
bool termContainsLevelMeta(Term term) => _termContainsLevelMeta(term);

bool _termContainsLevelMeta(Term term) {
  if (term is TType && levelContainsMeta(term.level)) return true;
  switch (term) {
    case TData(:final args, :final levels):
      return levels.any(levelContainsMeta) || args.any(_termContainsLevelMeta);
    case TConstr(:final args, :final levels):
      return levels.any(levelContainsMeta) || args.any(_termContainsLevelMeta);
    case TTop(:final levels):
      return levels.any(levelContainsMeta);
    case TRec(:final motiveSort, :final levels):
      return levels.any(levelContainsMeta) ||
          (motiveSort != null && _termContainsLevelMeta(motiveSort));
    case TMutualRec(:final motiveSorts, :final levels):
      return levels.any(levelContainsMeta) ||
          motiveSorts.any((s) => s != null && _termContainsLevelMeta(s));
    case TUnknown() ||
        TProp() ||
        TSProp() ||
        TBound() ||
        TFree() ||
        TMeta() ||
        TType():
      return false;
    case TApp(:final fn, :final arg):
      return _termContainsLevelMeta(fn) || _termContainsLevelMeta(arg);
    case TLam(:final domain, :final body):
      return _termContainsLevelMeta(domain) || _termContainsLevelMeta(body);
    case TPi(:final domain, :final codomain):
      return _termContainsLevelMeta(domain) || _termContainsLevelMeta(codomain);
    case TLet(:final domain, :final bound, :final body):
      return _termContainsLevelMeta(domain) ||
          _termContainsLevelMeta(bound) ||
          _termContainsLevelMeta(body);
    case TProj(:final expr):
      return _termContainsLevelMeta(expr);
    case TMatch(:final scrutinee, :final motive, :final cases):
      return _termContainsLevelMeta(scrutinee) ||
          (motive != null && _termContainsLevelMeta(motive)) ||
          cases.any((c) => _termContainsLevelMeta(c.body));
    case TQuot(:final carrier, :final relation, :final sort):
      return _termContainsLevelMeta(carrier) ||
          _termContainsLevelMeta(relation) ||
          _termContainsLevelMeta(sort);
    case TQuotMk(:final arg, :final sort):
      return _termContainsLevelMeta(arg) || _termContainsLevelMeta(sort);
    case TQuotLift(:final fn, :final proof):
      return _termContainsLevelMeta(fn) || _termContainsLevelMeta(proof);
    case TQuotSound(:final lhs, :final rhs, :final proof):
      return _termContainsLevelMeta(lhs) ||
          _termContainsLevelMeta(rhs) ||
          _termContainsLevelMeta(proof);
    case TQuotInd(:final motive, :final proof):
      return _termContainsLevelMeta(motive) || _termContainsLevelMeta(proof);
  }
}
