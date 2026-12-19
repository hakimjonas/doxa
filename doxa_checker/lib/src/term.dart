/// The independent checker's core term representation.
///
/// This mirrors the term grammar in `docs/CORE.md` section 2 and section
/// 7.3. It deliberately has no dependency on the kernel's terms.
library;

export 'level.dart';
import 'level.dart';

/// A core term.
sealed class Term {
  /// Base constructor.
  const Term();
}

/// `Type n`.
final class TType extends Term {
  /// The universe level.
  final Level level;

  /// Creates a universe.
  const TType(this.level);

  @override
  bool operator ==(Object other) => other is TType && other.level == level;

  @override
  int get hashCode => Object.hash('TType', level);

  @override
  String toString() => level == const LConst(0) ? 'Type' : 'Type $level';
}

/// `Prop`.
final class TProp extends Term {
  /// Creates `Prop`.
  const TProp();

  @override
  bool operator ==(Object other) => other is TProp;

  @override
  int get hashCode => 'TProp'.hashCode;

  @override
  String toString() => 'Prop';
}

/// `SProp`.
final class TSProp extends Term {
  /// Creates `SProp`.
  const TSProp();

  @override
  bool operator ==(Object other) => other is TSProp;

  @override
  int get hashCode => 'TSProp'.hashCode;

  @override
  String toString() => 'SProp';
}

/// A de Bruijn index.
final class TBound extends Term {
  /// The index, 0 is the innermost binder.
  final int index;

  /// Creates a bound variable.
  const TBound(this.index);

  @override
  bool operator ==(Object other) => other is TBound && other.index == index;

  @override
  int get hashCode => Object.hash('TBound', index);

  @override
  String toString() => '?$index';
}

/// A global declaration reference.
final class TTop extends Term {
  /// The declaration id.
  final String name;

  /// Level arguments instantiated at the reference.
  final List<Level> levels;

  /// Creates a global reference.
  const TTop(this.name, {this.levels = const <Level>[]});

  @override
  bool operator ==(Object other) =>
      other is TTop && other.name == name && _sameLevels(other.levels, levels);

  @override
  int get hashCode => Object.hash('TTop', name, Object.hashAll(levels));

  @override
  String toString() =>
      levels.isEmpty ? name : '$name.${levels.map(prettyLevel).join(',')}';
}

/// Application.
final class TApp extends Term {
  /// The function.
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
  String toString() => '($fn $arg)';
}

/// Lambda.
final class TLam extends Term {
  /// The domain.
  final Term domain;

  /// The body.
  final Term body;

  /// Whether the binder is implicit.
  final bool implicit;

  /// Creates a lambda.
  const TLam(this.domain, this.body, {this.implicit = false});

  @override
  bool operator ==(Object other) =>
      other is TLam &&
      other.domain == domain &&
      other.body == body &&
      other.implicit == implicit;

  @override
  int get hashCode => Object.hash('TLam', domain, body, implicit);

  @override
  String toString() => '(${implicit ? 'implicit ' : ''}$domain => $body)';
}

/// Dependent function type.
final class TPi extends Term {
  /// The domain.
  final Term domain;

  /// The codomain.
  final Term codomain;

  /// Whether the binder is implicit.
  final bool implicit;

  /// Creates a Pi type.
  const TPi(this.domain, this.codomain, {this.implicit = false});

  @override
  bool operator ==(Object other) =>
      other is TPi &&
      other.domain == domain &&
      other.codomain == codomain &&
      other.implicit == implicit;

  @override
  int get hashCode => Object.hash('TPi', domain, codomain, implicit);

  @override
  String toString() => '(${implicit ? 'implicit ' : ''}$domain -> $codomain)';
}

/// Inductive type application `D params indices`.
final class TData extends Term {
  /// The inductive id.
  final String name;

  /// Parameters followed by indices.
  final List<Term> args;

  /// Level arguments instantiated at the reference.
  final List<Level> levels;

  /// Creates a data application.
  const TData(this.name, this.args, {this.levels = const <Level>[]});

  @override
  bool operator ==(Object other) {
    if (other is! TData ||
        other.name != name ||
        other.args.length != args.length ||
        !_sameLevels(other.levels, levels)) {
      return false;
    }
    for (var i = 0; i < args.length; i++) {
      if (other.args[i] != args[i]) return false;
    }
    return true;
  }

  @override
  int get hashCode =>
      Object.hash('TData', name, Object.hashAll(args), Object.hashAll(levels));

  @override
  String toString() => args.isEmpty ? name : '$name $args';
}

/// Constructor application `C params args`.
final class TConstr extends Term {
  /// The inductive id.
  final String dataName;

  /// The constructor name.
  final String ctorName;

  /// Parameters followed by constructor arguments.
  final List<Term> args;

  /// Level arguments inherited from the enclosing inductive.
  final List<Level> levels;

  /// Creates a constructor application.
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
        !_sameLevels(other.levels, levels)) {
      return false;
    }
    for (var i = 0; i < args.length; i++) {
      if (other.args[i] != args[i]) return false;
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
  String toString() => args.isEmpty ? ctorName : '$ctorName $args';
}

/// A derived eliminator head `D.case(B)`.
final class TRec extends Term {
  /// The inductive id.
  final String dataName;

  /// Optional motive-sort override.
  final Term? motiveSort;

  /// The branch set, in constructor declaration order.
  final List<String> branches;

  /// Level arguments instantiated at the reference.
  final List<Level> levels;

  /// Creates a recursor head.
  const TRec(
    this.dataName, {
    this.motiveSort,
    required this.branches,
    this.levels = const <Level>[],
  });

  @override
  bool operator ==(Object other) =>
      other is TRec &&
      other.dataName == dataName &&
      other.motiveSort == motiveSort &&
      _sameLevels(other.levels, levels) &&
      _sameList(other.branches, branches);

  @override
  int get hashCode => Object.hash(
    'TRec',
    dataName,
    motiveSort,
    Object.hashAll(levels),
    Object.hashAll(branches),
  );

  @override
  String toString() => '$dataName.case(${branches.join(',')})';
}

/// A combined mutual-block recursor head.
///
/// `members` are the block's inductive ids in declaration order, `member`
/// is the eliminated member, `motiveSorts` is parallel to `members` (null
/// means the member's declared sort), and `branches` lists every
/// constructor of every member in block order.
final class TMutualRec extends Term {
  /// The block member ids in declaration order.
  final List<String> members;

  /// The eliminated member id, one of [members].
  final String member;

  /// Motive-sort overrides, parallel to [members].
  final List<Term?> motiveSorts;

  /// The branch set, in block constructor order.
  final List<String> branches;

  /// Level arguments for the concatenated block list.
  final List<Level> levels;

  /// Creates a block recursor head.
  const TMutualRec(
    this.members,
    this.member,
    this.motiveSorts,
    this.branches, {
    this.levels = const <Level>[],
  });

  @override
  bool operator ==(Object other) =>
      other is TMutualRec &&
      other.member == member &&
      _sameList(other.members, members) &&
      _sameList(other.motiveSorts, motiveSorts) &&
      _sameList(other.branches, branches) &&
      _sameLevels(other.levels, levels);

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
  String toString() => '$member.mutual(${branches.join(',')})';
}

/// One match arm.
final class MatchCase {
  /// The constructor name, or null for a wildcard.
  final String? ctorName;

  /// The number of pattern binders.
  final int nBinders;

  /// The arm body.
  final Term body;

  /// Creates a match arm.
  const MatchCase(this.ctorName, this.nBinders, this.body);
}

/// Match sugar.
final class TMatch extends Term {
  /// The scrutinee.
  final Term scrutinee;

  /// The motive, or null when the expected type supplies it.
  final Term? motive;

  /// The arms.
  final List<MatchCase> cases;

  /// Creates a match.
  const TMatch(this.scrutinee, this.motive, this.cases);

  @override
  bool operator ==(Object other) =>
      other is TMatch &&
      other.scrutinee == scrutinee &&
      other.motive == motive &&
      _sameList(other.cases, cases);

  @override
  int get hashCode =>
      Object.hash('TMatch', scrutinee, motive, Object.hashAll(cases));

  @override
  String toString() => 'match $scrutinee { $cases }';
}

/// Projection sugar.
final class TProj extends Term {
  /// The record expression.
  final Term expr;

  /// The field name.
  final String field;

  /// Creates a projection.
  const TProj(this.expr, this.field);

  @override
  bool operator ==(Object other) =>
      other is TProj && other.expr == expr && other.field == field;

  @override
  int get hashCode => Object.hash('TProj', expr, field);

  @override
  String toString() => '$expr.$field';
}

/// Quotient formation `Quot A R` with its stored sort term.
final class TQuot extends Term {
  /// The carrier type.
  final Term carrier;

  /// The relation `A -> A -> Prop`.
  final Term relation;

  /// The stored sort term: `type`, `prop`, or `sprop`.
  final Term sort;

  /// Creates a quotient type.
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
  String toString() => 'Quot($carrier, $relation : $sort)';
}

/// A quotient injection `Quot.mk a` with its stored sort term.
final class TQuotMk extends Term {
  /// The injected carrier element.
  final Term arg;

  /// The stored quotient sort term.
  final Term sort;

  /// Creates a quotient injection.
  const TQuotMk(this.arg, this.sort);

  @override
  bool operator ==(Object other) =>
      other is TQuotMk && other.arg == arg && other.sort == sort;

  @override
  int get hashCode => Object.hash('TQuotMk', arg, sort);

  @override
  String toString() => 'mk($arg : $sort)';
}

/// The induced map `Quot.lift f h`.
final class TQuotLift extends Term {
  /// The function on the carrier.
  final Term fn;

  /// The compatibility proof.
  final Term proof;

  /// Creates a quotient lift.
  const TQuotLift(this.fn, this.proof);

  @override
  bool operator ==(Object other) =>
      other is TQuotLift && other.fn == fn && other.proof == proof;

  @override
  int get hashCode => Object.hash('TQuotLift', fn, proof);

  @override
  String toString() => 'Quot.lift($fn, $proof)';
}

/// A quotient soundness proof `Quot.sound h`.
final class TQuotSound extends Term {
  /// The left carrier element.
  final Term lhs;

  /// The right carrier element.
  final Term rhs;

  /// The relation witness.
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
  String toString() => 'Quot.sound($lhs, $rhs, $proof)';
}

/// The propositional quotient eliminator `Quot.ind P h`.
final class TQuotInd extends Term {
  /// The motive `(q : Quot A R) -> Prop`.
  final Term motive;

  /// The injection proof `(a : A) -> P (mk a)`.
  final Term proof;

  /// Creates a quotient eliminator.
  const TQuotInd(this.motive, this.proof);

  @override
  bool operator ==(Object other) =>
      other is TQuotInd && other.motive == motive && other.proof == proof;

  @override
  int get hashCode => Object.hash('TQuotInd', motive, proof);

  @override
  String toString() => 'Quot.ind($motive, $proof)';
}

/// Shifts free de Bruijn indices in [term] by [by] at or above [cutoff].
Term shiftTerm(Term term, int by, [int cutoff = 0]) {
  if (by == 0) return term;
  return switch (term) {
    TType() || TProp() || TSProp() || TTop() => term,
    TBound(:final index) => TBound(index >= cutoff ? index + by : index),
    TApp(:final fn, :final arg) => TApp(
      shiftTerm(fn, by, cutoff),
      shiftTerm(arg, by, cutoff),
    ),
    TLam(:final domain, :final body, :final implicit) => TLam(
      shiftTerm(domain, by, cutoff),
      shiftTerm(body, by, cutoff + 1),
      implicit: implicit,
    ),
    TPi(:final domain, :final codomain, :final implicit) => TPi(
      shiftTerm(domain, by, cutoff),
      shiftTerm(codomain, by, cutoff + 1),
      implicit: implicit,
    ),
    TData(:final name, :final args, :final levels) => TData(name, [
      for (final arg in args) shiftTerm(arg, by, cutoff),
    ], levels: levels),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [
        for (final arg in args) shiftTerm(arg, by, cutoff),
      ], levels: levels),
    TRec(:final dataName, :final motiveSort, :final branches, :final levels) =>
      TRec(
        dataName,
        motiveSort:
            motiveSort == null ? null : shiftTerm(motiveSort, by, cutoff),
        branches: branches,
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
            sort == null ? null : shiftTerm(sort, by, cutoff),
        ],
        branches,
        levels: levels,
      ),
    TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
      shiftTerm(scrutinee, by, cutoff),
      motive == null ? null : shiftTerm(motive, by, cutoff),
      [
        for (final c in cases)
          MatchCase(
            c.ctorName,
            c.nBinders,
            shiftTerm(c.body, by, cutoff + c.nBinders),
          ),
      ],
    ),
    TProj(:final expr, :final field) => TProj(
      shiftTerm(expr, by, cutoff),
      field,
    ),
    TQuot(:final carrier, :final relation, :final sort) => TQuot(
      shiftTerm(carrier, by, cutoff),
      shiftTerm(relation, by, cutoff),
      shiftTerm(sort, by, cutoff),
    ),
    TQuotMk(:final arg, :final sort) => TQuotMk(
      shiftTerm(arg, by, cutoff),
      shiftTerm(sort, by, cutoff),
    ),
    TQuotLift(:final fn, :final proof) => TQuotLift(
      shiftTerm(fn, by, cutoff),
      shiftTerm(proof, by, cutoff),
    ),
    TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
      shiftTerm(lhs, by, cutoff),
      shiftTerm(rhs, by, cutoff),
      shiftTerm(proof, by, cutoff),
    ),
    TQuotInd(:final motive, :final proof) => TQuotInd(
      shiftTerm(motive, by, cutoff),
      shiftTerm(proof, by, cutoff),
    ),
  };
}

/// Whether [term] mentions its innermost enclosing binder, after accounting
/// for the binders [term] itself introduces.
///
/// `(x: A) -> x` mentions it; `(x: A) -> A` does not. The quotient lift uses
/// this to require a non-dependent result type, matching the kernel rule.
bool mentionsEnclosingBinder(Term term) {
  final stack = <(Term, int)>[(term, 0)];
  while (stack.isNotEmpty) {
    final (current, depth) = stack.removeLast();
    switch (current) {
      case TBound(:final index):
        if (index == depth) return true;
      case TType() || TProp() || TSProp() || TTop():
        break;
      case TApp(:final fn, :final arg):
        stack.add((fn, depth));
        stack.add((arg, depth));
      case TLam(:final domain, :final body):
        stack.add((domain, depth));
        stack.add((body, depth + 1));
      case TPi(:final domain, :final codomain):
        stack.add((domain, depth));
        stack.add((codomain, depth + 1));
      case TData(:final args) || TConstr(:final args):
        for (final arg in args) {
          stack.add((arg, depth));
        }
      case TRec(:final motiveSort):
        if (motiveSort != null) stack.add((motiveSort, depth));
      case TMutualRec(:final motiveSorts):
        for (final sort in motiveSorts) {
          if (sort != null) stack.add((sort, depth));
        }
      case TMatch(:final scrutinee, :final motive, :final cases):
        stack.add((scrutinee, depth));
        if (motive != null) stack.add((motive, depth));
        for (final c in cases) {
          stack.add((c.body, depth + c.nBinders));
        }
      case TProj(:final expr):
        stack.add((expr, depth));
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
    }
  }
  return false;
}

bool _sameList<T>(List<T> a, List<T> b) {
  if (a.length != b.length) return false;
  for (var i = 0; i < a.length; i++) {
    if (a[i] != b[i]) return false;
  }
  return true;
}

/// A compact diagnostic rendering of a term.
String prettyTerm(Term term) => switch (term) {
  TType(:final level) =>
    level == const LConst(0) ? 'Type' : 'Type (${prettyLevel(level)})',
  TProp() => 'Prop',
  TSProp() => 'SProp',
  TBound(:final index) => '?$index',
  TTop(:final name) => name,
  TApp(:final fn, :final arg) => '(${prettyTerm(fn)} ${prettyTerm(arg)})',
  TLam(:final domain, :final body, :final implicit) =>
    '(${implicit ? '{' : '('}x: ${prettyTerm(domain)}${implicit ? '}' : ')'} '
        '=> ${prettyTerm(body)})',
  TPi(:final domain, :final codomain, :final implicit) =>
    '(${implicit ? '{' : '('}x: ${prettyTerm(domain)}${implicit ? '}' : ')'} '
        '-> ${prettyTerm(codomain)})',
  TData(:final name, :final args) =>
    args.isEmpty ? name : '$name ${args.map(prettyTerm).join(' ')}',
  TConstr(:final ctorName, :final args) =>
    args.isEmpty ? ctorName : '$ctorName ${args.map(prettyTerm).join(' ')}',
  TRec(:final dataName, :final branches) =>
    '$dataName.case(${branches.join(',')})',
  TMutualRec(:final member, :final branches) =>
    '$member.mutual(${branches.join(',')})',
  TMatch(:final scrutinee, :final cases) =>
    'match ${prettyTerm(scrutinee)} { '
        '${cases.map((c) {
          final binders = [for (var i = 0; i < c.nBinders; i++) '?$i'].join(' ');
          return 'case ${c.ctorName ?? '_'}'
              '${binders.isEmpty ? '' : ' $binders'} => ${prettyTerm(c.body)}';
        }).join(' ')} }',
  TProj(:final expr, :final field) => '${prettyTerm(expr)}.$field',
  TQuot(:final carrier, :final relation, :final sort) =>
    'Quot(${prettyTerm(carrier)}, ${prettyTerm(relation)} : '
        '${prettyTerm(sort)})',
  TQuotMk(:final arg, :final sort) =>
    'mk(${prettyTerm(arg)} : ${prettyTerm(sort)})',
  TQuotLift(:final fn, :final proof) =>
    'Quot.lift(${prettyTerm(fn)}, ${prettyTerm(proof)})',
  TQuotSound(:final lhs, :final rhs, :final proof) =>
    'Quot.sound(${prettyTerm(lhs)}, ${prettyTerm(rhs)}, ${prettyTerm(proof)})',
  TQuotInd(:final motive, :final proof) =>
    'Quot.ind(${prettyTerm(motive)}, ${prettyTerm(proof)})',
};

bool _sameLevels(List<Level> a, List<Level> b) {
  if (a.length != b.length) return false;
  for (var i = 0; i < a.length; i++) {
    if (a[i] != b[i]) return false;
  }
  return true;
}

/// Substitute declaration level variables into [term].
Term substituteLevelParams(Term term, List<Level> levels) {
  if (levels.isEmpty) return term;
  final vars = <int, Level>{
    for (var i = 0; i < levels.length; i++) i: levels[i],
  };
  Level lv(Level l) => substituteLevel(l, vars);
  Term walk(Term t) => switch (t) {
    TType(:final level) => TType(lv(level)),
    TProp() || TSProp() || TBound() => t,
    TTop(:final name, :final levels) => TTop(
      name,
      levels: [for (final l in levels) lv(l)],
    ),
    TApp(:final fn, :final arg) => TApp(walk(fn), walk(arg)),
    TLam(:final domain, :final body, :final implicit) => TLam(
      walk(domain),
      walk(body),
      implicit: implicit,
    ),
    TPi(:final domain, :final codomain, :final implicit) => TPi(
      walk(domain),
      walk(codomain),
      implicit: implicit,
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
    TRec(:final dataName, :final motiveSort, :final branches, :final levels) =>
      TRec(
        dataName,
        motiveSort: motiveSort == null ? null : walk(motiveSort),
        branches: branches,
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
    TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
      walk(scrutinee),
      motive == null ? null : walk(motive),
      [for (final c in cases) MatchCase(c.ctorName, c.nBinders, walk(c.body))],
    ),
    TProj(:final expr, :final field) => TProj(walk(expr), field),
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
