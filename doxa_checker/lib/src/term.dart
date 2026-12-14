/// The independent checker's core term representation.
///
/// This mirrors the term grammar in `docs/CORE.md` section 2 and section
/// 7.3. It deliberately has no dependency on the kernel's terms.
library;

/// A core term.
sealed class Term {
  /// Base constructor.
  const Term();
}

/// `Type n`.
final class TType extends Term {
  /// The universe level.
  final int level;

  /// Creates a universe.
  const TType(this.level);

  @override
  bool operator ==(Object other) => other is TType && other.level == level;

  @override
  int get hashCode => Object.hash('TType', level);

  @override
  String toString() => level == 0 ? 'Type' : 'Type $level';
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

  /// Creates a global reference.
  const TTop(this.name);

  @override
  bool operator ==(Object other) => other is TTop && other.name == name;

  @override
  int get hashCode => Object.hash('TTop', name);

  @override
  String toString() => name;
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

  /// Creates a data application.
  const TData(this.name, this.args);

  @override
  bool operator ==(Object other) {
    if (other is! TData ||
        other.name != name ||
        other.args.length != args.length) {
      return false;
    }
    for (var i = 0; i < args.length; i++) {
      if (other.args[i] != args[i]) return false;
    }
    return true;
  }

  @override
  int get hashCode => Object.hash('TData', name, Object.hashAll(args));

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

  /// Creates a constructor application.
  const TConstr(this.dataName, this.ctorName, this.args);

  @override
  bool operator ==(Object other) {
    if (other is! TConstr ||
        other.dataName != dataName ||
        other.ctorName != ctorName ||
        other.args.length != args.length) {
      return false;
    }
    for (var i = 0; i < args.length; i++) {
      if (other.args[i] != args[i]) return false;
    }
    return true;
  }

  @override
  int get hashCode =>
      Object.hash('TConstr', dataName, ctorName, Object.hashAll(args));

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

  /// Creates a recursor head.
  const TRec(this.dataName, {this.motiveSort, required this.branches});

  @override
  bool operator ==(Object other) =>
      other is TRec &&
      other.dataName == dataName &&
      other.motiveSort == motiveSort &&
      _sameList(other.branches, branches);

  @override
  int get hashCode =>
      Object.hash('TRec', dataName, motiveSort, Object.hashAll(branches));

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

  /// Creates a block recursor head.
  const TMutualRec(this.members, this.member, this.motiveSorts, this.branches);

  @override
  bool operator ==(Object other) =>
      other is TMutualRec &&
      other.member == member &&
      _sameList(other.members, members) &&
      _sameList(other.motiveSorts, motiveSorts) &&
      _sameList(other.branches, branches);

  @override
  int get hashCode => Object.hash(
    'TMutualRec',
    Object.hashAll(members),
    member,
    Object.hashAll(motiveSorts),
    Object.hashAll(branches),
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
    TData(:final name, :final args) => TData(name, [
      for (final arg in args) shiftTerm(arg, by, cutoff),
    ]),
    TConstr(:final dataName, :final ctorName, :final args) => TConstr(
      dataName,
      ctorName,
      [for (final arg in args) shiftTerm(arg, by, cutoff)],
    ),
    TRec(:final dataName, :final motiveSort, :final branches) => TRec(
      dataName,
      motiveSort: motiveSort == null ? null : shiftTerm(motiveSort, by, cutoff),
      branches: branches,
    ),
    TMutualRec(
      :final members,
      :final member,
      :final motiveSorts,
      :final branches,
    ) =>
      TMutualRec(members, member, [
        for (final sort in motiveSorts)
          sort == null ? null : shiftTerm(sort, by, cutoff),
      ], branches),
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
  };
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
  TType(:final level) => level == 0 ? 'Type' : 'Type $level',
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
};
