/// Universe levels: algebra, elaboration syntax, diagnostics, and
/// metavariable finalization.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/level.dart';
import 'package:doxa/src/meta.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/prelude.dart';
import 'package:doxa/src/report.dart';
import 'package:doxa/src/source.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

SProgram _parse(String src) {
  final r = parseProgram(src);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

TopEnv _check(String src) => checkProgram(_parse(src));

T _error<T extends Object>(String src) {
  try {
    _check(src);
  } catch (error) {
    if (error is T) return error;
    rethrow;
  }
  fail('expected $T for:\n$src');
}

void main() {
  group('Level algebra', () {
    test('max and successor normalize to canonical max-plus form', () {
      expect(
        normalizeLevel(const LMax(LVar(0), LSucc(LVar(0)))),
        const LSucc(LVar(0)),
      );
      expect(
        levelMax(const LLevel(2), const LMax(LVar(1), LSucc(LVar(1)))),
        const LMax(LLevel(2), LSucc(LVar(1))),
      );
      expect(levelSucc(const LLevel(0)), const LLevel(1));
      expect(levelSucc(levelSucc(const LLevel(0))), const LLevel(2));
      expect(levelContainsMeta(const LMax(LVar(0), LMeta(3))), isTrue);
      expect(levelMetaIds(const LMax(LVar(0), LMeta(3))), {3});
      expect(levelVarIndices(const LMax(LVar(0), LSucc(LVar(2)))), {0, 2});
    });

    test('entailment compares canonical max-plus forms', () {
      expect(levelLeq(const LVar(0), levelSucc(const LVar(0))), isTrue);
      expect(levelLeq(levelSucc(const LVar(0)), const LVar(0)), isFalse);
      expect(levelLeq(const LLevel(1), const LSucc(LVar(0))), isTrue);
      expect(levelLeq(const LVar(0), const LLevel(1)), isFalse);
      expect(levelLeq(const LLevel(2), const LLevel(3)), isTrue);
      expect(levelLeq(const LLevel(3), const LLevel(2)), isFalse);
      expect(
        levelEq(const LMax(LVar(0), LVar(1)), const LMax(LVar(1), LVar(0))),
        isTrue,
      );
      expect(
        levelLeq(
          const LMax(LVar(0), LSucc(LVar(1))),
          const LMax(LSucc(LVar(0)), LSucc(LVar(1))),
        ),
        isTrue,
      );
    });

    test('imax decisions enumerate the zero and positive guards', () {
      expect(levelEq(const LImax(LVar(0), LLevel(0)), const LLevel(0)), isTrue);
      expect(
        levelEq(
          const LImax(LVar(0), LSucc(LVar(1))),
          const LMax(LVar(0), LSucc(LVar(1))),
        ),
        isTrue,
      );
      expect(
        levelEq(const LImax(LVar(0), LVar(1)), const LMax(LVar(0), LVar(1))),
        isFalse,
      );
      expect(
        levelLeq(const LImax(LVar(0), LVar(1)), const LMax(LVar(0), LVar(1))),
        isTrue,
      );
      expect(
        levelLeq(
          const LSucc(LImax(LVar(0), LVar(1))),
          const LSucc(LMax(LVar(0), LVar(1))),
        ),
        isTrue,
      );
      expect(
        levelLeq(
          const LSucc(LMax(LVar(0), LVar(1))),
          const LSucc(LImax(LVar(0), LVar(1))),
        ),
        isFalse,
      );
      expect(levelEq(const LImax(LVar(0), LVar(0)), const LVar(0)), isTrue);
      // The fresh variable for guard u0 must not capture the non-guard u1.
      expect(levelLeq(const LImax(LVar(1), LVar(0)), const LVar(0)), isFalse);
    });

    test('substitution rewrites constants, variables, and metavariables', () {
      final substituted = substituteLevel(
        const LMax(LVar(0), LSucc(LVar(1))),
        vars: {0: const LSucc(LVar(2)), 1: const LLevel(3)},
        metas: {4: const LVar(0)},
      );
      expect(
        levelEq(substituted, const LMax(LSucc(LVar(2)), LLevel(4))),
        isTrue,
      );
      expect(
        levelEq(
          substituteLevel(const LMeta(4), metas: {4: const LSucc(LVar(0))}),
          const LSucc(LVar(0)),
        ),
        isTrue,
      );
      expect(
        levelEq(
          resolveLevelMetas(
            const LMax(LMeta(0), LVar(1)),
            (id) => id == 0 ? const LLevel(2) : null,
          ),
          const LMax(LLevel(2), LVar(1)),
        ),
        isTrue,
      );
    });

    test('bare metavariable component helpers', () {
      const level = LMax(LMeta(1), LSucc(LVar(0)));
      expect(bareLevelMetaId(const LMeta(1)), 1);
      expect(bareLevelMetaId(level), isNull);
      expect(hasBareLevelMetaComponent(level, 1), isTrue);
      expect(withoutBareLevelMetaComponent(level, 1), const LSucc(LVar(0)));
      expect(hasBareLevelMetaComponent(const LSucc(LMeta(1)), 1), isFalse);
      expect(withoutBareLevelMetaComponent(const LSucc(LMeta(1)), 1), isNull);
    });

    test('levelCompare is a deterministic total order', () {
      final levels = <Level>[
        const LMeta(2),
        const LVar(1),
        const LLevel(3),
        const LLevel(0),
        const LVar(0),
        const LMax(LVar(0), LVar(1)),
      ];
      for (final a in levels) {
        expect(levelCompare(a, a), 0);
        for (final b in levels) {
          final forward = levelCompare(a, b);
          final backward = levelCompare(b, a);
          expect(forward, -backward, reason: '$a vs $b');
        }
      }
      expect(levelCompare(const LLevel(0), const LVar(0)), lessThan(0));
      expect(levelCompare(const LVar(0), const LMeta(0)), lessThan(0));
      final first = [...levels]..sort(levelCompare);
      final second = [...levels.reversed]..sort(levelCompare);
      expect(first, second);
    });

    test('substituteLevelParams rewrites every level-bearing term node', () {
      const term = TTop('f', levels: [LVar(0)]);
      expect(
        substituteLevelParams(term, const [LLevel(2)]),
        const TTop('f', levels: [LLevel(2)]),
      );
      const data = TData('D', [TBound(0)], levels: [LVar(0)]);
      expect(
        substituteLevelParams(data, const [LLevel(1)]),
        const TData('D', [TBound(0)], levels: [LLevel(1)]),
      );
      const ctor = TConstr('D', 'c', [TBound(0)], levels: [LVar(0)]);
      expect(
        substituteLevelParams(ctor, const [LLevel(1)]),
        const TConstr('D', 'c', [TBound(0)], levels: [LLevel(1)]),
      );
      const rec = TRec('D', motiveSort: TType(LVar(0)), levels: [LVar(0)]);
      expect(
        substituteLevelParams(rec, const [LLevel(3)]),
        const TRec('D', motiveSort: TType(LLevel(3)), levels: [LLevel(3)]),
      );
      const mutual = TMutualRec(
        ['D', 'E'],
        'D',
        [TType(LVar(0)), null],
        ['c'],
        levels: [LVar(0)],
      );
      expect(
        substituteLevelParams(mutual, const [LLevel(4)]),
        const TMutualRec(
          ['D', 'E'],
          'D',
          [TType(LLevel(4)), null],
          ['c'],
          levels: [LLevel(4)],
        ),
      );
    });
  });

  group('Level syntax and elaboration', () {
    test('explicit level arguments and omitted level inference agree', () {
      final env = _check('''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Box.{u}[A: Type u] : Type u {
  box : A -> Box A;
}

val id.{u} : (A: Type u) -> A -> A := (A: Type u) => (x: A) => x

val idNat : Nat := id Nat zero
val idNat0 : Nat := id.{0} Nat zero
val idLevel : Type 0 := id.{succ 0} (Type 0) Nat
val boxNat : Box Nat := box zero
val boxLevel : Box (Type 0) := box.{succ 0} Nat
''');
      final id = env.bindings.firstWhere((b) => b.name == 'id');
      expect(id.levelParams, ['u']);
      expect(id.type, isA<TPi>());
      final domain = (id.type as TPi).domain;
      expect(domain, const TType(LVar(0)));

      final idNat = env.bindings.firstWhere((b) => b.name == 'idNat');
      expect(_topLevelsIn(idNat.term), contains(equals([const LLevel(0)])));
      final idNat0 = env.bindings.firstWhere((b) => b.name == 'idNat0');
      expect(_topLevelsIn(idNat0.term), contains(equals([const LLevel(0)])));
      final idLevel = env.bindings.firstWhere((b) => b.name == 'idLevel');
      expect(_topLevelsIn(idLevel.term), contains(equals([const LLevel(1)])));

      final boxNat = env.bindings.firstWhere((b) => b.name == 'boxNat');
      expect(
        boxNat.type,
        const TData('Box', [TData('Nat', [])], levels: [LLevel(0)]),
      );
      final boxLevel = env.bindings.firstWhere((b) => b.name == 'boxLevel');
      expect(
        boxLevel.type,
        const TData('Box', [TType(LLevel(0))], levels: [LLevel(1)]),
      );
    });

    test('polymorphic typeclasses and instances use level arguments', () {
      final env = _check('''
data Nat: Type {
  zero: Nat;
}

data Box.{u}[A: Type (u)]: Type (u) {
  box: A -> Box A;
}

typeclass IdClass.{u}[A: Type (u)] {
  fun same(x: A): A;
}

impl.{u} [A: Type (u)] IdClass[Box A] {
  fun same(x: Box A): Box A := x;
}

fun sameVia.{u}[A: Type (u)](inst: IdClass.{u} A, x: A): A := same x

val sameBox: Box Nat := same (box zero)
''');
      expect(env.bindings.any((b) => b.name == 'sameBox'), isTrue);
      expect(env.bindings.any((b) => b.name == 'sameVia'), isTrue);
    });

    test('a polymorphic data recursor substitutes its level arguments', () {
      final env = _check('''
data Nat: Type {
  zero: Nat;
  succ: Nat -> Nat;
}

data Box.{u}[A: Type (u)]: Type (u) {
  box: A -> Box A;
}

fun unbox.{u}[A: Type (u)](b: Box A): A :=
  Box.rec.{u} A ((_: Box A) => A) ((x: A) => x) b

val boxed: Box Nat := box zero
val unboxed: Nat := unbox Nat boxed
''');
      expect(env.bindings.any((b) => b.name == 'unbox'), isTrue);
      expect(env.bindings.any((b) => b.name == 'unboxed'), isTrue);
    });

    test('an unknown level variable is rejected', () {
      final error = _error<UnknownLevelVariable>(
        'val bad.{u}: Type v := Type\n',
      );
      expect(error.name, 'v');
    });

    test('a duplicate level parameter is rejected', () {
      final error = _error<DuplicateLevelParam>(
        'val bad.{u, u}: Type := Type\n',
      );
      expect(error.name, 'u');
    });

    test('an explicit level application with the wrong arity is rejected', () {
      final error = _error<LevelAppArityMismatch>('''
data A : Type {
  a : A;
}

val bad : A := A.{0}
''');
      expect(error.target, 'A');
      expect(error.expected, 0);
      expect(error.actual, 1);
    });

    test('level parameters on a typeclass method are rejected', () {
      final error = _error<UnexpectedLevelParams>(
        'typeclass C { fun m.{v}(x: Prop): Prop; }\n',
      );
      expect(error.target, 'C.m');
    });

    test('level parameters on an impl method are rejected', () {
      final error = _error<UnexpectedLevelParams>(
        'typeclass C[A: Type] { fun m(x: A): A; } '
        'impl[A: Type] C[A] { fun m.{v}(x: A): A := x; }\n',
      );
      expect(error.target, 'm');
    });

    test('an unsatisfiable level system reports LevelConstraintFailed', () {
      final error = _error<LevelConstraintFailed>('''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

fun f.{u}(A: Type u): Type u := A

val bad : Type 0 := f (Type 0)
''');
      expect(error.left, isNotEmpty);
      expect(error.right, contains('?u'));
    });

    test('an occurs check fails the level constraint', () {
      final metas = MetaContext();
      final meta = metas.freshLevelMeta();
      final result = conv(
        0,
        VType(LMeta(meta)),
        VType(LSucc(LMeta(meta))),
        metas: metas,
      );
      expect(result, isA<ConvPostponed>());
      final constraint = metas.constraints.single as DeferredLevelConstraint;
      expect(constraint.state, PostponedConstraintState.failed);
      expect(constraint.occursCheckMetaId, meta);
    });

    test('a symbolic level inequality stays pending with its metas', () {
      final metas = MetaContext();
      final left = metas.freshLevelMeta();
      final right = metas.freshLevelMeta();
      final result = subtype(
        0,
        VType(LMeta(left)),
        VType(LMeta(right)),
        metas: metas,
      );
      expect(result, isA<ConvPostponed>());
      final constraint = metas.constraints.single as DeferredLevelConstraint;
      expect(constraint.relation, LevelConstraintRelation.leq);
      expect(constraint.state, PostponedConstraintState.pending);
      expect(constraint.unsolvedLevelMetaIds, [left, right]);
    });

    test('the three level diagnostics render distinct messages', () {
      final source = SourceFile(filename: 'x.doxa', text: 'val x := Type\n');
      const span = DoxaSpan(0, 5);
      final failed = reportElabError(
        source,
        const LevelConstraintFailed(
          constraintId: 2,
          relation: '=',
          left: '?u0',
          right: '0',
          span: span,
          substitution: '{}',
        ),
      );
      final unsolved = reportElabError(
        source,
        const UnsolvedLevelConstraint(
          constraintId: 3,
          relation: '<=',
          left: '?u1',
          right: '1',
          unsolvedLevelMetaIds: [1],
          span: span,
        ),
      );
      final occurs = reportElabError(
        source,
        const UnsolvedLevelMeta(4, 'level occurs check', span),
      );
      expect(failed, contains('level constraint failed'));
      expect(failed, contains('constraint #2'));
      expect(unsolved, contains('unsolved level constraint'));
      expect(unsolved, contains('unsolved level metavariables: 1'));
      expect(occurs, contains('unsolved level metavariable'));
      expect(occurs, contains('?u4'));
    });
  });

  group('Level finalization and boundaries', () {
    DeclResult syntheticResult(
      MetaContext metas, {
      Term type = const TType(LLevel(1)),
      Term term = const TType(LLevel(0)),
    }) => (
      bindings: [
        TopBinding(name: 'x', type: type, term: term, span: DoxaSpan.synthetic),
      ],
      dataDecls: const <DataDecl>[],
      corecursiveGroup: null,
      prescopeBindings: false,
      metas: metas,
      classRegistry: const <String, ClassInfo>{},
      namespaceBindings: const <String, Set<String>>{},
    );

    void finalizeMeta(MetaContext metas) {
      checkDeclResult(TopEnv.empty, syntheticResult(metas));
    }

    test('a late lower bound solves to the larger successor', () {
      final metas = MetaContext();
      final meta = metas.freshLevelMeta();
      subtype(0, const VType(LVar(0)), VType(LMeta(meta)), metas: metas);
      subtype(0, const VType(LSucc(LVar(0))), VType(LMeta(meta)), metas: metas);
      finalizeMeta(metas);
      expect(
        levelEq(metas.levelSolutionOf(meta), const LSucc(LVar(0))),
        isTrue,
      );
    });

    test('independent lower bounds solve to their maximum', () {
      final metas = MetaContext();
      final meta = metas.freshLevelMeta();
      subtype(0, const VType(LVar(0)), VType(LMeta(meta)), metas: metas);
      subtype(0, const VType(LVar(1)), VType(LMeta(meta)), metas: metas);
      finalizeMeta(metas);
      expect(
        levelEq(metas.levelSolutionOf(meta), const LMax(LVar(0), LVar(1))),
        isTrue,
      );
    });

    test('an initially unconstrained meta accepts a later lower bound', () {
      final metas = MetaContext();
      final meta = metas.freshLevelMeta();
      subtype(0, const VType(LSucc(LVar(0))), VType(LMeta(meta)), metas: metas);
      finalizeMeta(metas);
      expect(
        levelEq(metas.levelSolutionOf(meta), const LSucc(LVar(0))),
        isTrue,
      );
    });

    test('a hard equality conflicting with a lower bound fails', () {
      final metas = MetaContext();
      final meta = metas.freshLevelMeta();
      DeferredLevelConstraint pending(
        int id,
        Level left,
        Level right,
        LevelConstraintRelation relation,
      ) {
        final constraint = DeferredLevelConstraint(
          id: id,
          origin: DoxaSpan.synthetic,
          left: left,
          right: right,
          relation: relation,
        );
        constraint.retry = () => ConstraintRetryOutcome.pending;
        return constraint;
      }

      metas.addConstraint(
        pending(0, LMeta(meta), const LVar(0), LevelConstraintRelation.eq),
      );
      metas.addConstraint(
        pending(
          1,
          const LSucc(LVar(0)),
          LMeta(meta),
          LevelConstraintRelation.leq,
        ),
      );
      expect(() => finalizeMeta(metas), throwsA(isA<LevelConstraintFailed>()));
    });

    test('a disjunctive maximum resolves by meta allocation order', () {
      final metas = MetaContext();
      final first = metas.freshLevelMeta();
      final second = metas.freshLevelMeta();
      subtype(
        0,
        const VType(LLevel(1)),
        VType(LMax(LMeta(first), LMeta(second))),
        metas: metas,
      );
      finalizeMeta(metas);
      expect(metas.levelSolutionOf(first), const LLevel(0));
      expect(metas.levelSolutionOf(second), const LLevel(1));
    });

    test('a term containing a meta materializes after a later equality', () {
      final metas = MetaContext();
      final meta = metas.freshLevelMeta();
      final result = syntheticResult(
        metas,
        type: const TType(LSucc(LMeta(0))),
        term: const TType(LMeta(0)),
      );
      final equal = conv(
        0,
        VType(LMeta(meta)),
        const VType(LVar(0)),
        metas: metas,
      );
      expect(equal, isA<ConvPostponed>());
      expect(metas.isLevelSolved(meta), isTrue);
      final bindings = checkDeclResult(TopEnv.empty, result);
      expect(termContainsLevelMeta(bindings.single.type), isFalse);
      expect(termContainsLevelMeta(bindings.single.term), isFalse);
      expect(bindings.single.type, const TType(LSucc(LVar(0))));
      expect(bindings.single.term, const TType(LVar(0)));
    });

    test('snapshot and restore roll back a solved meta and its constraint', () {
      final metas = MetaContext();
      final meta = metas.freshLevelMeta();
      subtype(0, VType(LMeta(meta)), const VType(LLevel(1)), metas: metas);
      expect(metas.constraints, hasLength(1));
      final snapshot = metas.snapshot();
      metas.solveLevel(meta, const LLevel(0));
      expect(metas.isLevelSolved(meta), isTrue);
      expect(metas.constraints, isEmpty);
      metas.restore(snapshot);
      expect(metas.isLevelSolved(meta), isFalse);
      expect(metas.constraints, hasLength(1));
      final restored = metas.constraints.single as DeferredLevelConstraint;
      expect(restored.state, PostponedConstraintState.pending);
    });

    test('checked declarations contain no level metavariables', () {
      final env = _check('''
data Two.{w}[A: Type w, B: Type w] : Type w {
  mkTwo : A -> B -> Two A B;
}

fun same.{u, v}(A: Type u, B: Type v, a: A, b: B): Two A B :=
  mkTwo a b
''');
      expect(_envContainsLevelMeta(env), isFalse);
    });

    test('the declaration boundary reports UnsolvedLevelMeta', () {
      final metas = MetaContext();
      final meta = metas.freshLevelMeta();
      final result = conv(
        0,
        VType(LMeta(meta)),
        const VType(LSucc(LMeta(0))),
        metas: metas,
      );
      expect(result, isA<ConvPostponed>());
      expect(() => finalizeMeta(metas), throwsA(isA<UnsolvedLevelMeta>()));
    });

    test('the declaration boundary reports UnsolvedLevelConstraint', () {
      final metas = MetaContext();
      final meta = metas.freshLevelMeta();
      final constraint = DeferredLevelConstraint(
        id: 0,
        origin: DoxaSpan.synthetic,
        left: LMeta(meta),
        right: LMeta(meta),
        relation: LevelConstraintRelation.leq,
      )..retry = () => ConstraintRetryOutcome.pending;
      metas.addConstraint(constraint);
      expect(
        () => finalizeMeta(metas),
        throwsA(isA<UnsolvedLevelConstraint>()),
      );
    });

    test('a meta equation with max reduces to a pending lower bound', () {
      final metas = MetaContext();
      final meta = metas.freshLevelMeta();
      final result = conv(
        0,
        VType(LMeta(meta)),
        const VType(LMax(LMeta(0), LVar(0))),
        metas: metas,
      );
      expect(result, isA<ConvPostponed>());
      final constraint = metas.constraints.single as DeferredLevelConstraint;
      expect(constraint.state, PostponedConstraintState.pending);
      expect(constraint.relation, LevelConstraintRelation.leq);
      finalizeMeta(metas);
      expect(levelEq(metas.levelSolutionOf(meta), const LVar(0)), isTrue);
    });

    test('nested imax levels normalize without crashing', () {
      const nested = LMax(LMax(LImax(LVar(0), LVar(1)), LVar(2)), LVar(3));
      final normalized = normalizeLevel(nested);
      expect(levelContainsImax(normalized), isTrue);
      expect(normalizeLevel(normalized), normalized);
      expect(
        levelLeq(
          const LImax(LVar(0), LMax(LVar(1), LVar(2))),
          const LMax(LVar(0), LMax(LVar(1), LVar(2))),
        ),
        isTrue,
      );
      expect(
        levelEq(
          const LImax(LVar(0), LMax(LVar(1), LVar(2))),
          const LMax(LVar(0), LMax(LVar(1), LVar(2))),
        ),
        isFalse,
      );
      final env = _check('''
val big.{u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16}:
    Type (succ (imax u0 u1)) := Type (imax u0 u1)

val nested.{u, v, w, z}:
    Type (succ (max (max (imax u v) w) z)) :=
  Type (max (max (imax u v) w) z)
''');
      expect(env.bindings.any((b) => b.name == 'big'), isTrue);
      expect(env.bindings.any((b) => b.name == 'nested'), isTrue);
    });
  });

  group('Polymorphic prelude Eq', () {
    test('prelude Eq carries a level parameter and no level metavariables', () {
      final prelude = loadPrelude();
      final eq = prelude.dataDecls.firstWhere((d) => d.name == 'Eq');
      expect(eq.levelParams, ['u']);
      expect(eq.params.single.type, const TType(LVar(0)));
      expect(eq.ctors.single.type, isA<TPi>());
      final rec = prelude.bindings.firstWhere((b) => b.name == 'Eq.rec');
      final rect = prelude.bindings.firstWhere((b) => b.name == 'Eq.rect');
      expect(rec.levelParams, ['u']);
      expect(rect.levelParams, ['u']);
      final env = TopEnv(
        prelude.bindings,
        prelude.dataDecls,
        const {},
        prelude.namespaceBindings,
      );
      expect(_envContainsLevelMeta(env), isFalse);
    });

    test(
      'Eq elaborates at level 0 and level 1; = infers the carrier level',
      () {
        final prelude = loadPrelude();
        var env = TopEnv(
          prelude.bindings,
          prelude.dataDecls,
          const {},
          prelude.namespaceBindings,
        );
        const src = '''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

val eq0 : Eq Nat zero zero := refl zero
val eq1 : Eq (Type 0) Nat Nat := refl Nat
val eqNat : zero = zero := refl zero
val eqType : Nat = Nat := refl Nat
''';
        for (final decl in _parse(src).decls) {
          final produced = elabDecl(env, decl);
          final runningData = [...env.dataDecls, ...produced.dataDecls];
          final running = TopEnv(env.bindings, runningData, {
            ...env.classRegistry,
            ...produced.classRegistry,
          }, env.namespaceBindings);
          final checked = checkDeclResult(running, produced);
          env = TopEnv(
            [...env.bindings, ...checked],
            runningData,
            running.classRegistry,
            mergeNamespace(env.namespaceBindings, produced.namespaceBindings),
          );
        }
        const nat = TData('Nat', <Term>[]);
        const zero = TConstr('Nat', 'zero', <Term>[]);
        TopBinding binding(String name) =>
            env.bindings.firstWhere((b) => b.name == name);
        expect(
          binding('eq0').type,
          const TData('Eq', [nat, zero, zero], levels: [LLevel(0)]),
        );
        expect(
          binding('eq1').type,
          const TData('Eq', [TType(LLevel(0)), nat, nat], levels: [LLevel(1)]),
        );
        expect(binding('eqNat').type, binding('eq0').type);
        expect(binding('eqType').type, binding('eq1').type);
        expect(_envContainsLevelMeta(env), isFalse);
      },
    );
  });
}

bool _envContainsLevelMeta(TopEnv env) {
  bool scan(Term term) => termContainsLevelMeta(term);
  for (final binding in env.bindings) {
    if (scan(binding.type) || scan(binding.term)) return true;
  }
  for (final data in env.dataDecls) {
    if (scan(data.sort)) return true;
    for (final entry in [...data.params, ...data.indices]) {
      if (scan(entry.type)) return true;
    }
    for (final ctor in data.ctors) {
      if (scan(ctor.type)) return true;
      for (final entry in ctor.args) {
        if (scan(entry.type)) return true;
      }
      if (ctor.resultIndices.any(scan)) return true;
      if (ctor.resultParams.any(scan)) return true;
    }
  }
  return false;
}

List<List<Level>> _topLevelsIn(Term term) {
  final result = <List<Level>>[];
  void walk(Term t) {
    switch (t) {
      case TTop(:final levels):
        result.add(levels);
      case TApp(:final fn, :final arg):
        walk(fn);
        walk(arg);
      case TLam(:final domain, :final body):
        walk(domain);
        walk(body);
      case TPi(:final domain, :final codomain):
        walk(domain);
        walk(codomain);
      case TLet(:final domain, :final bound, :final body):
        walk(domain);
        walk(bound);
        walk(body);
      case TData(:final args):
        for (final arg in args) {
          walk(arg);
        }
      case TConstr(:final args):
        for (final arg in args) {
          walk(arg);
        }
      case TMatch(:final scrutinee, :final motive, :final cases):
        walk(scrutinee);
        if (motive != null) walk(motive);
        for (final c in cases) {
          walk(c.body);
        }
      case TProj(:final expr):
        walk(expr);
      case TType() ||
          TUnknown() ||
          TProp() ||
          TSProp() ||
          TBound() ||
          TFree() ||
          TMeta() ||
          TRec() ||
          TMutualRec() ||
          TQuot() ||
          TQuotMk() ||
          TQuotLift() ||
          TQuotSound() ||
          TQuotInd():
        break;
    }
  }

  walk(term);
  return result;
}
