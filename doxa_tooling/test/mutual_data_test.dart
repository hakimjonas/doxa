/// Mutual `data` blocks.
library;

import 'dart:io';

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/pretty.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

SProgram _parseProg(String src) {
  final r = parseProgram(src);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

TopEnv _elab(String src) => elabProgram(_parseProg(src));

/// Elaborate and check with metavariables, as the CLI does.
TopEnv _checkProgram(String src) => checkProgram(_parseProg(src));

/// Elaborate + per-binding check, CLI-style.
TopEnv _elabAndCheck(String src) {
  final env = _elab(src);
  final acc = <TopBinding>[];
  for (final b in env.bindings) {
    final runningEnv = TopEnv(acc, env.dataDecls);
    final ctx = runningEnv.toCtx();
    check(ctx, b.term, eval(b.type, ctx.env));
    acc.add(b);
  }
  return env;
}

/// A locally declared `Eq`; these tests do not load the ambient prelude.
const _eq = '''
data Eq[A: Type] : A -> A -> Prop {
  refl : (x: A) -> Eq A x x;
}
''';

void main() {
  group('parser: `data ... and data ...` produces SDataBlockKind', () {
    test('single data (no and) still parses as SDataKind', () {
      final p = _parseProg('data Nat : Type { zero : Nat; }');
      expect(p.decls, hasLength(1));
      expect(p.decls.single.kind, isA<SDataKind>());
    });

    test('two data decls chained with `and data` parse as SDataBlockKind', () {
      final p = _parseProg('''
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
''');
      expect(p.decls, hasLength(1));
      expect(p.decls.single.kind, isA<SDataBlockKind>());
      final block = p.decls.single.kind as SDataBlockKind;
      expect(block.members.map((m) => m.data.name), ['Even', 'Odd']);
    });

    test('three data decls chain correctly', () {
      final p = _parseProg('''
data A : Type { ca : A; }
and data B : Type { cb : B; }
and data C : Type { cc : C; }
''');
      final block = p.decls.single.kind as SDataBlockKind;
      expect(block.members.map((m) => m.data.name), ['A', 'B', 'C']);
    });
  });

  group('elaboration: mutual data registers all + emits recursors', () {
    test('Even/Odd: both DataDecls registered with cross-references', () {
      final env = _elab('''
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
''');
      expect(env.dataDecls.map((d) => d.name), ['Even', 'Odd']);
      // esucc's arg type mentions Odd: elaboration must resolve the
      // sibling name, since both are in scope across the block.
      final even = env.lookupData('Even')!;
      final esucc = even.ctors.firstWhere((c) => c.name == 'esucc');
      expect(esucc.args.single.type, const TData('Odd', <Term>[]));
      final odd = env.lookupData('Odd')!;
      final osucc = odd.ctors.firstWhere((c) => c.name == 'osucc');
      expect(osucc.args.single.type, const TData('Even', <Term>[]));
    });

    test('both recursors auto-emitted before the combined block heads', () {
      final env = _elab('''
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
''');
      // Type-sorted data auto-emits `.ind` (a Prop-motive eliminator)
      // alongside `.rec` (the data's own sort motive). The combined
      // block heads follow the per-member bindings.
      expect(env.bindings.map((b) => b.name), [
        'Even.rec',
        'Even.ind',
        'Odd.rec',
        'Odd.ind',
        'Even.Odd.rec',
        'Even.Odd.ind',
        'Odd.Even.rec',
        'Odd.Even.ind',
      ]);
    });

    test(
      'both recursors and block heads type-check through the CLI pipeline',
      () {
        final env = _elabAndCheck('''
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
''');
        expect(env.bindings, hasLength(8));
      },
    );
  });

  group('positivity: mutual block enforces block-wide discipline', () {
    test('Even.esucc : Odd -> Even (positive) accepted', () {
      _elabAndCheck('''
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
''');
    });

    test('Even.bad : (Odd -> Even) -> Even rejected (Odd in negative pos)', () {
      expect(
        () => _elab('''
data Even : Type {
  ezero : Even;
  bad : (Odd -> Even) -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
'''),
        throwsA(
          isA<PositivityViolation>()
              .having((e) => e.dataName, 'dataName', 'Even')
              .having((e) => e.ctorName, 'ctorName', 'bad'),
        ),
      );
    });

    test('Odd.bad : (Even -> Odd) -> Odd rejected too', () {
      expect(
        () => _elab('''
data Even : Type {
  ezero : Even;
}
and data Odd : Type {
  bad : (Even -> Odd) -> Odd;
}
'''),
        throwsA(
          isA<PositivityViolation>()
              .having((e) => e.dataName, 'dataName', 'Odd')
              .having((e) => e.ctorName, 'ctorName', 'bad'),
        ),
      );
    });

    test('Self-negative-reference in a block member is still rejected', () {
      expect(
        () => _elab('''
data Even : Type {
  bad : (Even -> Even) -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
'''),
        throwsA(
          isA<PositivityViolation>()
              .having((e) => e.dataName, 'dataName', 'Even')
              .having((e) => e.ctorName, 'ctorName', 'bad'),
        ),
      );
    });
  });

  group('uniqueness discipline in mutual blocks', () {
    test('duplicate data name within a block rejected', () {
      expect(
        () => _elab('''
data A : Type { ca : A; }
and data A : Type { ca2 : A; }
'''),
        throwsA(isA<DuplicateDeclaration>()),
      );
    });

    test('duplicate ctor name across block members rejected', () {
      expect(
        () => _elab('''
data A : Type { shared : A; }
and data B : Type { shared : B; }
'''),
        throwsA(isA<DuplicateDeclaration>()),
      );
    });

    test('block member name colliding with outer val rejected', () {
      expect(
        () => _elab('''
val A : Type 1 := Type

data A : Type { x : A; }
and data B : Type { y : B; }
'''),
        throwsA(isA<DuplicateDeclaration>()),
      );
    });

    test('block ctor name colliding with outer val rejected', () {
      expect(
        () => _elab('''
val shared : Type 1 := Type

data A : Type { shared : A; }
and data B : Type { y : B; }
'''),
        throwsA(isA<DuplicateDeclaration>()),
      );
    });
  });

  group('construction: mutual values can be built and evaluated', () {
    test('esucc (osucc ezero) : Even evaluates to canonical form', () {
      final env = _elabAndCheck('''
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}

val two : Even := esucc (osucc ezero)
''');
      // Find `two` and evaluate it in a prior-only ctx.
      final twoIdx = env.bindings.indexWhere((b) => b.name == 'two');
      final priorEnv = TopEnv(env.bindings.sublist(0, twoIdx), env.dataDecls);
      final ctx = priorEnv.toCtx();
      final v = eval(env.bindings[twoIdx].term, ctx.env);
      expect(v, isA<VConstr>());
      final outer = v as VConstr;
      expect(outer.dataName, 'Even');
      expect(outer.ctorName, 'esucc');
      expect(outer.args, hasLength(1));
      final mid = outer.args.single as VConstr;
      expect(mid.dataName, 'Odd');
      expect(mid.ctorName, 'osucc');
      expect(mid.args, hasLength(1));
      final inner = mid.args.single as VConstr;
      expect(inner.dataName, 'Even');
      expect(inner.ctorName, 'ezero');
    });
  });

  group('positivity: deeper block-wide cases', () {
    test('(B -> B) -> A rejected: B in negative pos in A', () {
      expect(
        () => _elab('''
data A : Type {
  bad : (B -> B) -> A;
}
and data B : Type {
  cb : B;
}
'''),
        throwsA(
          isA<PositivityViolation>()
              .having((e) => e.dataName, 'dataName', 'A')
              .having((e) => e.ctorName, 'ctorName', 'bad'),
        ),
      );
    });

    test(
      'List[A] -> B accepted via nested positivity (List covariant in X)',
      () {
        // List is covariant in its param, so A inside `List[A]` sits in
        // a strictly-positive slot even though it appears in the outer
        // Pi's domain: checked by nested positivity, not by the plain
        // occurs-in-domain rule.
        final env = _elab('''
data List[X: Type] : Type {
  nil  : List[X];
  cons : X -> List[X] -> List[X];
}

data A : Type {
  ca : A;
}
and data B : Type {
  cb : List[A] -> B;
}
''');
        expect(env.dataDecls.map((d) => d.name), ['List', 'A', 'B']);
      },
    );
  });

  group('header dependencies: topological elaboration order', () {
    test('A header referencing sibling B elaborates', () {
      // In `data A : B -> Type and data B : Type { ... }`, A's header
      // refers to B. Header elaboration sorts members by their
      // header dependencies and elaborates in that order, so B (no
      // deps) goes first and A's header then resolves B cleanly.
      // A naive source-order pass would hit an unresolved-name error.
      final env = _elab('''
data A : B -> Type {
  ca : (b: B) -> A b;
}
and data B : Type {
  cb : B;
}
''');
      expect(env.dataDecls.map((d) => d.name), containsAll(['A', 'B']));
    });

    test('true cycle is rejected with MutualHeaderCycle', () {
      // `data A : B -> Type and data B : A z -> Type` forms a cycle in
      // the header dependency graph; no topological order exists, so it
      // is rejected with a dedicated error.
      expect(
        () => _elab('''
data A : B -> Type {
  ca : (b: B) -> A b;
}
and data B : A z -> Type {
  cb : (a: A z) -> B a;
}
'''),
        throwsA(
          isA<MutualHeaderCycle>().having(
            (e) => e.cycle,
            'cycle',
            containsAll(['A', 'B']),
          ),
        ),
      );
    });

    test('block referencing an outer (non-block) data works', () {
      final env = _elabAndCheck('''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Even : Nat -> Type {
  ezero : Even zero;
}
and data Odd : Nat -> Type {
  oone : Odd (succ zero);
}
''');
      expect(env.dataDecls.map((d) => d.name), ['Nat', 'Even', 'Odd']);
    });
  });

  group('span precision: per-member spans in mutual blocks', () {
    test('each block member carries its own span distinct from block span', () {
      const src = '''
data A : Type {
  ca : A;
}
and data B : Type {
  cb : B;
}
''';
      final p = _parseProg(src);
      final block = p.decls.single.kind as SDataBlockKind;
      expect(block.members, hasLength(2));
      final blockSpan = p.decls.single.span;
      for (final m in block.members) {
        expect(m.span.start, greaterThanOrEqualTo(blockSpan.start));
        expect(m.span.end, lessThanOrEqualTo(blockSpan.end));
      }
      // Regression: members once all shared a single block-wide span.
      expect(block.members[0].span, isNot(equals(block.members[1].span)));
      expect(
        block.members[0].span.start,
        lessThan(block.members[1].span.start),
      );
    });

    test('DataDecl from a block member carries per-member span', () {
      final env = _elab('''
data A : Type { ca : A; }
and data B : Type { cb : B; }
''');
      final a = env.lookupData('A')!;
      final b = env.lookupData('B')!;
      // Regression: A and B must have distinct per-member spans, not a
      // shared block-wide span.
      expect(a.span, isNot(equals(b.span)));
    });

    test(
      'positivity error in second block member cites the second member span',
      () {
        const src = '''
data A : Type {
  ca : A;
}
and data B : Type {
  bad : (B -> B) -> B;
}
''';
        try {
          _elab(src);
          fail('expected PositivityViolation');
        } on PositivityViolation catch (e) {
          expect(e.dataName, 'B');
          expect(e.ctorName, 'bad');
          // The span points into the ctor's type expression, so at
          // minimum it must not start before `and data B`.
          final andDataBStart = src.indexOf('and data B');
          expect(e.span.start, greaterThanOrEqualTo(andDataBStart));
        }
      },
    );

    test('duplicate ctor across block cites second occurrence span', () {
      const src = '''
data A : Type {
  shared : A;
}
and data B : Type {
  shared : B;
}
''';
      try {
        _elab(src);
        fail('expected DuplicateDeclaration');
      } on DuplicateDeclaration catch (e) {
        expect(e.name, 'shared');
        final bSharedStart = src.indexOf('shared : B');
        expect(e.span.start, greaterThanOrEqualTo(bSharedStart));
      }
    });
  });

  group('end-to-end: mutual Tree example', () {
    test('Forest/Tree mutual recursion structure accepted', () {
      // Parametric mutual blocks work when each member's parameters are
      // independent of the sibling's (here both take just `A : Type`).
      final env = _elabAndCheck('''
data Tree[A: Type] : Type {
  node : A -> Forest[A] -> Tree[A];
}
and data Forest[A: Type] : Type {
  fnil  : Forest[A];
  fcons : Tree[A] -> Forest[A] -> Forest[A];
}
''');
      expect(env.dataDecls.map((d) => d.name), ['Tree', 'Forest']);
      expect(env.bindings.map((b) => b.name), [
        'Tree.rec',
        'Tree.ind',
        'Forest.rec',
        'Forest.ind',
        'Tree.Forest.rec',
        'Tree.Forest.ind',
        'Forest.Tree.rec',
        'Forest.Tree.ind',
      ]);
    });
  });

  group('combined block heads: first-slice emission', () {
    const evenOdd = '''
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
''';

    test('Even/Odd emits four heads with the member span and block term', () {
      final env = _elab(evenOdd);
      final even = env.lookupData('Even')!;
      final odd = env.lookupData('Odd')!;
      expect(env.bindings.map((b) => b.name), [
        'Even.rec',
        'Even.ind',
        'Odd.rec',
        'Odd.ind',
        'Even.Odd.rec',
        'Even.Odd.ind',
        'Odd.Even.rec',
        'Odd.Even.ind',
      ]);
      expect(
        env.bindings.firstWhere((b) => b.name == 'Even.Odd.rec').term,
        const TMutualRec(['Even', 'Odd'], 'Even', [null, null], [
          'ezero',
          'esucc',
          'osucc',
        ]),
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'Odd.Even.rec').term,
        const TMutualRec(['Even', 'Odd'], 'Odd', [null, null], [
          'ezero',
          'esucc',
          'osucc',
        ]),
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'Even.Odd.rec').span,
        even.span,
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'Odd.Even.rec').span,
        odd.span,
      );
    });

    test('the block head types are the design types', () {
      final env = _elab(evenOdd);
      final even = env.lookupData('Even')!;
      final odd = env.lookupData('Odd')!;
      expect(
        prettyTerm(
          env.bindings.firstWhere((b) => b.name == 'Even.Odd.rec').type,
        ),
        '(P: Even -> Type) -> (Q: Odd -> Type) -> P ezero -> '
        '((_a: Odd) -> Q _a -> P (esucc _a)) -> '
        '((_b: Even) -> P _b -> Q (osucc _b)) -> '
        '(_c: Even) -> P _c',
      );
      expect(
        prettyTerm(
          env.bindings.firstWhere((b) => b.name == 'Odd.Even.rec').type,
        ),
        '(P: Even -> Type) -> (Q: Odd -> Type) -> P ezero -> '
        '((_a: Odd) -> Q _a -> P (esucc _a)) -> '
        '((_b: Even) -> P _b -> Q (osucc _b)) -> '
        '(_c: Odd) -> Q _c',
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'Even.Odd.ind').type,
        synthMutualRecursorType([even, odd], 'Even', const [TProp(), TProp()]),
      );
      expect(
        prettyTerm(
          env.bindings.firstWhere((b) => b.name == 'Even.Odd.ind').type,
        ),
        '(P: Even -> Prop) -> (Q: Odd -> Prop) -> P ezero -> '
        '((_a: Odd) -> Q _a -> P (esucc _a)) -> '
        '((_b: Even) -> P _b -> Q (osucc _b)) -> '
        '(_c: Even) -> P _c',
      );
    });

    test('Tree/Forest and D/E heads are emitted with the block order', () {
      final treeEnv = _elab('''
data Tree : Type {
  leaf : Tree;
  node : Forest -> Forest -> Tree;
}
and data Forest : Type {
  fnil : Forest;
  fcons : Tree -> Forest -> Forest;
}
''');
      expect(treeEnv.bindings.map((b) => b.name), [
        'Tree.rec',
        'Tree.ind',
        'Forest.rec',
        'Forest.ind',
        'Tree.Forest.rec',
        'Tree.Forest.ind',
        'Forest.Tree.rec',
        'Forest.Tree.ind',
      ]);
      expect(
        prettyTerm(
          treeEnv.bindings.firstWhere((b) => b.name == 'Tree.Forest.rec').type,
        ),
        '(P: Tree -> Type) -> (Q: Forest -> Type) -> P leaf -> '
        '((_a: Forest) -> (_b: Forest) -> Q _a -> Q _b -> '
        'P (node _a _b)) -> Q fnil -> '
        '((_c: Tree) -> (_d: Forest) -> P _c -> Q _d -> '
        'Q (fcons _c _d)) -> (_e: Tree) -> P _e',
      );

      final deEnv = _elab('''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data D : Type {
  dmk : ((y: Nat) -> E) -> D;
}
and data E : Type {
  emk : Nat -> E;
}
''');
      expect(deEnv.bindings.map((b) => b.name), [
        'Nat.rec',
        'Nat.ind',
        'D.rec',
        'D.ind',
        'E.rec',
        'E.ind',
        'D.E.rec',
        'D.E.ind',
        'E.D.rec',
        'E.D.ind',
      ]);
      expect(
        prettyTerm(deEnv.bindings.firstWhere((b) => b.name == 'D.E.rec').type),
        '(P: D -> Type) -> (Q: E -> Type) -> '
        '((_a: (y: Nat) -> E) -> ((y: Nat) -> Q (_a y)) -> '
        'P (dmk _a)) -> ((_b: Nat) -> Q (emk _b)) -> '
        '(_c: D) -> P _c',
      );
    });

    test('a mixed Type/Prop block emits only .rec', () {
      final env = _elab('''
data A : Type { ca : A; }
and data B : Prop { cb : B; }
''');
      expect(env.bindings.map((b) => b.name), [
        'A.rec',
        'A.ind',
        'B.rec',
        'B.rect',
        'A.B.rec',
        'B.A.rec',
      ]);
    });

    test('a Prop/Prop singleton block emits .rec and .rect', () {
      final env = _elab('''
data P : Prop { cp : P; }
and data Q : Prop { cq : Q; }
''');
      expect(env.bindings.map((b) => b.name), [
        'P.rec',
        'P.rect',
        'Q.rec',
        'Q.rect',
        'P.Q.rec',
        'P.Q.rect',
        'Q.P.rec',
        'Q.P.rect',
      ]);
    });

    test('a two-member SProp block emits only .rec', () {
      final env = _elab('''
data P : SProp { cp : P; }
and data Q : SProp { cq : Q; }
''');
      expect(env.bindings.map((b) => b.name), [
        'P.rec',
        'Q.rec',
        'P.Q.rec',
        'Q.P.rec',
      ]);
    });
  });

  group('combined block heads: definitions check', () {
    test('Even/Odd rec and ind heads define and reduce', () {
      final env = _checkProgram('''
$_eq
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
val evenToNat : (e: Even) -> Nat :=
  Even.Odd.rec ((e: Even) => Nat) ((o: Odd) => Nat)
    zero
    ((o: Odd) => (ih: Nat) => succ ih)
    ((e: Even) => (ih: Nat) => succ ih)
val oddToNat : (o: Odd) -> Nat :=
  Odd.Even.rec ((e: Even) => Nat) ((o: Odd) => Nat)
    zero
    ((o: Odd) => (ih: Nat) => succ ih)
    ((e: Even) => (ih: Nat) => succ ih)
val evenCount : Eq Nat (evenToNat (esucc (osucc ezero))) (succ (succ zero)) :=
  refl (succ (succ zero))
val oddCount :
  Eq Nat (oddToNat (osucc (esucc (osucc ezero)))) (succ (succ (succ zero))) :=
  refl (succ (succ (succ zero)))
val evenSelf : (e: Even) -> Eq Even e e :=
  Even.Odd.ind ((e: Even) => Eq Even e e) ((o: Odd) => Eq Odd o o)
    (refl ezero)
    ((o: Odd) => (ih: Eq Odd o o) => refl (esucc o))
    ((e: Even) => (ih: Eq Even e e) => refl (osucc e))
val evenSelfAt : Eq Even (esucc (osucc ezero)) (esucc (osucc ezero)) :=
  evenSelf (esucc (osucc ezero))
''');
      expect(env.bindings.map((b) => b.name), contains('Even.Odd.rec'));
      expect(env.bindings.map((b) => b.name), contains('Even.Odd.ind'));
    });

    test('Tree/Forest heads define and consume both cross hypotheses', () {
      _checkProgram('''
$_eq
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data Tree : Type {
  leaf : Tree;
  node : Forest -> Forest -> Tree;
}
and data Forest : Type {
  fnil : Forest;
  fcons : Tree -> Forest -> Forest;
}
val treeSize : (t: Tree) -> Nat :=
  Tree.Forest.rec ((t: Tree) => Nat) ((f: Forest) => Nat)
    zero
    ((f1: Forest) => (f2: Forest) =>
      (ih1: Nat) => (ih2: Nat) => succ ih1)
    zero
    ((t: Tree) => (f: Forest) =>
      (iht: Nat) => (ihf: Nat) => succ iht)
val forestSize : (f: Forest) -> Nat :=
  Forest.Tree.rec ((t: Tree) => Nat) ((f: Forest) => Nat)
    zero
    ((f1: Forest) => (f2: Forest) =>
      (ih1: Nat) => (ih2: Nat) => succ ih1)
    zero
    ((t: Tree) => (f: Forest) =>
      (iht: Nat) => (ihf: Nat) => succ iht)
val treeIota :
  Eq Nat (treeSize (node (fcons leaf fnil) fnil)) (succ (succ zero)) :=
  refl (succ (succ zero))
val forestIota : Eq Nat (forestSize (fcons leaf fnil)) (succ zero) :=
  refl (succ zero)
''');
    });

    test('the D/E block head uses the Pi-chain hypothesis', () {
      _checkProgram('''
$_eq
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data D : Type {
  dmk : ((y: Nat) -> E) -> D;
}
and data E : Type {
  emk : Nat -> E;
}
val dCount : (d: D) -> Nat :=
  D.E.rec ((d: D) => Nat) ((e: E) => Nat)
    ((f: (y: Nat) -> E) => (ih: (y: Nat) -> Nat) => succ (ih zero))
    ((n: Nat) => n)
val dIota :
  Eq Nat (dCount (dmk ((y: Nat) => emk (succ y)))) (succ (succ zero)) :=
  refl (succ (succ zero))
''');
    });

    test('the mixed and Prop/Prop variants define and reduce', () {
      _checkProgram('''
$_eq
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data A : Type { ca : A; }
and data B : Prop { cb : B; }
val aElim : (a: A) -> Nat :=
  A.B.rec ((a: A) => Nat) ((b: B) => B) zero cb
val aIota : Eq Nat (aElim ca) zero := refl zero

data P : Prop { cp : P; }
and data Q : Prop { cq : Q; }
val pElim : (p: P) -> Nat :=
  P.Q.rect ((p: P) => Nat) ((q: Q) => Nat) zero zero
val pIota : Eq Nat (pElim cp) zero := refl zero
''');
    });

    test('an SProp block head checks through its .rec variant', () {
      _checkProgram('''
data P : SProp { cp : P; }
and data Q : SProp { cq : Q; }
val pId : (p: P) -> P :=
  P.Q.rec ((p: P) => P) ((q: Q) => Q) cp cq
val pUse : P := pId cp
''');
    });
  });

  group('combined block heads: extended shapes', () {
    test('a three-member block emits one head per member', () {
      const program = '''
$_eq
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data A : Type { a0 : A; ca : B -> A; }
and data B : Type { b0 : B; cb : C -> B; }
and data C : Type { c0 : C; cc : A -> C; }
val aSize : (a: A) -> Nat :=
  A.B.C.rec ((a: A) => Nat) ((b: B) => Nat) ((c: C) => Nat)
    zero
    ((b: B) => (ih: Nat) => succ ih)
    zero
    ((c: C) => (ih: Nat) => succ ih)
    zero
    ((a: A) => (ih: Nat) => succ ih)
val bSize : (b: B) -> Nat :=
  B.A.C.rec ((a: A) => Nat) ((b: B) => Nat) ((c: C) => Nat)
    zero
    ((b: B) => (ih: Nat) => succ ih)
    zero
    ((c: C) => (ih: Nat) => succ ih)
    zero
    ((a: A) => (ih: Nat) => succ ih)
val cSize : (c: C) -> Nat :=
  C.A.B.rec ((a: A) => Nat) ((b: B) => Nat) ((c: C) => Nat)
    zero
    ((b: B) => (ih: Nat) => succ ih)
    zero
    ((c: C) => (ih: Nat) => succ ih)
    zero
    ((a: A) => (ih: Nat) => succ ih)
val aIota : Eq Nat (aSize (ca (cb (cc a0)))) (succ (succ (succ zero))) :=
  refl (succ (succ (succ zero)))
val bIota : Eq Nat (bSize (cb (cc (ca b0)))) (succ (succ (succ zero))) :=
  refl (succ (succ (succ zero)))
val cIota : Eq Nat (cSize (cc (ca (cb c0)))) (succ (succ (succ zero))) :=
  refl (succ (succ (succ zero)))
''';
      final env = _elab(program);
      expect(env.bindings.map((b) => b.name), [
        'Eq.rec',
        'Eq.rect',
        'Nat.rec',
        'Nat.ind',
        'A.rec',
        'A.ind',
        'B.rec',
        'B.ind',
        'C.rec',
        'C.ind',
        'A.B.C.rec',
        'A.B.C.ind',
        'B.A.C.rec',
        'B.A.C.ind',
        'C.A.B.rec',
        'C.A.B.ind',
        'aSize',
        'bSize',
        'cSize',
        'aIota',
        'bIota',
        'cIota',
      ]);
      _checkProgram(program);
    });

    test('a shared-parameter block emits and checks', () {
      const program = '''
$_eq
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Tree[A: Type] : Type {
  leaf : Tree A;
  node : Forest A -> Forest A -> Tree A;
}
and data Forest[A: Type] : Type {
  fnil : Forest A;
  fcons : Tree A -> Forest A -> Forest A;
}
val treeSize : (t: Tree Nat) -> Nat :=
  Tree.Forest.rec Nat
    ((t: Tree Nat) => Nat)
    ((f: Forest Nat) => Nat)
    zero
    ((f1: Forest Nat) => (f2: Forest Nat) =>
      (ih1: Nat) => (ih2: Nat) => succ ih1)
    zero
    ((t: Tree Nat) => (f: Forest Nat) =>
      (iht: Nat) => (ihf: Nat) => succ iht)
val t1 : Tree Nat := node (fcons leaf fnil) fnil
val treeIota : Eq Nat (treeSize t1) (succ (succ zero)) :=
  refl (succ (succ zero))
''';
      final env = _elab(program);
      expect(env.bindings.map((b) => b.name), contains('Tree.Forest.rec'));
      expect(env.bindings.map((b) => b.name), contains('Forest.Tree.rec'));
      _checkProgram(program);
    });

    test('a shared-parameter block solves nested constructor arguments', () {
      const program = '''
$_eq
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data TreeP[A: Type] : Type {
  pleaf : TreeP A;
  pnode : ForestP A -> ForestP A -> TreeP A;
}
and data ForestP[A: Type] : Type {
  pfnil : ForestP A;
  pfcons : TreeP A -> ForestP A -> ForestP A;
}
val treePSize : (t: TreeP Nat) -> Nat :=
  TreeP.ForestP.rec Nat
    ((t: TreeP Nat) => Nat)
    ((f: ForestP Nat) => Nat)
    zero
    ((f1: ForestP Nat) => (f2: ForestP Nat) =>
      (ih1: Nat) => (ih2: Nat) => succ ih1)
    zero
    ((t: TreeP Nat) => (f: ForestP Nat) =>
      (iht: Nat) => (ihf: Nat) => succ iht)
val direct : Nat := treePSize (pnode (pfcons pleaf pfnil) pfnil)
val directNil : Nat := treePSize (pnode pfnil pfnil)
val directIota : Eq Nat direct (succ (succ zero)) :=
  refl (succ (succ zero))
val directNilIota : Eq Nat directNil (succ zero) := refl (succ zero)
''';
      final env = _elab(program);
      expect(env.bindings.map((b) => b.name), contains('TreeP.ForestP.rec'));
      expect(env.bindings.map((b) => b.name), contains('ForestP.TreeP.rec'));
      _checkProgram(program);
    });

    test('an indexed two-member block emits and checks', () {
      const program = '''
$_eq
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data EvenI : Nat -> Type {
  ezeroI : EvenI zero;
  esuccI : (n: Nat) -> OddI n -> EvenI (succ n);
}
and data OddI : Nat -> Type {
  osuccI : (n: Nat) -> EvenI n -> OddI (succ n);
}
val evenICount : (n: Nat) -> EvenI n -> Nat :=
  (n: Nat) => (e: EvenI n) =>
    EvenI.OddI.rec
      ((n: Nat) => (e: EvenI n) => Nat)
      ((n: Nat) => (o: OddI n) => Nat)
      n
      zero
      ((n: Nat) => (o: OddI n) => (ih: Nat) => succ ih)
      ((n: Nat) => (e: EvenI n) => (ih: Nat) => succ ih)
      e
val evenI2 : EvenI (succ (succ zero)) :=
  esuccI (succ zero) (osuccI zero ezeroI)
val evenICountIota :
  Eq Nat (evenICount (succ (succ zero)) evenI2) (succ (succ zero)) :=
  refl (succ (succ zero))
''';
      final env = _elab(program);
      expect(env.bindings.map((b) => b.name), contains('EvenI.OddI.rec'));
      expect(env.bindings.map((b) => b.name), contains('OddI.EvenI.rec'));
      _checkProgram(program);
    });

    test('a block with different parameter telescopes emits no heads', () {
      final env = _elab('''
data Nat : Type { zero : Nat; }
data T[A: Type] : Type { t : T A; }
and data F[B: Nat] : Type { f : F B; }
''');
      expect(env.bindings.map((b) => b.name), [
        'Nat.rec',
        'Nat.ind',
        'T.rec',
        'T.ind',
        'F.rec',
        'F.ind',
      ]);
      expect(
        () => _elab('''
data Nat : Type { zero : Nat; }
data T[A: Type] : Type { t : T A; }
and data F[B: Nat] : Type { f : F B; }
val probe : T Nat := T.F.rec
'''),
        throwsA(isA<UnresolvedName>().having((e) => e.name, 'name', 'T.F.rec')),
      );
    });
  });

  group('sibling-typed Prop blocks', () {
    const siblingProp = '''
data P : Prop {
  cp : Q -> P;
}
and data Q : Prop {
  cq : P -> Q;
}
''';

    test('emits per-member and combined .rec/.rect heads', () {
      final env = _elab(siblingProp);
      expect(env.bindings.map((b) => b.name), [
        'P.rec',
        'P.rect',
        'Q.rec',
        'Q.rect',
        'P.Q.rec',
        'P.Q.rect',
        'Q.P.rec',
        'Q.P.rect',
      ]);
      final p = env.lookupData('P')!;
      final q = env.lookupData('Q')!;
      final ctx = env.toCtx();
      expect(admitsSingletonElim(p, ctx), isTrue);
      expect(admitsSingletonElim(q, ctx), isTrue);
      const type0 = TType(LLevel(0));
      expect(
        env.bindings.firstWhere((b) => b.name == 'P.rect').type,
        synthRecursorType(p, motiveSort: type0),
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'Q.rect').type,
        synthRecursorType(q, motiveSort: type0),
      );
      const sorts = <Term?>[type0, type0];
      expect(
        env.bindings.firstWhere((b) => b.name == 'P.Q.rect').type,
        synthMutualRecursorType([p, q], 'P', sorts),
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'Q.P.rect').type,
        synthMutualRecursorType([p, q], 'Q', sorts),
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'P.Q.rect').term,
        const TMutualRec(
          <String>['P', 'Q'],
          'P',
          <Term?>[type0, type0],
          <String>['cp', 'cq'],
        ),
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'Q.P.rect').term,
        const TMutualRec(
          <String>['P', 'Q'],
          'Q',
          <Term?>[type0, type0],
          <String>['cp', 'cq'],
        ),
      );
    });

    test('the combined .rect heads check with Type 0 motives', () {
      final env = _checkProgram('''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data P : Prop {
  cp : Q -> P;
}
and data Q : Prop {
  cq : P -> Q;
}
val pRect : (p: P) -> Nat :=
  P.rect ((p: P) => Nat) ((q: Q) => zero)
val qRect : (q: Q) -> Nat :=
  Q.rect ((q: Q) => Nat) ((p: P) => zero)
val pElim : (p: P) -> Nat :=
  P.Q.rect ((p: P) => Nat) ((q: Q) => Nat)
    ((q: Q) => (ih: Nat) => zero)
    ((p: P) => (ih: Nat) => zero)
val qElim : (q: Q) -> Nat :=
  Q.P.rect ((p: P) => Nat) ((q: Q) => Nat)
    ((q: Q) => (ih: Nat) => zero)
    ((p: P) => (ih: Nat) => zero)
''');
      expect(env.bindings.map((b) => b.name), contains('P.Q.rect'));
      expect(env.bindings.map((b) => b.name), contains('Q.P.rect'));
      _elabAndCheck(siblingProp);
    });

    test('doxa check accepts the sibling-typed Prop block', () async {
      final dir = Directory.systemTemp.createTempSync('doxa-mutual-prop-');
      addTearDown(() => dir.deleteSync(recursive: true));
      final file = File('${dir.path}/mutual_prop.doxa')
        ..writeAsStringSync(siblingProp);
      final result = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa.dart',
        'check',
        file.path,
      ]);
      expect(result.exitCode, 0, reason: '${result.stdout}\n${result.stderr}');
      expect(result.stdout, contains('OK:'));
    });

    test('a two-constructor member still rejects .rect', () {
      final env = _elab('''
data P : Prop {
  p1 : P;
  p2 : P;
}
and data Q : Prop {
  cq : P -> Q;
}
''');
      expect(env.bindings.map((b) => b.name), [
        'P.rec',
        'Q.rec',
        'Q.rect',
        'P.Q.rec',
        'Q.P.rec',
      ]);
      final p = env.lookupData('P')!;
      final q = env.lookupData('Q')!;
      final ctx = env.toCtx();
      expect(admitsSingletonElim(p, ctx), isFalse);
      expect(admitsSingletonElim(q, ctx), isTrue);
    });

    test('an informative constructor argument still rejects .rect', () {
      final env = _elab('''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data P : Prop {
  cp : Nat -> P;
}
and data Q : Prop {
  cq : P -> Q;
}
''');
      expect(env.bindings.map((b) => b.name), [
        'Nat.rec',
        'Nat.ind',
        'P.rec',
        'Q.rec',
        'Q.rect',
        'P.Q.rec',
        'Q.P.rec',
      ]);
      final p = env.lookupData('P')!;
      final q = env.lookupData('Q')!;
      final ctx = env.toCtx();
      expect(admitsSingletonElim(p, ctx), isFalse);
      expect(admitsSingletonElim(q, ctx), isTrue);
    });

    test('the single-data path still rejects .rect for both shapes', () {
      final multi = _elab('data P : Prop { p1 : P; p2 : P; }');
      expect(multi.bindings.map((b) => b.name), ['P.rec']);
      final informative = _elab('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Box : Prop { box : Nat -> Box; }
''');
      expect(informative.bindings.map((b) => b.name), [
        'Nat.rec',
        'Nat.ind',
        'Box.rec',
      ]);
      final singleton = _elab('data Unit : Prop { unit : Unit; }');
      expect(singleton.bindings.map((b) => b.name), ['Unit.rec', 'Unit.rect']);
    });
  });

  group('combined block heads: per-member path unchanged', () {
    test('per-member types, terms, and iota are the pre-change outputs', () {
      final env = _checkProgram('''
$_eq
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
val family : (e: Even) -> Nat :=
  (e: Even) => match e returning (x: Even) => Nat {
    case ezero => zero
    case esucc o => zero
  }
val perMemberEven :
  Eq Nat
    (Even.rec ((x: Even) => Nat) zero ((o: Odd) => zero)
      (esucc (osucc ezero)))
    zero :=
  refl zero
val perMemberOdd :
  Eq Nat
    (Odd.rec ((x: Odd) => Nat) ((e: Even) => succ zero)
      (osucc (esucc (osucc ezero))))
    (succ zero) :=
  refl (succ zero)
''');
      final even = env.lookupData('Even')!;
      final odd = env.lookupData('Odd')!;
      expect(
        env.bindings.firstWhere((b) => b.name == 'Even.rec').type,
        synthRecursorType(even),
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'Even.rec').term,
        const TRec('Even'),
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'Even.ind').type,
        synthRecursorType(even, motiveSort: const TProp()),
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'Even.ind').term,
        const TRec('Even', motiveSort: TProp()),
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'Odd.rec').type,
        synthRecursorType(odd),
      );
      expect(
        env.bindings.firstWhere((b) => b.name == 'Odd.rec').term,
        const TRec('Odd'),
      );
      // The family match still lowers to the per-member recursor.
      expect(
        prettyTerm(env.bindings.firstWhere((b) => b.name == 'family').term),
        '(e: Even) => Even.rec ((x: Even) => Nat) zero '
        '((o: Odd) => zero) e',
      );
    });
  });
}
