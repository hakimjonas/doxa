/// Data-declaration soundness checks: constructor argument sorts and
/// verbatim result parameters.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/level.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/prelude.dart';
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

TopEnv _elab(String src) => elabProgram(_parse(src));

bool _dataDeclHasLevelMeta(DataDecl d) {
  bool has(Term t) => termContainsLevelMeta(t);
  return d.params.any((e) => has(e.type)) ||
      d.indices.any((e) => has(e.type)) ||
      has(d.sort) ||
      d.ctors.any(
        (c) =>
            c.args.any((e) => has(e.type)) ||
            c.resultIndices.any(has) ||
            c.resultParams.any(has) ||
            has(c.type),
      );
}

void main() {
  group('constructor argument sorts', () {
    test('a Type 1 field in a Type 0 inductive is rejected', () {
      expect(
        () => _elab('''
data D : Type {
  c : Type 1 -> D;
}
'''),
        throwsA(
          isA<DataCtorArgSortMismatch>()
              .having((e) => e.dataName, 'dataName', 'D')
              .having((e) => e.ctorName, 'ctorName', 'c')
              .having((e) => e.argIndex, 'argIndex', 0)
              .having((e) => e.dataSort, 'dataSort', const TType(LLevel(0)))
              .having(
                (e) => (e.argSort as VType).level,
                'argSort level',
                const LLevel(2),
              ),
        ),
      );
    });

    test('a Prop field in a Type 0 inductive is accepted', () {
      final env = _elab('''
data P : Prop {
  p : P;
}

data D : Type {
  c : P -> D;
}
''');
      expect(env.lookupData('D'), isNotNull);
    });

    test('a Type 0 field in a Type 1 inductive is accepted', () {
      final env = _elab('''
data E : Type 1 {
  e : Type 0 -> E;
}
''');
      expect(env.lookupData('E'), isNotNull);
    });
  });

  group('verbatim result parameters', () {
    test('a substituted result parameter is rejected', () {
      expect(
        () => _elab('''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data D[A: Type] : Type {
  c : D Nat;
}
'''),
        throwsA(
          isA<DataResultParamMismatch>()
              .having((e) => e.dataName, 'dataName', 'D')
              .having((e) => e.ctorName, 'ctorName', 'c')
              .having((e) => e.position, 'position', 0)
              .having((e) => e.expected, 'expected', const TBound(0))
              .having((e) => e.actual, 'actual', const TData('Nat', <Term>[])),
        ),
      );
    });

    test('List.cons records its A parameter', () {
      final env = _elab('''
data List[A: Type] : Type {
  nil  : List[A];
  cons : A -> List[A] -> List[A];
}
''');
      final cons = env.lookupCtor('List', 'cons')!;
      expect(cons.resultParams, const [TBound(2)]);
      expect(cons.resultIndices, isEmpty);
    });

    test('Vec.vcons records its A parameter and succ n index', () {
      final env = _elab('''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Vec[A: Type] : Nat -> Type {
  vnil  : Vec[A] zero;
  vcons : (n: Nat) -> A -> Vec[A] n -> Vec[A] (succ n);
}
''');
      final vcons = env.lookupCtor('Vec', 'vcons')!;
      expect(vcons.resultParams, const [TBound(3)]);
      expect(vcons.resultIndices, hasLength(1));
      expect(
        vcons.resultIndices.first,
        const TConstr('Nat', 'succ', [TBound(2)]),
      );
    });

    test('Acc.accIntro records both parameters', () {
      final env = _elab('''
data Acc[A: Type, R: A -> A -> Prop]: A -> Prop {
  accIntro: (x: A) -> ((y: A) -> R y x -> Acc A R y) -> Acc A R x;
}
''');
      final accIntro = env.lookupCtor('Acc', 'accIntro')!;
      expect(accIntro.resultParams, const [TBound(3), TBound(2)]);
    });
  });

  group('elaborated constructor type', () {
    late TopEnv env;

    setUpAll(() {
      env = _elab('''
data Bool : Type {
  true_ : Bool;
  false_ : Bool;
}

data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Lt : Nat -> Nat -> Prop {
  ltSucc : (n: Nat) -> Lt n (succ n);
}

data List[A: Type] : Type {
  nil  : List[A];
  cons : A -> List[A] -> List[A];
}

data Vec[A: Type] : Nat -> Type {
  vnil  : Vec[A] zero;
  vcons : (n: Nat) -> A -> Vec[A] n -> Vec[A] (succ n);
}

data Eq[A: Type] : A -> A -> Prop {
  refl : (x: A) -> Eq A x x;
}

data Acc[A: Type, R: A -> A -> Prop]: A -> Prop {
  accIntro: (x: A) -> ((y: A) -> R y x -> Acc A R y) -> Acc A R x;
}

data Int : Type {
  pos : Nat -> Int;
  neg : Nat -> Int;
}

typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
''');
    });

    List<TPi> pis(Term t) {
      final result = <TPi>[];
      while (t is TPi) {
        result.add(t);
        t = t.codomain;
      }
      return result;
    }

    TData finalData(Term t) {
      var cursor = t;
      while (cursor is TPi) {
        cursor = cursor.codomain;
      }
      expect(cursor, isA<TData>());
      return cursor as TData;
    }

    test('List.cons closes under A and ends in List A', () {
      final d = env.lookupData('List')!;
      final c = env.lookupCtor('List', 'cons')!;
      expect(c.type, ctorSignatureTerm(d, c));
      expect(c.resultParams, const [TBound(2)]);
      final result = finalData(c.type);
      expect(result.name, 'List');
      expect(result.args, const [TBound(2)]);
    });

    test('Vec.vcons closes under A and ends in Vec A (succ n)', () {
      final d = env.lookupData('Vec')!;
      final c = env.lookupCtor('Vec', 'vcons')!;
      expect(c.type, ctorSignatureTerm(d, c));
      expect(c.resultParams, const [TBound(3)]);
      expect(c.resultIndices, const [
        TConstr('Nat', 'succ', [TBound(2)]),
      ]);
      final result = finalData(c.type);
      expect(result.name, 'Vec');
      expect(result.args, const [
        TBound(3),
        TConstr('Nat', 'succ', [TBound(2)]),
      ]);
    });

    test('Acc.accIntro has implicit A and R and a function argument', () {
      final d = env.lookupData('Acc')!;
      final c = env.lookupCtor('Acc', 'accIntro')!;
      expect(c.type, ctorSignatureTerm(d, c));
      expect(c.resultParams, const [TBound(3), TBound(2)]);
      final binders = pis(c.type);
      expect(binders, hasLength(4));
      expect(binders[0].icit, Icit.implicit);
      expect(binders[1].icit, Icit.implicit);
      expect(binders[2].icit, Icit.explicit);
      expect(binders[3].icit, Icit.explicit);
      expect(binders[3].domain, isA<TPi>());
      final result = finalData(c.type);
      expect(result.name, 'Acc');
      expect(result.args, const [TBound(3), TBound(2), TBound(1)]);
    });

    test('Nat.succ has no parameter Pi and ends in Nat', () {
      final d = env.lookupData('Nat')!;
      final c = env.lookupCtor('Nat', 'succ')!;
      expect(c.type, ctorSignatureTerm(d, c));
      expect(c.resultParams, isEmpty);
      final binders = pis(c.type);
      expect(binders, hasLength(1));
      expect(binders.single.icit, Icit.explicit);
      expect(finalData(c.type).name, 'Nat');
    });

    test('every constructor equals ctorSignatureTerm in this module', () {
      for (final d in env.dataDecls) {
        for (final c in d.ctors) {
          expect(
            c.type,
            ctorSignatureTerm(d, c),
            reason: '${d.name}.${c.name} in the data_decl_checks test module',
          );
        }
      }
    });
  });

  group('SProp constructor fields', () {
    test('an SProp inductive accepts an SProp-sorted quotient field', () {
      final env = _elab('''
data P : Prop { p : P; }
data SP : SProp { sp : SP; }
fun relSP(x: SP, y: SP): Prop := P
data SBox : SProp {
  box : (q: Quot(SP, relSP)) -> SBox;
}
''');
      expect(env.lookupData('SBox'), isNotNull);
    });

    test('an SProp inductive rejects a non-SProp quotient field', () {
      expect(
        () => _elab('''
data Unit : Type { unit : Unit; }
data P : Prop { p : P; }
fun relU(x: Unit, y: Unit): Prop := P
data Bad : SProp {
  bad : (q: Quot(Unit, relU)) -> Bad;
}
'''),
        throwsA(
          isA<SPropFieldNotProofIrrelevant>().having(
            (e) => e.fieldName,
            'fieldName',
            'q',
          ),
        ),
      );
    });
  });

  group('polymorphic data declarations', () {
    const polyBox = '''
data Box.{u}[A: Type (u)] : Type (u) {
  box : (x: A) -> Eq A x x -> Box A;
}
''';

    test('checkProgram returns data declarations with no level metas', () {
      final env = checkProgram(_parse('$preludeSource\n$polyBox'));
      final box = env.lookupData('Box')!;
      expect(box.levelParams, ['u']);
      expect(env.dataDecls.where(_dataDeclHasLevelMeta), isEmpty);
    });

    test('elabDecl and checkDeclResult return data declarations with no level '
        'metas', () {
      final prelude = loadPrelude();
      final env = TopEnv(
        prelude.bindings,
        prelude.dataDecls,
        const {},
        prelude.namespaceBindings,
      );
      final produced = elabDecl(env, _parse(polyBox).decls.single);
      expect(produced.dataDecls, hasLength(1));
      expect(_dataDeclHasLevelMeta(produced.dataDecls.single), isFalse);
      final checked = checkDeclResult(
        TopEnv(
          env.bindings,
          [...env.dataDecls, ...produced.dataDecls],
          env.classRegistry,
          env.namespaceBindings,
        ),
        produced,
      );
      expect(checked, isNotEmpty);
      expect(_dataDeclHasLevelMeta(produced.dataDecls.single), isFalse);
    });
  });
}
