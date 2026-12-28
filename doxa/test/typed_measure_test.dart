/// Typed measure validation: the directly testable entry point, relation
/// and well-foundedness checks, closure, branch refinement, and safe
/// end-to-end routing for unsupported shapes.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/prelude.dart' show preludeSource;
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

bool _hasMeta(Term term) => switch (term) {
  TMeta() => true,
  TType() ||
  TProp() ||
  TSProp() ||
  TUnknown() ||
  TBound() ||
  TFree() ||
  TTop() ||
  TRec() ||
  TMutualRec() => false,
  TApp(:final fn, :final arg) => _hasMeta(fn) || _hasMeta(arg),
  TProj(:final expr) => _hasMeta(expr),
  TLam(:final domain, :final body) => _hasMeta(domain) || _hasMeta(body),
  TLet(:final domain, :final bound, :final body) =>
    _hasMeta(domain) || _hasMeta(bound) || _hasMeta(body),
  TPi(:final domain, :final codomain) => _hasMeta(domain) || _hasMeta(codomain),
  TData(:final args) || TConstr(:final args) => args.any(_hasMeta),
  TMatch(:final scrutinee, :final motive, :final cases) =>
    _hasMeta(scrutinee) ||
        (motive != null && _hasMeta(motive)) ||
        cases.any((c) => _hasMeta(c.body)),
  TQuot(:final carrier, :final relation, :final sort) =>
    _hasMeta(carrier) || _hasMeta(relation) || _hasMeta(sort),
  TQuotMk(:final arg, :final sort) => _hasMeta(arg) || _hasMeta(sort),
  TQuotLift(:final fn, :final proof) => _hasMeta(fn) || _hasMeta(proof),
  TQuotSound(:final lhs, :final rhs, :final proof) =>
    _hasMeta(lhs) || _hasMeta(rhs) || _hasMeta(proof),
  TQuotInd(:final motive, :final proof) => _hasMeta(motive) || _hasMeta(proof),
};

SProgram _pp(String input) {
  final r = parseProgram(input);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

const String _defs = '''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
data Bool: Type { true_: Bool; false_: Bool; }
data False: Prop {}
data Tree: Type { leaf: Tree; node: Tree -> Tree -> Tree; }

fun size(t: Tree): Nat := match t {
  case leaf => zero
  case node l r => succ (size l)
}

fun colorRel(a: Bool, b: Bool): Prop := False
fun colorWf(x: Bool): Acc Bool colorRel x :=
  accIntro x ((y: Bool) => (h: False) =>
    False.rec ((_: False) => Acc Bool colorRel y) h)

fun treeRel(a: Tree, b: Tree): Prop := False
fun treeWf(x: Tree): Acc Tree treeRel x :=
  accIntro x ((y: Tree) => (h: False) =>
    False.rec ((_: False) => Acc Tree treeRel y) h)

fun natFalse(a: Nat, b: Nat): Prop := False
fun natFalseWf(x: Nat): Acc Nat natFalse x :=
  accIntro x ((y: Nat) => (h: False) =>
    False.rec ((_: False) => Acc Nat natFalse y) h)

fun polyRel[A: Type](a: Bool, b: Bool): Prop := False
fun polyWf[A: Type](x: Bool): Acc Bool (polyRel[A]) x :=
  accIntro x ((y: Bool) => (h: False) =>
    False.rec ((_: False) => Acc Bool (polyRel[A]) y) h)

fun lvlRel.{u}(a: Bool, b: Bool): Prop := False
fun lvlWf.{u}(x: Bool): Acc Bool lvlRel.{u} x :=
  accIntro x ((y: Bool) => (h: False) =>
    False.rec ((_: False) => Acc Bool lvlRel.{u} y) h)
''';

TopEnv _env([String extra = '']) =>
    checkProgram(_pp('$preludeSource\n$_defs\n$extra'));

SFunKind _fun(String source, [String? expectedName]) {
  final program = _pp(source);
  for (final decl in program.decls) {
    final kind = decl.kind;
    if (kind is SFunKind &&
        (expectedName == null || kind.name == expectedName)) {
      return kind;
    }
  }
  fail('no fun declaration in: $source');
}

void main() {
  late TopEnv env;

  setUpAll(() {
    env = _env();
  });

  group('typed measure validation', () {
    test('accepts a general library measure expression with a Nat default', () {
      final kind = _fun('''
fun f(t: Tree): Nat
  decreases (size t) := match t {
  case leaf => zero
  case node l r => f l
}
''');
      final typed = checkTypedMeasure(env, kind);
      expect(typed.components, hasLength(1));
      final c = typed.components.single;
      expect(c.natDefault, isTrue);
      expect(c.relationName, 'ltRel');
      expect(c.proofName, 'natWf');
      expect(c.carrierType, isA<VData>());
      expect((c.carrierType as VData).name, 'Nat');
      expect(c.relationExpr, isNull);
      expect(c.proofExpr, isNull);
    });

    test('finalizes solved metavariables in a polymorphic measure term', () {
      final idEnv = _env('fun idA{A: Type}(x: A): A := x');
      final kind = _fun('''
fun f(n: Nat): Nat decreases (idA n) := f n
''');
      final typed = checkTypedMeasure(idEnv, kind);
      final component = typed.components.single;
      expect((component.carrierType as VData).name, 'Nat');
      expect(_hasMeta(component.measureTerm), isFalse);
    });

    test('accepts a non-Nat carrier with a checked relation and proof', () {
      final kind = _fun('''
fun f(c: Bool): Bool
  decreases (c)
  using (colorRel, colorWf) := f c
''');
      final typed = checkTypedMeasure(env, kind);
      final c = typed.components.single;
      expect(c.natDefault, isFalse);
      expect(c.carrierType, isA<VData>());
      expect((c.carrierType as VData).name, 'Bool');
      expect(c.relationTerm, isNotNull);
      expect(c.proofTerm, isNotNull);
      expect(c.relationExpr, isNotNull);
      expect(c.proofExpr, isNotNull);
    });

    test('accepts multiple components with per-component pairs', () {
      final kind = _fun('''
fun f(t: Tree, n: Nat): Nat
  decreases (size t, n)
  using (natFalse, natFalseWf), (natFalse, natFalseWf) := f t n
''');
      final typed = checkTypedMeasure(env, kind);
      expect(typed.components, hasLength(2));
      final first = typed.components[0];
      expect(first.natDefault, isFalse);
      expect((first.carrierType as VData).name, 'Nat');
      final second = typed.components[1];
      expect(second.natDefault, isFalse);
      expect((second.carrierType as VData).name, 'Nat');
    });

    test('accepts an explicit Nat pair (ltRel, natWf)', () {
      final kind = _fun('''
fun f(n: Nat): Nat
  decreases (n)
  using (natFalse, natFalseWf) := f n
''');
      final typed = checkTypedMeasure(env, kind);
      expect(typed.components.single.natDefault, isFalse);
      expect(typed.components.single.relationExpr, isNotNull);
    });

    test('accepts a type-parameterized relation and proof', () {
      final kind = _fun('''
fun f[A: Type](c: Bool): Bool
  decreases (c)
  using (polyRel[A], polyWf[A]) := f c
''');
      final typed = checkTypedMeasure(env, kind);
      expect(typed.components.single.natDefault, isFalse);
      expect(typed.relationScope.isClosedOverValueParams, isTrue);
      expect(
        typed.declarationScope.valueParameters.map((b) => b.name),
        contains('c'),
      );
    });

    test('accepts a level-parameterized relation and proof', () {
      final kind = _fun('''
fun f.{u}[A: Type (u)](c: Bool): Bool
  decreases (c)
  using (lvlRel.{u}, lvlWf.{u}) := f c
''');
      final typed = checkTypedMeasure(env, kind);
      expect(typed.components.single.natDefault, isFalse);
      expect(typed.relationScope.levelParams, ['u']);
    });

    test(
      'a local binder shadowing a value parameter is allowed in closure',
      () {
        final kind = _fun('''
fun f(m: Nat, n: Nat): Nat
  decreases (m)
  using ((m: Nat) => (y: Nat) => False,
    (x: Nat) => accIntro x
      ((y: Nat) => (h: False) => False.rec
        ((_: False) => Acc Nat ((m: Nat) => (y: Nat) => False) y) h))
    := f m n
''');
        final typed = checkTypedMeasure(env, kind);
        expect(typed.components.single.natDefault, isFalse);
      },
    );

    test(
      'collects match branch binders, recursor IH binders, and shadowing',
      () {
        final kind = _fun('''
fun f(t: Tree, n: Nat): Nat
  decreases (t, n)
  using (treeRel, treeWf), (natFalse, natFalseWf) := match t {
  case leaf => zero
  case node l r => match n {
    case zero => zero
    case succ t => Nat.ind
      ((k: Nat) => Nat)
      zero
      ((k: Nat) => (ih: Nat) => f l k)
      n
  }
}
''');
        final typed = checkTypedMeasure(env, kind);
        final nodeBranch = typed.branchScopes.firstWhere(
          (b) => b.kind == 'match' && b.constructor == 'node',
        );
        expect(
          nodeBranch.introduced.map((b) => b.name),
          containsAll(<String>['l', 'r']),
        );
        expect(
          nodeBranch.introduced
              .where((b) => b.kind == MeasureBinderKind.constructorArg)
              .map((b) => b.name),
          ['l', 'r'],
        );
        final shadowBranch = typed.branchScopes.firstWhere(
          (b) =>
              b.kind == 'match' &&
              b.scrutinee == 'n' &&
              b.constructor == 'succ',
        );
        expect(shadowBranch.maskedValueParameters, contains('t'));
        expect(shadowBranch.scope.isValueParameterMasked('t'), isTrue);
        expect(
          shadowBranch.scope.lookup('t')?.kind,
          MeasureBinderKind.constructorArg,
        );
        final recursorBranch = typed.branchScopes.firstWhere(
          (b) => b.kind == 'recursor' && b.constructor == 'succ',
        );
        expect(
          recursorBranch.introduced
              .where((b) => b.kind == MeasureBinderKind.inductionHypothesis)
              .map((b) => b.name),
          ['ih'],
        );
      },
    );

    test('collects an index equation binder for an indexed match', () {
      final vecEnv = _env('''
data Vec[A: Type]: Nat -> Type {
  vnil: Vec A zero;
  vcons: (n: Nat) -> A -> Vec A n -> Vec A (succ n);
}
''');
      final kind = _fun('''
fun vf[A: Type](xs: Vec A zero, m: Nat): Nat
  decreases (m) := match xs {
  case vnil => zero
  case vcons k a rest => m
}
''');
      final typed = checkTypedMeasure(vecEnv, kind);
      final branch = typed.branchScopes.firstWhere(
        (b) => b.kind == 'match' && b.constructor == 'vcons',
      );
      expect(
        branch.introduced.any((b) => b.kind == MeasureBinderKind.indexEquation),
        isTrue,
      );
    });
  });

  group('typed measure failures', () {
    test(
      'relation type mismatch reports component, expected, actual, spans',
      () {
        final kind = _fun('''
fun f(n: Nat): Nat
  decreases (n)
  using (badRel, natFalseWf) := f n
''', 'f');
        final badEnv = _env('val badRel: Nat := zero');
        expect(
          () => checkTypedMeasure(badEnv, kind),
          throwsA(
            isA<DecreasesRelationTypeMismatch>()
                .having((e) => e.funName, 'funName', 'f')
                .having((e) => e.component, 'component', 0)
                .having(
                  (e) => e.expectedType,
                  'expectedType',
                  'Nat -> Nat -> Prop',
                )
                .having((e) => e.actualType, 'actualType', 'Nat')
                .having(
                  (e) => e.span,
                  'span',
                  kind.usingPairs!.single.relation.span,
                )
                .having(
                  (e) => e.componentSpan,
                  'componentSpan',
                  kind.decreases!.single.span,
                ),
          ),
        );
      },
    );

    test(
      'well-foundedness proof type mismatch reports component and spans',
      () {
        final kind = _fun('''
fun f(n: Nat): Nat
  decreases (n)
  using (natFalse, zero) := f n
''');
        expect(
          () => checkTypedMeasure(env, kind),
          throwsA(
            isA<DecreasesWellFoundedTypeMismatch>()
                .having((e) => e.funName, 'funName', 'f')
                .having((e) => e.component, 'component', 0)
                .having(
                  (e) => e.expectedType,
                  'expectedType',
                  contains('(x: Nat) -> Acc Nat'),
                )
                .having((e) => e.actualType, 'actualType', 'Nat')
                .having(
                  (e) => e.span,
                  'span',
                  kind.usingPairs!.single.proof.span,
                )
                .having(
                  (e) => e.componentSpan,
                  'componentSpan',
                  kind.decreases!.single.span,
                ),
          ),
        );
      },
    );

    test('relation and proof free value parameter references are rejected', () {
      final relKind = _fun('''
fun f(m: Nat, n: Nat): Nat
  decreases (m)
  using ((x: Nat) => (y: Nat) => Eq Nat x m,
    (x: Nat) => natFalseWf x) := f m n
''');
      expect(
        () => checkTypedMeasure(env, relKind),
        throwsA(
          isA<DecreasesUnsupportedMeasure>().having(
            (e) => e.reason,
            'reason',
            contains('value parameter `m`'),
          ),
        ),
      );
      final proofKind = _fun('''
fun f(m: Nat, n: Nat): Nat
  decreases (m)
  using (natFalse, (x: Nat) => Eq.rec Nat
    ((a: Nat) => (b: Nat) => (_: Eq Nat a b) => Acc Nat natFalse a)
    m x ((z: Nat) => natFalseWf z) (refl x)) := f m n
''');
      expect(
        () => checkTypedMeasure(env, proofKind),
        throwsA(
          isA<DecreasesUnsupportedMeasure>().having(
            (e) => e.reason,
            'reason',
            contains('value parameter `m`'),
          ),
        ),
      );
    });

    test(
      'a malformed Nat default relation or proof is rejected when present',
      () {
        final badRelEnv = _env('val ltRel: Nat := zero');
        final relKind = _fun('''
fun f(n: Nat): Nat decreases (n) := f n
''');
        expect(
          () => checkTypedMeasure(badRelEnv, relKind),
          throwsA(
            isA<DecreasesRelationTypeMismatch>()
                .having((e) => e.component, 'component', 0)
                .having(
                  (e) => e.expectedType,
                  'expectedType',
                  'Nat -> Nat -> Prop',
                )
                .having((e) => e.actualType, 'actualType', 'Nat'),
          ),
        );
        final badWfEnv = _env('''
fun ltRel(a: Nat, b: Nat): Prop := False
val natWf: Nat := zero
''');
        expect(
          () => checkTypedMeasure(badWfEnv, relKind),
          throwsA(
            isA<DecreasesWellFoundedTypeMismatch>()
                .having((e) => e.component, 'component', 0)
                .having((e) => e.actualType, 'actualType', 'Nat'),
          ),
        );
      },
    );

    test('a non-Nat component without using is rejected', () {
      final kind = _fun('''
fun f(c: Bool): Bool decreases (c) := f c
''');
      expect(
        () => checkTypedMeasure(env, kind),
        throwsA(
          isA<DecreasesUnsupportedMeasure>().having(
            (e) => e.reason,
            'reason',
            contains('using (R, W)'),
          ),
        ),
      );
    });

    test('missing and extra using pairs are rejected with component spans', () {
      final missing = _fun('''
fun f(m: Nat, n: Nat): Nat
  decreases (m, n)
  using (natFalse, natFalseWf) := f m n
''');
      expect(
        () => checkTypedMeasure(env, missing),
        throwsA(
          isA<DecreasesBadParams>().having(
            (e) => e.reason,
            'reason',
            contains('needs 2 pair(s)'),
          ),
        ),
      );
      final extra = _fun('''
fun f(n: Nat): Nat
  decreases (n)
  using (natFalse, natFalseWf), (natFalse, natFalseWf) := f n
''');
      expect(
        () => checkTypedMeasure(env, extra),
        throwsA(
          isA<DecreasesBadParams>()
              .having((e) => e.reason, 'reason', contains('needs 1 pair(s)'))
              .having((e) => e.span, 'span', extra.usingPairs![1].span),
        ),
      );
    });

    test('a Type 1 carrier is rejected', () {
      final kind = _fun('''
fun f[A: Type 1](x: A): Nat
  decreases (x)
  using (colorRel, colorWf) := f x
''');
      expect(
        () => checkTypedMeasure(env, kind),
        throwsA(
          isA<DecreasesUnsupportedMeasure>()
              .having((e) => e.reason, 'reason', contains('Type 0'))
              .having((e) => e.span, 'span', kind.decreases!.single.span),
        ),
      );
    });

    test('a Type 1 result type is rejected', () {
      final kind = _fun('''
fun f(n: Nat): Type decreases (n) := Nat
''');
      expect(
        () => checkTypedMeasure(env, kind),
        throwsA(
          isA<DecreasesUnsupportedMeasure>()
              .having((e) => e.reason, 'reason', contains('Type 0'))
              .having((e) => e.span, 'span', kind.returnType.span),
        ),
      );
    });

    test('bare identifier measure components remain parameter-only in T1', () {
      final single = _fun('''
fun f(n: Nat): Nat decreases (zero) := f n
''');
      expect(
        () => checkTypedMeasure(env, single),
        throwsA(
          isA<DecreasesBadParams>().having(
            (e) => e.reason,
            'reason',
            contains('`zero` is not a value parameter of `f`'),
          ),
        ),
      );
      final multi = _fun('''
fun f(n: Nat, m: Nat): Nat decreases (n, zero) := f n m
''');
      expect(
        () => checkTypedMeasure(env, multi),
        throwsA(
          isA<DecreasesBadParams>().having(
            (e) => e.reason,
            'reason',
            contains('`zero` is not a value parameter of `f`'),
          ),
        ),
      );
      final unknown = _fun('''
fun f(n: Nat): Nat decreases (y) := f n
''');
      expect(
        () => checkTypedMeasure(env, unknown),
        throwsA(
          isA<DecreasesBadParams>().having(
            (e) => e.reason,
            'reason',
            contains('`y` is not a value parameter of `f`'),
          ),
        ),
      );
    });

    test('a block-member reference in a measure is rejected', () {
      final kind = _fun('''
fun f(n: Nat): Nat decreases (f n) := f n
''');
      expect(
        () => checkTypedMeasure(env, kind),
        throwsA(
          isA<DecreasesUnsupportedMeasure>().having(
            (e) => e.reason,
            'reason',
            contains('block member `f`'),
          ),
        ),
      );
    });

    test('using on a non-recursive instance method remains unsupported', () {
      const base = '''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
typeclass C[A: Type] {
  fun f(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat decreases (x) using (rel, wf) := x;
}
''';
      const source = '$preludeSource\n$base';
      expect(
        () => checkProgram(_pp(source)),
        throwsA(
          isA<DecreasesUnsupportedMeasure>()
              .having((e) => e.funName, 'funName', 'f')
              .having((e) => e.reason, 'reason', contains('instance method')),
        ),
      );
    });

    test('using without decreases is rejected', () {
      const source = '''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
fun f(x: Nat): Nat using (ltRel, natWf) := x
''';
      final result = parseProgram(source);
      expect(result, isNot(isA<Success<ParseError, SProgram>>()));
      expect(result.errors, isNotEmpty);
    });
  });

  group('end-to-end routing', () {
    test('an explicit using clause reaches the general encoder and names the '
        'obligation', () {
      const source = '''
$preludeSource
$_defs
fun down(n: Nat): Nat
  decreases (n)
  using (natFalse, natFalseWf) := match n {
  case zero => zero
  case succ n_ => down n_
}
''';
      expect(
        () => checkProgram(_pp(source)),
        throwsA(
          isA<DecreasesProofFailed>()
              .having((e) => e.obligation, 'obligation', contains('call_1:'))
              .having(
                (e) => e.obligation,
                'obligation',
                contains('natFalse n_ (succ n_)'),
              ),
        ),
      );
    });

    test('a non-Nat guarded lexicographic tuple now requires using pairs', () {
      const source = '''
$preludeSource
data T: Type { base: T; step: T -> T; }
fun f(a: T, b: T): T decreases (a, b) := match a {
  case base => base
  case step k => f k b
}
''';
      expect(
        () => checkProgram(_pp(source)),
        throwsA(
          isA<DecreasesUnsupportedMeasure>().having(
            (e) => e.reason,
            'reason',
            contains('non-Nat component needs a `using (R, W)` pair'),
          ),
        ),
      );
    });

    test('a non-decreasing multi-component measure is rejected', () {
      const source = '''
$preludeSource
$_defs
fun down(m: Nat, n: Nat): Nat
  decreases (m, n) using (natFalse, natFalseWf), (natFalse, natFalseWf) :=
  down m n
''';
      expect(
        () => checkProgram(_pp(source)),
        throwsA(
          isA<DecreasesNotDecreasing>().having(
            (e) => e.detail,
            'detail',
            contains('keeps every measure component equal'),
          ),
        ),
      );
      const noUsingSource = '''
$preludeSource
$_defs
fun ltRel(a: Nat, b: Nat): Prop := False
fun natWf(x: Nat): Acc Nat ltRel x :=
  accIntro x ((y: Nat) => (h: False) =>
    False.rec ((_: False) => Acc Nat ltRel y) h)
fun down(m: Nat, n: Nat): Nat
  decreases (size leaf, n) := down m n
''';
      expect(
        () => checkProgram(_pp(noUsingSource)),
        throwsA(isA<DecreasesNotDecreasing>()),
      );
    });
  });
}
