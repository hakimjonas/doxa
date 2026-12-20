/// Completed typeclass surface: superclasses, multi-parameter classes, and
/// local dictionaries.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/meta.dart' show firstMetaIdIn;
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

/// Parse a program, asserting success.
SProgram pp(String input) {
  final r = parseProgram(input);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

const _prelude = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
''';

const _eqb = '''
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
''';

/// A true dictionary for Nat and a comparison helper.
const _eqbNat = '''
fun equalsNat(x: Nat, y: Nat): Bool := match x {
  case zero => match y {
    case zero => true_
    case succ _ => false_
  }
  case succ n => match y {
    case zero => false_
    case succ m => equalsNat n m
  }
}
''';

Value _evalBinding(TopEnv env, String name) {
  final binding = env.bindings.firstWhere((b) => b.name == name);
  return eval(binding.term, env.toCtx().env);
}

String _ctorName(Value value) {
  expect(value, isA<VConstr>());
  return (value as VConstr).ctorName;
}

String _program(String body) => '$_prelude\n$_eqb\n$_eqbNat\n$body';

void main() {
  group('superclasses', () {
    test('eq resolves through a local Ord constraint', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}

impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := equalsNat x y;
}

impl Ord[Nat] {
  fun cmp(x: Nat, y: Nat): Bool := equalsNat x y;
}

fun eqViaOrd[A: Ord](x: A, y: A): Bool := equals x y
val r : Bool := eqViaOrd Nat zero zero
'''),
        ),
      );

      final ord = env.classRegistry['Ord']!;
      expect(ord.superclassName, 'Eqb');
      expect(ord.superclassParameters, ['A']);
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('a two-level chain derives the root dictionary', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}

typeclass Ordered[A: Type]: Ord[A] {
  fun le(x: A, y: A): Bool;
}

impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := equalsNat x y;
}

impl Ord[Nat] {
  fun cmp(x: Nat, y: Nat): Bool := equalsNat x y;
}

impl Ordered[Nat] {
  fun le(x: Nat, y: Nat): Bool := equalsNat x y;
}

fun eqViaOrdered[A: Ordered](x: A, y: A): Bool := equals x y
val r : Bool := eqViaOrdered Nat zero zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('a subclass instance without a parent is rejected', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}

impl Ord[Nat] {
  fun cmp(x: Nat, y: Nat): Bool := equalsNat x y;
}
'''),
          ),
        ),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'Nat'),
        ),
      );
    });

    test('a direct dictionary is preferred over a derived one', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}

fun eqbFalse(x: Nat, y: Nat): Bool := false_
fun eqbTrue(x: Nat, y: Nat): Bool := true_

impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := eqbFalse x y;
}

impl Ord[Nat] {
  fun cmp(x: Nat, y: Nat): Bool := eqbFalse x y;
}

fun viaBoth[A: Type](eqbD: Eqb A, ordD: Ord A, x: A): Bool := equals x x

val r : Bool := viaBoth Nat (mkEqb eqbTrue) _impl_Ord_Nat zero
'''),
        ),
      );
      // The direct Eqb parameter wins; the Ord parent returns false.
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('a registered direct instance is preferred over a derived one', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}

impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := equalsNat x y;
}

impl Ord[Nat] {
  fun cmp(x: Nat, y: Nat): Bool := equalsNat x y;
}

val r : Bool := equals zero zero
'''),
        ),
      );
      final term = env.bindings.firstWhere((b) => b.name == 'r').term;
      expect(term.toString(), contains('_impl_Eqb_Nat'));
      expect(term.toString(), isNot(contains('_super')));
    });

    test(
      'two subclass dictionaries providing the same parent are ambiguous',
      () {
        expect(
          () => checkProgram(
            pp(
              _program('''
typeclass OrdA[A: Type]: Eqb[A] {
  fun cmpa(x: A, y: A): Bool;
}

typeclass OrdB[A: Type]: Eqb[A] {
  fun cmpb(x: A, y: A): Bool;
}

fun f[A: OrdA & OrdB](x: A): Bool := equals x x
'''),
            ),
          ),
          throwsA(
            isA<OverlappingInstances>()
                .having((e) => e.className, 'className', 'Eqb')
                .having(
                  (e) => e.instanceNames,
                  'instanceNames',
                  contains('OrdA'),
                )
                .having(
                  (e) => e.instanceNames,
                  'instanceNames',
                  contains('OrdB'),
                ),
          ),
        );
      },
    );

    test('a parameterised parent is derived from a local dictionary', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Rel[A: Type, B: Type] {
  fun rel(x: A, y: B): Bool;
}

typeclass C2[A: Type, B: Type]: Rel[A, B] {
  fun c2(x: A, y: B): Bool;
}

fun relTrue(x: Nat, y: Bool): Bool := true_
fun c2Nat(x: Nat, y: Bool): Bool := true_

impl Rel[Nat, Bool] {
  fun rel(x: Nat, y: Bool): Bool := relTrue x y;
}

impl C2[Nat, Bool] {
  fun c2(x: Nat, y: Bool): Bool := c2Nat x y;
}

fun relViaC2[A: Type, B: Type](d: C2[A, B], x: A, y: B): Bool := rel x y

val r : Bool := relViaC2 Nat Bool _impl_C2_Nat_Bool zero true_
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test(
      'a repeated superclass parameter derives the matching parent goal',
      () {
        final env = checkProgram(
          pp(
            _program('''
typeclass Rel[A: Type, B: Type] {
  fun rel(x: A, y: B): Bool;
}

typeclass Ord[A: Type]: Rel[A, A] {
  fun cmp(x: A, y: A): Bool;
}

fun relTrue(x: Nat, y: Nat): Bool := true_
fun cmpTrue(x: Nat, y: Nat): Bool := true_
fun relViaOrd[A: Ord](x: A, y: A): Bool := rel x y

fun deriveNat(x: Nat, y: Nat): Bool := {
  val d : Ord Nat := mkOrd (mkRel relTrue) cmpTrue;
  val r : Bool := relViaOrd Nat x y;
  r
}

val r : Bool := deriveNat zero zero
'''),
          ),
        );
        expect(_ctorName(_evalBinding(env, 'r')), 'true_');
        expect(
          () => checkProgram(
            pp(
              _program('''
typeclass Rel[A: Type, B: Type] {
  fun rel(x: A, y: B): Bool;
}

typeclass Ord[A: Type]: Rel[A, A] {
  fun cmp(x: A, y: A): Bool;
}

val bad : Bool := rel zero true_
'''),
            ),
          ),
          throwsA(
            isA<NoInstanceFound>()
                .having((e) => e.className, 'className', 'Rel')
                .having(
                  (e) => e.targetType,
                  'targetType',
                  allOf(contains('Nat'), contains('Bool')),
                ),
          ),
        );
      },
    );

    test('a superclass applied to a closed argument is accepted', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Rel[A: Type, B: Type] {
  fun rel(x: A, y: B): Bool;
}

typeclass C[A: Type]: Rel[A, Nat] {
  fun c(x: A): Bool;
}

impl Rel[Nat, Nat] {
  fun rel(x: Nat, y: Nat): Bool := equalsNat x y;
}

impl C[Nat] {
  fun c(x: Nat): Bool := true_;
}

fun relViaC[A: C](x: A): Bool := rel x zero

val r : Bool := relViaC Nat zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
      expect(env.classRegistry['C']!.superclassParameters, isEmpty);
    });

    test('a nested parent argument derives and registers through a generic '
        'parent instance', () {
      final env = checkProgram(
        pp(
          _program('''
data List[A: Type] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}

typeclass Rel[A: Type, B: Type] {
  fun rel(x: A, y: B): Bool;
}

typeclass C[A: Type]: Rel[List A, A] {
  fun c(x: A): Bool;
}

impl[A: Type] Rel[List A, A] {
  fun rel(x: List A, y: A): Bool := true_;
}

impl C[Nat] {
  fun c(x: Nat): Bool := true_;
}

fun relViaC[A: C](x: A): Bool := rel (cons x nil) x

val r : Bool := relViaC Nat zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
      expect(env.classRegistry['C']!.superclassParameters, isEmpty);
    });

    test(
      'a default method type instantiates with a general parent argument',
      () {
        final env = checkProgram(
          pp(
            _program('''
data List[A: Type] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}

typeclass Rel[A: Type, B: Type] {
  fun rel(x: A, y: B): Bool;
}

typeclass C[A: Type]: Rel[List A, A] {
  fun check(x: List A, y: A): Bool := rel x y;
  fun other(x: List A, y: A): Bool;
}

impl Rel[List Nat, Nat] {
  fun rel(x: List Nat, y: Nat): Bool := true_;
}

impl C[Nat] {
  fun other(x: List Nat, y: Nat): Bool := false_;
}

val r : Bool := check (cons zero nil) zero
'''),
          ),
        );
        expect(_ctorName(_evalBinding(env, 'r')), 'true_');
      },
    );

    test('a class law references an inherited parent method under a general '
        'parent instantiation', () {
      final env = checkProgram(
        pp(
          _program('''
data List[A: Type] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}

data Eq[A: Type]: A -> A -> Prop {
  refl: (x: A) -> Eq A x x;
}

typeclass Rel[A: Type, B: Type] {
  fun rel(x: A, y: B): Bool;
}

typeclass C[A: Type]: Rel[List A, A] {
  fun c(x: A): Bool;
  fun law(x: List A, y: A): Eq Bool (rel x y) (rel x y);
}

impl Rel[List Nat, Nat] {
  fun rel(x: List Nat, y: Nat): Bool := true_;
}

impl C[Nat] {
  fun c(x: Nat): Bool := true_;
  fun law(x: List Nat, y: Nat): Eq Bool (rel x y) (rel x y) := refl true_;
}

val l : Eq Bool (rel (cons zero nil) zero) (rel (cons zero nil) zero) :=
  law (cons zero nil) zero
'''),
        ),
      );
      expect(env.bindings.where((b) => b.name == 'C.law'), hasLength(1));
      expect(_ctorName(_evalBinding(env, 'l')), 'refl');
    });

    test(
      'a parent method substitution avoids capturing a child class parameter',
      () {
        final env = checkProgram(
          pp(
            _program('''
data List[A: Type] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}

typeclass P[A: Type] {
  fun f(B: Nat): A;
}

typeclass C[B: Type]: P[List B] {
  fun g(n: Nat, xs: List B): List B := f n;
  fun h(n: Nat, xs: List B): List B;
}

impl P[List Nat] {
  fun f(B: Nat): List Nat := nil;
}

impl C[Nat] {
  fun h(n: Nat, xs: List Nat): List Nat := nil;
}

val r : List Nat := g zero (cons zero nil)
'''),
          ),
        );
        expect(_ctorName(_evalBinding(env, 'r')), 'nil');
      },
    );
  });

  group('multiple superclasses', () {
    const parents = '''
typeclass P[A: Type] {
  fun p(x: A): Bool;
}
typeclass Q[A: Type] {
  fun q(x: A): Bool;
}
typeclass R[A: Type]: P[A] & Q[A] {
  fun r(x: A): Bool;
}
''';

    test('a multi-parent subclass derives either parent dictionary', () {
      final env = checkProgram(
        pp(
          _program('''
$parents
impl P[Nat] {
  fun p(x: Nat): Bool := true_;
}
impl Q[Nat] {
  fun q(x: Nat): Bool := false_;
}
impl R[Nat] {
  fun r(x: Nat): Bool := true_;
}
fun viaP[A: R](x: A): Bool := p x
fun viaQ[A: R](x: A): Bool := q x
val pResult : Bool := viaP Nat zero
val qResult : Bool := viaQ Nat zero
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'pResult')), 'true_');
      expect(_ctorName(_evalBinding(env, 'qResult')), 'false_');
    });

    test('an instance embeds both parent dictionaries in parent order', () {
      final env = checkProgram(
        pp(
          _program('''
$parents
impl P[Nat] {
  fun p(x: Nat): Bool := true_;
}
impl Q[Nat] {
  fun q(x: Nat): Bool := false_;
}
impl R[Nat] {
  fun r(x: Nat): Bool := true_;
}
'''),
        ),
      );
      final term =
          env.bindings
              .firstWhere((binding) => binding.name == '_impl_R_Nat')
              .term
              .toString();
      final pIndex = term.indexOf('_impl_P_Nat');
      final qIndex = term.indexOf('_impl_Q_Nat');
      expect(pIndex, greaterThanOrEqualTo(0));
      expect(qIndex, greaterThan(pIndex));
    });

    test('registration reports the first missing parent in order', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
$parents
impl R[Nat] {
  fun r(x: Nat): Bool := true_;
}
'''),
          ),
        ),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'P')
              .having((e) => e.targetType, 'targetType', 'Nat'),
        ),
      );
      expect(
        () => checkProgram(
          pp(
            _program('''
$parents
impl P[Nat] {
  fun p(x: Nat): Bool := true_;
}
impl R[Nat] {
  fun r(x: Nat): Bool := true_;
}
'''),
          ),
        ),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Q')
              .having((e) => e.targetType, 'targetType', 'Nat'),
        ),
      );
    });

    test('each parent independently requires every class parameter', () {
      const twoParam = '''
typeclass P2[A: Type, B: Type] {
  fun p2(x: A, y: B): Bool;
}
typeclass One[A: Type] {
  fun one(x: A): Bool;
}
''';
      expect(
        () => checkProgram(
          pp(
            _program('''
$twoParam
typeclass First[A: Type, B: Type]: One[A] & P2[A, B] {
  fun first(x: A): Bool;
}
'''),
          ),
        ),
        throwsA(
          isA<TypeclassUnsupported>().having(
            (e) => e.reason,
            'reason',
            allOf(
              contains('"B"'),
              contains('does not appear in the superclass "One"'),
            ),
          ),
        ),
      );
      expect(
        () => checkProgram(
          pp(
            _program('''
$twoParam
typeclass Second[A: Type, B: Type]: P2[A, B] & One[A] {
  fun second(x: A): Bool;
}
'''),
          ),
        ),
        throwsA(
          isA<TypeclassUnsupported>().having(
            (e) => e.reason,
            'reason',
            allOf(
              contains('"B"'),
              contains('does not appear in the superclass "One"'),
            ),
          ),
        ),
      );
    });

    test('each parent rejects an open non-pattern argument independently', () {
      const rel = '''
typeclass Rel[A: Type, B: Type] {
  fun rel(x: A, y: B): Bool;
}
typeclass PairRel[A: Type, B: Type] {
  fun pairRel(x: A, y: B): Bool;
}
''';
      expect(
        () => checkProgram(
          pp(
            _program('''
$rel
typeclass C[A: Type]: PairRel[A -> Nat, A] & Rel[A, A] {
  fun c(x: A): Bool;
}
'''),
          ),
        ),
        throwsA(
          isA<TypeclassUnsupported>().having(
            (e) => e.reason,
            'reason',
            allOf(
              contains('superclass "PairRel"'),
              contains('argument 1'),
              contains('not a supported target pattern'),
            ),
          ),
        ),
      );
      expect(
        () => checkProgram(
          pp(
            _program('''
$rel
typeclass C[A: Type]: Rel[A, A] & PairRel[A, A -> Nat] {
  fun c(x: A): Bool;
}
'''),
          ),
        ),
        throwsA(
          isA<TypeclassUnsupported>().having(
            (e) => e.reason,
            'reason',
            allOf(
              contains('superclass "PairRel"'),
              contains('argument 2'),
              contains('not a supported target pattern'),
            ),
          ),
        ),
      );
    });

    test('an unknown or wrong-arity parent is rejected by name', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass P[A: Type] {
  fun p(x: A): Bool;
}
typeclass C[A: Type]: P[A] & Nope[A] {
  fun c(x: A): Bool;
}
'''),
          ),
        ),
        throwsA(
          isA<UnknownTypeclass>().having(
            (e) => e.className,
            'className',
            'Nope',
          ),
        ),
      );
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass P[A: Type] {
  fun p(x: A): Bool;
}
typeclass Two[A: Type, B: Type] {
  fun two(x: A, y: B): Bool;
}
typeclass C[A: Type]: P[A] & Two[A] {
  fun c(x: A): Bool;
}
'''),
          ),
        ),
        throwsA(
          isA<TypeclassArityMismatch>()
              .having((e) => e.className, 'className', 'Two')
              .having((e) => e.expected, 'expected', 2)
              .having((e) => e.got, 'got', 1),
        ),
      );
    });

    test('a duplicate parent class is rejected naming the class', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass P[A: Type] {
  fun p(x: A): Bool;
}
typeclass C[A: Type]: P[A] & P[A] {
  fun c(x: A): Bool;
}
'''),
          ),
        ),
        throwsA(
          isA<TypeclassUnsupported>().having(
            (e) => e.reason,
            'reason',
            allOf(contains('"P"'), contains('more than once')),
          ),
        ),
      );
    });

    test('a default with conflicting inherited methods is rejected', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass Left[A: Type] {
  fun shared(x: A): Bool;
}
typeclass Right[A: Type] {
  fun shared(x: A): Bool;
}
typeclass Both[A: Type]: Left[A] & Right[A] {
  fun combine(x: A): Bool := shared x;
}
'''),
          ),
        ),
        throwsA(
          isA<TypeclassUnsupported>().having(
            (e) => e.reason,
            'reason',
            allOf(
              contains('"shared"'),
              contains('Left'),
              contains('Right'),
              contains('unique declaring class'),
            ),
          ),
        ),
      );
    });

    test('a default with a shared ancestor method is accepted', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Base[A: Type] {
  fun shared(x: A): Bool;
}
typeclass Left[A: Type]: Base[A] {
  fun left(x: A): Bool;
}
typeclass Right[A: Type]: Base[A] {
  fun right(x: A): Bool;
}
typeclass Diamond[A: Type]: Left[A] & Right[A] {
  fun flag(x: A): Bool := true_;
}
'''),
        ),
      );

      expect(
        env.classRegistry['Diamond']!.defaults.containsKey('flag'),
        isTrue,
      );
    });

    test('a default may reference methods from both parents', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass P[A: Type] {
  fun p(x: A): Bool;
}
typeclass Q[A: Type] {
  fun q(x: A): Bool;
}
fun andb(a: Bool, b: Bool): Bool := match a {
  case true_ => b
  case false_ => false_
}
typeclass R[A: Type]: P[A] & Q[A] {
  fun both(x: A): Bool := andb (p x) (q x);
}
impl P[Nat] {
  fun p(x: Nat): Bool := true_;
}
impl Q[Nat] {
  fun q(x: Nat): Bool := false_;
}
impl R[Nat] { }
val r : Bool := both zero
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'r')), 'false_');
    });

    test('defaults substitute each parent argument expression', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass P[A: Type, B: Type] {
  fun p(x: A, y: B): Bool;
}
typeclass Q[A: Type, B: Type] {
  fun q(x: A, y: B): Bool;
}
fun andb(a: Bool, b: Bool): Bool := match a {
  case true_ => b
  case false_ => false_
}
typeclass R[A: Type, B: Type]: P[B, A] & Q[A, B] {
  fun both(x: A, y: B): Bool := andb (p y x) (q x y);
}
impl P[Bool, Nat] {
  fun p(x: Bool, y: Nat): Bool := true_;
}
impl Q[Nat, Bool] {
  fun q(x: Nat, y: Bool): Bool := true_;
}
impl R[Nat, Bool] { }
val r : Bool := both zero true_
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('repeated, closed, and nested parent arguments derive per parent', () {
      final env = checkProgram(
        pp(
          _program('''
data List[A: Type] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}
typeclass P[A: Type, B: Type] {
  fun p(x: A, y: B): Bool;
}
typeclass Tri[A: Type, B: Type, C: Type] {
  fun tri(x: A, y: B, z: C): Bool;
}
typeclass Repeated[A: Type, B: Type]: P[A, B] & Tri[A, B, A] {
  fun r(x: A): Bool;
}
typeclass Closed[A: Type, B: Type]: P[A, B] & Tri[A, B, Nat] {
  fun c(x: A): Bool;
}
typeclass Nested[A: Type, B: Type]: P[A, B] & Tri[List A, B, A] {
  fun n(x: A): Bool;
}
impl P[Nat, Bool] {
  fun p(x: Nat, y: Bool): Bool := true_;
}
impl Tri[Nat, Bool, Nat] {
  fun tri(x: Nat, y: Bool, z: Nat): Bool := true_;
}
impl Tri[List Nat, Bool, Nat] {
  fun tri(x: List Nat, y: Bool, z: Nat): Bool := true_;
}
impl Repeated[Nat, Bool] {
  fun r(x: Nat): Bool := true_;
}
impl Closed[Nat, Bool] {
  fun c(x: Nat): Bool := true_;
}
impl Nested[Nat, Bool] {
  fun n(x: Nat): Bool := true_;
}
fun pViaRepeated[A: Type, B: Type](d: Repeated[A, B], x: A, y: B): Bool :=
  p x y
fun triViaRepeated[A: Type, B: Type](d: Repeated[A, B], x: A, y: B): Bool :=
  tri x y x
fun triViaClosed[A: Type, B: Type](d: Closed[A, B], x: A, y: B): Bool :=
  tri x y zero
fun triViaNested[A: Type, B: Type](d: Nested[A, B], x: A, y: B): Bool :=
  tri (cons x nil) y x
val pResult : Bool :=
  pViaRepeated Nat Bool _impl_Repeated_Nat_Bool zero true_
val repeatedResult : Bool :=
  triViaRepeated Nat Bool _impl_Repeated_Nat_Bool zero true_
val closedResult : Bool :=
  triViaClosed Nat Bool _impl_Closed_Nat_Bool zero true_
val nestedResult : Bool :=
  triViaNested Nat Bool _impl_Nested_Nat_Bool zero true_
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'pResult')), 'true_');
      expect(_ctorName(_evalBinding(env, 'repeatedResult')), 'true_');
      expect(_ctorName(_evalBinding(env, 'closedResult')), 'true_');
      expect(_ctorName(_evalBinding(env, 'nestedResult')), 'true_');
      final pTerm =
          env.bindings
              .firstWhere((binding) => binding.name == 'pViaRepeated')
              .term
              .toString();
      final triTerm =
          env.bindings
              .firstWhere((binding) => binding.name == 'triViaRepeated')
              .term
              .toString();
      expect(pTerm, contains('_super'));
      expect(triTerm, contains('_super2'));
    });

    test(
      'a local multi-parent dictionary derives the correct parent field',
      () {
        final env = checkProgram(
          pp(
            _program('''
typeclass P[A: Type] {
  fun p(x: A): Bool;
}
typeclass Q[A: Type] {
  fun q(x: A): Bool;
}
typeclass R[A: Type]: P[A] & Q[A] {
  fun r(x: A): Bool;
}
fun pFalse(x: Nat): Bool := false_
fun qTrue(x: Nat): Bool := true_
fun useParents(x: Nat): Bool := {
  val d : R Nat := mkR (mkP pFalse) (mkQ qTrue) ((y: Nat) => true_);
  q x
}
val r : Bool := useParents zero
'''),
          ),
        );

        expect(_ctorName(_evalBinding(env, 'r')), 'true_');
        final term =
            env.bindings
                .firstWhere((binding) => binding.name == 'useParents')
                .term
                .toString();
        expect(term, contains('_super2'));
      },
    );

    test('two providers for one parent remain OverlappingInstances', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass Base[A: Type] {
  fun base(x: A): Bool;
}
typeclass Left[A: Type]: Base[A] {
  fun left(x: A): Bool;
}
typeclass Right[A: Type]: Base[A] {
  fun right(x: A): Bool;
}
fun useBase[A: Type](d1: Left[A], d2: Right[A], x: A): Bool := base x
'''),
          ),
        ),
        throwsA(
          isA<OverlappingInstances>()
              .having((e) => e.className, 'className', 'Base')
              .having(
                (e) => e.instanceNames,
                'instanceNames',
                containsAll(<String>['Left', 'Right']),
              ),
        ),
      );
    });

    test('a level-polymorphic multi-parent class records both parents', () {
      final env = checkProgram(
        pp('''
$_prelude
typeclass P.{v}[A: Type (v)] {
  fun p(x: A): Bool;
}
typeclass Q.{v}[A: Type (v)] {
  fun q(x: A): Bool;
}
typeclass R.{u}[A: Type (u)]: P.{u}[A] & Q.{u}[A] {
  fun r(x: A): Bool;
}
'''),
      );
      final r = env.classRegistry['R']!;
      expect(r.superclasses.map((s) => s.className), ['P', 'Q']);
      expect(r.superclasses.map((s) => s.fieldName), ['_super', '_super2']);
      expect(
        r.superclasses.every((s) => s.argumentPatterns.length == 1),
        isTrue,
      );
    });
  });

  group('multi-parameter classes', () {
    test('a concrete two-parameter instance is selected', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Convert[A: Type, B: Type] {
  fun conv(x: A, y: B): B;
}

impl Convert[Nat, Bool] {
  fun conv(x: Nat, y: Bool): Bool := y;
}

val r : Bool := conv zero true_
'''),
        ),
      );
      final info = env.classRegistry['Convert']!.instances.single;
      expect(info.targetHeads, ['Nat', 'Bool']);
      expect(info.targetArities, [0, 0]);
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('a generic instance for bare parameters is accepted', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Pair[A: Type, B: Type] {
  fun fst(x: A, y: B): A;
}

impl[A: Type, B: Type] Pair[A, B] {
  fun fst(x: A, y: B): A := x;
}

val r : Nat := fst zero true_
'''),
        ),
      );
      final info = env.classRegistry['Pair']!.instances.single;
      expect(info.targetHeads, ['*', '*']);
      expect(info.targetWildcards, ['A', 'B']);
      expect(_ctorName(_evalBinding(env, 'r')), 'zero');
    });

    test('a constrained parameter is discharged for the goal', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Pair[A: Type, B: Type] {
  fun bothEq(x: A, y: B): Bool;
}

impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := equalsNat x y;
}

impl[A: Eqb, B: Type] Pair[A, B] {
  fun bothEq(x: A, y: B): Bool := equals x x;
}

val r : Bool := bothEq zero true_
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('the second target argument selects a distinct instance', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Tag[A: Type, B: Type] {
  fun tag(x: A, y: B): B;
}

impl Tag[Nat, Bool] {
  fun tag(x: Nat, y: Bool): Bool := y;
}

impl Tag[Nat, Nat] {
  fun tag(x: Nat, y: Nat): Nat := y;
}

val toBool : Bool := tag zero true_
val toNat : Nat := tag zero zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'toBool')), 'true_');
      expect(_ctorName(_evalBinding(env, 'toNat')), 'zero');
    });

    test('a mismatch at the second argument is not an instance', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass Tag[A: Type, B: Type] {
  fun tag(x: A, y: B): B;
}

impl Tag[Nat, Bool] {
  fun tag(x: Nat, y: Bool): Bool := y;
}

val bad : Nat := tag zero zero
'''),
          ),
        ),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Tag')
              .having((e) => e.targetType, 'targetType', 'Tag Nat Nat'),
        ),
      );
    });

    test(
      'a target argument that is applied instead of bare is not an instance',
      () {
        expect(
          () => checkProgram(
            pp(
              _program('''
data Box[A: Type] : Type {
  box : A -> Box A;
}

typeclass Tag[A: Type, B: Type] {
  fun tag(x: A, y: B): B;
}

impl Tag[Nat, Bool] {
  fun tag(x: Nat, y: Bool): Bool := y;
}

val bad : Bool := tag zero (box zero)
'''),
            ),
          ),
          throwsA(
            isA<NoInstanceFound>()
                .having((e) => e.className, 'className', 'Tag')
                .having(
                  (e) => e.targetType,
                  'targetType',
                  allOf(contains('Nat'), contains('Box')),
                ),
          ),
        );
      },
    );

    test('a duplicate target tuple is rejected', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass Tag[A: Type, B: Type] {
  fun tag(x: A, y: B): B;
}

impl Tag[Nat, Bool] {
  fun tag(x: Nat, y: Bool): Bool := true_;
}

impl Tag[Nat, Bool] {
  fun tag(x: Nat, y: Bool): Bool := false_;
}
'''),
          ),
        ),
        throwsA(
          isA<OverlappingInstances>()
              .having((e) => e.className, 'className', 'Tag')
              .having((e) => e.targetType, 'targetType', 'Tag Nat Bool'),
        ),
      );
    });

    test('a concrete instance is more specific than a wildcard instance', () {
      final registered = checkProgram(
        pp(
          _program('''
typeclass C[A: Type, B: Type] {
  fun f(x: A, y: B): B;
}

impl[A: Type, B: Type] C[A, B] {
  fun f(x: A, y: B): B := y;
}

impl C[Nat, Bool] {
  fun f(x: Nat, y: Bool): Bool := false_;
}
'''),
        ),
      );
      final instances = registered.classRegistry['C']!.instances;
      expect(instances.length, 2);
      expect(
        instances.where((i) => i.targetHeads.join(',') == '*,*').length,
        1,
      );
      expect(
        instances.where((i) => i.targetHeads.join(',') == 'Nat,Bool').length,
        1,
      );

      final env = checkProgram(
        pp(
          _program('''
typeclass C[A: Type, B: Type] {
  fun f(x: A, y: B): B;
}

impl[A: Type, B: Type] C[A, B] {
  fun f(x: A, y: B): B := y;
}

impl C[Nat, Bool] {
  fun f(x: Nat, y: Bool): Bool := false_;
}

val r : Bool := f zero true_
val g : Nat := f zero zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'false_');
      expect(_ctorName(_evalBinding(env, 'g')), 'zero');
    });
  });

  group('restrictions', () {
    test('a default method body fills an omitted instance method', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Show[A: Type] {
  fun show(x: A): Bool := true_;
  fun other(x: A): Bool;
}
impl Show[Nat] {
  fun other(x: Nat): Bool := false_;
}
val result : Bool := show zero
'''),
        ),
      );

      expect(env.classRegistry['Show']!.defaults.containsKey('show'), isTrue);
      expect(_ctorName(_evalBinding(env, 'result')), 'true_');
    });

    test('a class parameter absent from the parent arguments is rejected', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass Rel[A: Type, B: Type] {
  fun rel(x: A, y: B): Bool;
}

typeclass C[A: Type, B: Type]: Rel[A, Nat] {
  fun c(x: A): Bool;
}
'''),
          ),
        ),
        throwsA(
          isA<TypeclassUnsupported>().having(
            (e) => e.reason,
            'reason',
            allOf(
              contains('"B"'),
              contains('does not appear in the superclass "Rel"'),
            ),
          ),
        ),
      );
    });

    test(
      'an instance parameter that is absent from the target is rejected',
      () {
        expect(
          () => checkProgram(
            pp(
              _program('''
typeclass Pair[A: Type, B: Type] {
  fun fst(x: A, y: B): A;
}

impl[A: Type, B: Type] Pair[A, Nat] {
  fun fst(x: A, y: Nat): A := x;
}
'''),
            ),
          ),
          throwsA(
            isA<UnsupportedInstanceTarget>().having(
              (e) => e.reason,
              'reason',
              allOf(
                contains('"B"'),
                contains('does not occur in the target'),
                contains('cannot be determined'),
              ),
            ),
          ),
        );
      },
    );

    test(
      'an open non-pattern parent argument is rejected with a named reason',
      () {
        expect(
          () => checkProgram(
            pp(
              _program('''
typeclass Rel[A: Type, B: Type] {
  fun rel(x: A, y: B): Bool;
}

typeclass C[A: Type]: Rel[A -> Nat, A] {
  fun c(x: A): Bool;
}
'''),
            ),
          ),
          throwsA(
            isA<TypeclassUnsupported>().having(
              (e) => e.reason,
              'reason',
              allOf(
                contains('superclass "Rel"'),
                contains('argument 1'),
                contains('not a supported target pattern'),
              ),
            ),
          ),
        );
      },
    );
  });

  group('local dictionaries', () {
    test('a local val of the dictionary type supplies the instance', () {
      final env = checkProgram(
        pp(
          _program('''
fun useEqb[A: Eqb](x: A, y: A): Bool := equals x y

fun localEq(x: Nat, y: Nat): Bool := {
  val d : Eqb Nat := mkEqb equalsNat;
  val r : Bool := useEqb Nat x y;
  r
}

val r : Bool := localEq zero zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('a local subclass dictionary derives its parent', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}

fun cmpNat(x: Nat, y: Nat): Bool := true_
fun useEqb[A: Eqb](x: A, y: A): Bool := equals x y

fun localOrd(x: Nat, y: Nat): Bool := {
  val d : Ord Nat := mkOrd (mkEqb equalsNat) cmpNat;
  val r : Bool := useEqb Nat x y;
  r
}

val r : Bool := localOrd zero zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('a local dictionary supplies the block tail', () {
      final env = checkProgram(
        pp(
          _program('''
fun useEqb[A: Eqb](x: A, y: A): Bool := equals x y

fun localEq(x: Nat, y: Nat): Bool := {
  val d : Eqb Nat := mkEqb equalsNat;
  useEqb Nat x y
}

val r : Bool := localEq zero zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('a local subclass dictionary supplies the block tail', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}

fun cmpNat(x: Nat, y: Nat): Bool := true_
fun useEqb[A: Eqb](x: A, y: A): Bool := equals x y

fun localOrd(x: Nat, y: Nat): Bool := {
  val d : Ord Nat := mkOrd (mkEqb equalsNat) cmpNat;
  useEqb Nat x y
}

val r : Bool := localOrd zero zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('a local dictionary does not escape its binding', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
fun useEqb[A: Eqb](x: A, y: A): Bool := equals x y

fun localEq(x: Nat, y: Nat): Bool := {
  val d : Eqb Nat := mkEqb equalsNat;
  val r : Bool := useEqb Nat x y;
  r
}

fun leak(x: Nat, y: Nat): Bool := useEqb Nat x y
'''),
          ),
        ),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'Nat'),
        ),
      );
    });
  });

  group('postponed typeclass obligations', () {
    test('an inserted dictionary resolves after its method arguments', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Monoid[A: Type] {
  fun multiply(x: A, y: A): A;
  fun one(): A;
}
impl Monoid[Nat] {
  fun multiply(x: Nat, y: Nat): Nat := x;
  fun one(): Nat := succ zero;
}
val r : Nat := Monoid.multiply zero (succ zero)
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'zero');
      final binding = env.bindings.firstWhere((b) => b.name == 'r');
      expect(firstMetaIdIn(binding.term), isNull);
    });

    test('an inserted dictionary waits for the expected type', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass C[A: Type] {
  fun get(x: Nat): A;
}
impl C[Nat] {
  fun get(x: Nat): Nat := succ zero;
}
fun needNat(x: Nat): Nat := x
val r : Nat := needNat (C.get zero)
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
      final binding = env.bindings.firstWhere((b) => b.name == 'r');
      expect(firstMetaIdIn(binding.term), isNull);
    });

    test('a placeholder solution closes over local binders', () {
      final env = checkProgram(
        pp(
          _program('''
data List[A: Type] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}
typeclass C[A: Type] {
  fun get(): A;
}
impl [A: Type] C[List A] {
  fun get(): List A := nil;
}
fun pick{A: Type}(xs: List A, y: A): Nat := zero
fun use{B: Type}(xs: List B, b: B): Nat := pick C.get b
val xs : List Nat := nil
val r : Nat := use xs zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'zero');
      final binding = env.bindings.firstWhere((b) => b.name == 'use');
      expect(firstMetaIdIn(binding.term), isNull);
    });

    test('a local dictionary wins before deferral', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Tag[A: Type] {
  fun tag(x: Nat): Nat;
}
impl Tag[Nat] {
  fun tag(x: Nat): Nat := succ zero;
}
fun local(x: Nat): Nat := {
  val d : Tag Nat := mkTag ((y: Nat) => zero);
  Tag.tag x
}
val r : Nat := local zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'zero');
    });

    test('a failed obligation reports NoInstanceFound after resolution', () {
      final source = _program('''
typeclass Show[A: Type] {
  fun show(x: A): Nat;
}
impl Show[Nat] {
  fun show(x: Nat): Nat := zero;
}
val bad : Nat := Show.show true_
''');
      final use = source.indexOf('Show.show');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Show')
              .having((e) => e.targetType, 'targetType', 'Bool')
              .having((e) => e.span.start, 'span start', use),
        ),
      );
    });

    test('a definite inner constraint failure is retained', () {
      final source = _program('''
data List[A: Type] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}
typeclass Render[A: Type] {
  fun render(x: A): Nat;
}
impl [A: Eqb] Render[List A] {
  fun render(x: List A): Nat := zero;
}
fun mkList(b: Bool): List Bool := nil
val bad : Nat := Render.render (mkList true_)
''');
      final use = source.indexOf('Render.render');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'Bool')
              .having((e) => e.span.start, 'span start', use),
        ),
      );
    });

    test('a tactic alternative with a pending obligation reports it', () {
      final source = _program('''
typeclass Tag[A: Type] {
  fun tag(): Nat;
}
impl Tag[Nat] {
  fun tag(): Nat := succ zero;
}
val bad : Nat := by { exact Tag.tag }
''');
      final use = source.indexOf('Tag.tag');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<UnsolvedTypeclassObligation>()
              .having((e) => e.className, 'className', 'Tag')
              .having((e) => e.targetType, 'targetType', '_')
              .having((e) => e.unsolvedMetaIds, 'unsolvedMetaIds', isNotEmpty)
              .having((e) => e.span.start, 'span start', use),
        ),
      );
    });

    test('a failed tactic alternative rolls back and a later one succeeds', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Tag[A: Type] {
  fun tag(): Nat;
}
impl Tag[Nat] {
  fun tag(): Nat := succ zero;
}
val ok : Nat := by { exact Tag.tag | exact zero }
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'ok')), 'zero');
      final binding = env.bindings.firstWhere((b) => b.name == 'ok');
      expect(firstMetaIdIn(binding.term), isNull);
    });
  });

  group('commutative constructors', () {
    const eqData = '''
data Eq[A: Type]: A -> A -> Prop {
  refl: (x: A) -> Eq A x x;
}
''';

    const classes = '''
typeclass AddMonoid[A: Type] {
  fun add(x: A, y: A): A;
}
typeclass AddGroup[A: Type]: AddMonoid A {
  fun negate(x: A): A;
}
typeclass AddCommGroup[A: Type]: AddGroup A {
  fun addComm(x: A, y: A): Eq A (add x y) (add y x);
}
typeclass Ring[A: Type]: AddGroup A {
  fun multiply(x: A, y: A): A;
}
typeclass CommRing[A: Type]: Ring A {
  fun addComm(x: A, y: A): Eq A (add x y) (add y x);
  fun multiplyComm(x: A, y: A): Eq A (x * y) (y * x);
}
''';

    test('the commutative constructors take the parent and the laws', () {
      // Both constructors embed their superclass dictionary as the first
      // field. `AddCommGroup` takes `addComm`; `CommRing` takes `addComm`
      // and then `multiplyComm`. A constant-zero `AddMonoid Nat` reduces
      // each law to `Eq Nat zero zero`.
      final env = checkProgram(
        pp('''
$_prelude
$eqData
$classes
impl AddMonoid[Nat] {
  fun add(x: Nat, y: Nat): Nat := zero;
}
val group : AddCommGroup Nat :=
  mkAddCommGroup
    (mkAddGroup (mkAddMonoid ((y: Nat) => (z: Nat) => zero)) ((y: Nat) => y))
    ((y: Nat) => (z: Nat) => refl zero)
val ring : CommRing Nat :=
  mkCommRing
    (mkRing
      (mkAddGroup (mkAddMonoid ((y: Nat) => (z: Nat) => zero)) ((y: Nat) => y))
      ((y: Nat) => (z: Nat) => zero))
    ((y: Nat) => (z: Nat) => refl zero)
    ((y: Nat) => (z: Nat) => refl zero)
'''),
      );

      expect(_ctorName(_evalBinding(env, 'group')), 'mkAddCommGroup');
      expect(_ctorName(_evalBinding(env, 'ring')), 'mkCommRing');
    });
  });
}
