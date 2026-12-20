/// Completed typeclass surface: superclasses, multi-parameter classes, and
/// local dictionaries.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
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
