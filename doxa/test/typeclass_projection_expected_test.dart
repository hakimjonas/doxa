/// Expected-type class projections: projections with no explicit method
/// binders after the class parameters check against a known result type,
/// solve the class parameters from it, then resolve the dictionary.
library;

import 'package:doxa/src/check.dart' show TypeMismatch;
import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/meta.dart' show firstMetaIdIn;
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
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
data Eq[A: Type]: A -> A -> Prop {
  refl: (x: A) -> Eq A x x;
}
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
data Bool: Type { true_: Bool; false_: Bool; }
data Int: Type { pos: Nat -> Int; neg: Nat -> Int; }
data List[A: Type]: Type { nil: List A; cons: A -> List A -> List A; }
data Prod[A: Type, B: Type]: Type { mkProd: A -> B -> Prod A B; }
''';

Value _evalBinding(TopEnv env, String name) {
  final binding = env.bindings.firstWhere((b) => b.name == name);
  return eval(binding.term, env.toCtx().env);
}

String _ctorName(Value value) {
  expect(value, isA<VConstr>());
  return (value as VConstr).ctorName;
}

String _program(String body) => '$_prelude\n$body';

void main() {
  group('expected-type projection check positions', () {
    test('qualified projections check and reduce in every check position', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Monoid[A: Type] {
  fun multiply(x: A, y: A): A;
  fun one(): A;
}
typeclass AddMonoid[A: Type] {
  fun add(x: A, y: A): A;
  fun addZero(): A;
}
typeclass Ring[A: Type] {
  fun multiply(x: A, y: A): A;
  fun one(): A;
}
impl Monoid[Nat] {
  fun multiply(x: Nat, y: Nat): Nat := zero;
  fun one(): Nat := succ zero;
}
impl [A: Type] AddMonoid[List A] {
  fun add(x: List A, y: List A): List A := nil;
  fun addZero(): List A := nil;
}
impl Ring[Int] {
  fun multiply(x: Int, y: Int): Int := x;
  fun one(): Int := pos (succ zero);
}
val directOne: Nat := Monoid.one
fun needNat(x: Nat): Nat := x
val argOne: Nat := needNat Monoid.one
val lambdaOne: (x: Nat) -> Nat := (x: Nat) => Monoid.one
val lambdaApplied: Nat := lambdaOne zero
val eqOne: Eq Nat Monoid.one (succ zero) := refl (succ zero)
val blockOne: Nat := {
  val marker: Nat := succ zero;
  Monoid.one
}
val listZero: List Nat := AddMonoid.addZero
val listEq: Eq (List Nat) AddMonoid.addZero nil := refl nil
val intOne: Int := Ring.one
val intEq: Eq Int Ring.one (pos (succ zero)) := refl (pos (succ zero))
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'directOne')), 'succ');
      expect(_ctorName(_evalBinding(env, 'argOne')), 'succ');
      expect(_ctorName(_evalBinding(env, 'lambdaApplied')), 'succ');
      expect(_ctorName(_evalBinding(env, 'eqOne')), 'refl');
      expect(_ctorName(_evalBinding(env, 'blockOne')), 'succ');
      expect(_ctorName(_evalBinding(env, 'listZero')), 'nil');
      expect(_ctorName(_evalBinding(env, 'listEq')), 'refl');
      final intOne = _evalBinding(env, 'intOne');
      expect(_ctorName(intOne), 'pos');
      expect(_ctorName((intOne as VConstr).args.single), 'succ');
      expect(_ctorName(_evalBinding(env, 'intEq')), 'refl');
    });
  });

  group('bare and local projection resolution', () {
    test('a unique declaring class resolves a bare method name', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Only[A: Type] {
  fun only(): A;
}
impl Only[Nat] {
  fun only(): Nat := succ zero;
}
val bareOnly: Nat := only
val qualifiedOnly: Nat := Only.only
val eqOnly: Eq Nat only (succ zero) := refl (succ zero)
fun constrainedOnly[A: Only](x: A): A := only
val constrainedNat: Nat := constrainedOnly Nat zero
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'bareOnly')), 'succ');
      expect(_ctorName(_evalBinding(env, 'qualifiedOnly')), 'succ');
      expect(_ctorName(_evalBinding(env, 'eqOnly')), 'refl');
      expect(_ctorName(_evalBinding(env, 'constrainedNat')), 'succ');
    });

    test('a constrained parameter or block dictionary supplies the local '
        'dictionary', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Monoid[A: Type] {
  fun multiply(x: A, y: A): A;
  fun one(): A;
}
impl Monoid[Nat] {
  fun multiply(x: Nat, y: Nat): Nat := zero;
  fun one(): Nat := succ zero;
}
fun constrainedOne[A: Monoid](x: A): A := one
fun constrainedQualified[A: Monoid](x: A): A := Monoid.one
val constrainedNat: Nat := constrainedOne Nat zero
val constrainedQualifiedNat: Nat := constrainedQualified Nat zero
fun localBare(x: Nat): Nat := {
  val d: Monoid Nat := mkMonoid ((a: Nat) => (b: Nat) => a) zero;
  one
}
fun localQualified(x: Nat): Nat := {
  val d: Monoid Nat := mkMonoid ((a: Nat) => (b: Nat) => a) zero;
  Monoid.one
}
val localBareNat: Nat := localBare zero
val localQualifiedNat: Nat := localQualified zero
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'constrainedNat')), 'succ');
      expect(_ctorName(_evalBinding(env, 'constrainedQualifiedNat')), 'succ');
      expect(_ctorName(_evalBinding(env, 'localBareNat')), 'zero');
      expect(_ctorName(_evalBinding(env, 'localQualifiedNat')), 'zero');
    });

    test('an ambiguous bare method name stays AmbiguousClassMethod', () {
      final source = _program('''
typeclass Monoid[A: Type] {
  fun one(): A;
}
typeclass Ring[A: Type] {
  fun one(): A;
}
val bad: Nat := one
''');
      final at = source.indexOf('one', source.indexOf('val bad: Nat := '));
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<AmbiguousClassMethod>()
              .having((e) => e.methodName, 'methodName', 'one')
              .having(
                (e) => e.candidates,
                'candidates',
                containsAll(<String>['Monoid.one', 'Ring.one']),
              )
              .having((e) => e.span, 'span', DoxaSpan(at, at + 'one'.length)),
        ),
      );
    });
  });

  group('superclass projections', () {
    test('a parent projection resolves directly and through a subclass', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Base[A: Type] {
  fun baseOne(): A;
}
typeclass Child[A: Type]: Base[A] {
  fun childOne(): A;
}
impl Base[Nat] {
  fun baseOne(): Nat := zero;
}
impl Child[Nat] {
  fun childOne(): Nat := succ zero;
}
val baseQualified: Nat := Base.baseOne
val childBaseQualified: Nat := Child.baseOne
val localChildBase: Nat := {
  val d: Child Nat := _impl_Child_Nat;
  Base.baseOne
}
fun parentViaChild[A: Child](x: A): A := Base.baseOne
val viaConstrainedChild: Nat := parentViaChild Nat zero
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'baseQualified')), 'zero');
      expect(_ctorName(_evalBinding(env, 'childBaseQualified')), 'zero');
      expect(_ctorName(_evalBinding(env, 'localChildBase')), 'zero');
      expect(_ctorName(_evalBinding(env, 'viaConstrainedChild')), 'zero');
    });

    test(
      'a derived parent instance is found from a local child dictionary',
      () {
        final env = checkProgram(
          pp(
            _program('''
typeclass Base[A: Type] {
  fun baseOne(): A;
}
typeclass Child[A: Type]: Base[A] {
  fun childOne(): A;
}
fun viaLocalChild(x: Nat): Nat := {
  val d: Child Nat := mkChild (mkBase zero) (succ zero);
  Base.baseOne
}
val derivedParent: Nat := viaLocalChild zero
'''),
          ),
        );

        expect(_ctorName(_evalBinding(env, 'derivedParent')), 'zero');
        final binding = env.bindings.firstWhere(
          (b) => b.name == 'viaLocalChild',
        );
        expect(binding.term.toString(), contains('_super'));
      },
    );
  });

  group('multi-parameter classes and result shapes', () {
    test('a two-parameter class solves both parameters from the result', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Bi[A: Type, B: Type] {
  fun pair(): Prod A B;
}
impl Bi[Nat, Bool] {
  fun pair(): Prod Nat Bool := mkProd zero true_;
}
val qualifiedPair: Prod Nat Bool := Bi.pair
val barePair: Prod Nat Bool := pair
val pairEq: Eq (Prod Nat Bool) Bi.pair (mkProd zero true_) :=
  refl (mkProd zero true_)
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'qualifiedPair')), 'mkProd');
      expect(_ctorName(_evalBinding(env, 'barePair')), 'mkProd');
      expect(_ctorName(_evalBinding(env, 'pairEq')), 'refl');
    });

    test(
      'an undetermined second parameter reports UnsolvedTypeclassObligation',
      () {
        final source = _program('''
typeclass Bi[A: Type, B: Type] {
  fun fst(): A;
}
impl Bi[Nat, Bool] {
  fun fst(): Nat := zero;
}
val bad: Nat := Bi.fst
''');
        final use = source.indexOf('Bi.fst');
        expect(
          () => checkProgram(pp(source)),
          throwsA(
            isA<UnsolvedTypeclassObligation>()
                .having((e) => e.className, 'className', 'Bi')
                .having((e) => e.targetType, 'targetType', 'Bi Nat _')
                .having((e) => e.unsolvedMetaIds, 'unsolvedMetaIds', isNotEmpty)
                .having((e) => e.span.start, 'span start', use),
          ),
        );
      },
    );

    test('a result independent of the class parameter reports '
        'UnsolvedTypeclassObligation', () {
      final source = _program('''
typeclass Tag[A: Type] {
  fun tag(): Nat;
}
impl Tag[Nat] {
  fun tag(): Nat := succ zero;
}
val bad: Nat := Tag.tag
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

    test('a local dictionary still resolves an undetermined parameter', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Tag[A: Type] {
  fun tag(): Nat;
}
impl Tag[Nat] {
  fun tag(): Nat := succ zero;
}
fun localTag[A: Tag](x: A): Nat := {
  val d: Tag A := mkTag zero;
  Tag.tag
}
val localResult: Nat := localTag Nat zero
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'localResult')), 'zero');
    });

    test('a Pi-returning method keeps the surface method-binder reading', () {
      // The parser folds `fun id(): A -> A` into a method type whose leading
      // Pi is read as an explicit method binder, so the projection has an
      // explicit argument and the expected-type rule does not apply.
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass Endo[A: Type] {
  fun id(): A -> A;
}
impl Endo[Nat] {
  fun id(): Nat -> Nat := (x: Nat) => x;
}
val bad: Nat -> Nat := Endo.id
'''),
          ),
        ),
        throwsA(isA<TypeMismatch>()),
      );
    });

    test('a concrete function type class parameter is not an unsolved '
        'meta', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass F[A: Type] {
  fun f(): A;
}
val fnValue: Nat -> Nat := {
  val d: F[Nat -> Nat] := mkF ((x: Nat) => x);
  F.f
}
val applied: Nat := fnValue zero
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'applied')), 'zero');
    });
  });

  group('failure diagnostics and preserved forms', () {
    test('a structured unsolved class parameter reports '
        'UnsolvedTypeclassObligation', () {
      final source = _program('''
typeclass C[A: Type] {
  fun get(): A;
}
impl [A: Type] C[List A] {
  fun get(): List A := nil;
}
fun take{A: Type}(x: List A): Nat := zero
val bad := take C.get
''');
      final use = source.indexOf('C.get');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<UnsolvedTypeclassObligation>()
              .having((e) => e.className, 'className', 'C')
              .having((e) => e.targetType, 'targetType', 'List _')
              .having((e) => e.unsolvedMetaIds, 'unsolvedMetaIds', isNotEmpty)
              .having((e) => e.span.start, 'span start', use),
        ),
      );
    });

    test('a later argument resolves a structured unsolved parameter', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass C[A: Type] {
  fun get(): A;
}
impl [A: Type] C[List A] {
  fun get(): List A := nil;
}
fun take2{A: Type}(x: List A, y: A): Nat := zero
val both := take2 C.get zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'both')), 'zero');
      final binding = env.bindings.firstWhere((b) => b.name == 'both');
      expect(firstMetaIdIn(binding.term), isNull);
    });

    test('an unannotated projection reference keeps its implicit Pi type', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Monoid[A: Type] {
  fun one(): A;
}
val ref := Monoid.one
'''),
        ),
      );

      final binding = env.bindings.firstWhere((b) => b.name == 'ref');
      expect(binding.term, const TTop('Monoid.one'));
      final pA = binding.type as TPi;
      expect(pA.icit, Icit.implicit);
      final pInst = pA.codomain as TPi;
      expect(pInst.icit, Icit.implicit);
      expect(pInst.domain, isA<TData>());
      expect((pInst.domain as TData).name, 'Monoid');
    });

    test('a missing instance names the concrete target at the projection '
        'span', () {
      final source = _program('''
data Color: Type { red: Color; blue: Color; }
typeclass Monoid[A: Type] {
  fun multiply(x: A, y: A): A;
  fun one(): A;
}
val bad: Color := Monoid.one
''');
      final use = source.indexOf('Monoid.one');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Monoid')
              .having((e) => e.targetType, 'targetType', 'Color')
              .having((e) => e.span.start, 'span start', use),
        ),
      );
    });

    test(
      'a meta-typed argument position fails on the unresolved meta comparison',
      () {
        final source = _program('''
typeclass Monoid[A: Type] {
  fun multiply(x: A, y: A): A;
  fun one(): A;
}
impl Monoid[Nat] {
  fun multiply(x: Nat, y: Nat): Nat := zero;
  fun one(): Nat := zero;
}
fun pick{A: Type, B: Type}(x: A, y: B): A := x
val bad := pick Monoid.one zero
''');
        final use = source.indexOf('Monoid.one');
        expect(
          () => checkProgram(pp(source)),
          throwsA(
            isA<TypeMismatch>().having((e) => e.span?.start, 'span start', use),
          ),
        );
      },
    );

    test('an annotated meta-typed argument reaches the boundary with '
        'UnsolvedTypeclassObligation', () {
      final source = _program('''
typeclass Tag[A: Type] {
  fun tag(): Nat;
}
impl Tag[Nat] {
  fun tag(): Nat := succ zero;
}
fun pick{A: Type, B: Type}(x: Nat, y: B): Nat := x
val bad: Nat := pick Tag.tag zero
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

    test('an explicit-argument projection as a value keeps its mismatch', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass Monoid[A: Type] {
  fun multiply(x: A, y: A): A;
  fun one(): A;
}
impl Monoid[Nat] {
  fun multiply(x: Nat, y: Nat): Nat := zero;
  fun one(): Nat := zero;
}
val f: Nat -> Nat -> Nat := Monoid.multiply
'''),
          ),
        ),
        throwsA(isA<TypeMismatch>()),
      );
    });

    test('a nested projection fails on the unresolved meta comparison', () {
      final source = _program('''
typeclass Monoid[A: Type] {
  fun multiply(x: A, y: A): A;
  fun one(): A;
}
impl Monoid[Nat] {
  fun multiply(x: Nat, y: Nat): Nat := zero;
  fun one(): Nat := zero;
}
val nested: Nat := Monoid.multiply Monoid.one zero
''');
      final use = source.lastIndexOf('Monoid.one');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<TypeMismatch>().having((e) => e.span?.start, 'span start', use),
        ),
      );
    });

    test('a nested projection that reaches the boundary reports '
        'UnsolvedTypeclassObligation', () {
      final source = _program('''
typeclass Monoid[A: Type] {
  fun multiply(x: A, y: A): A;
}
impl Monoid[Nat] {
  fun multiply(x: Nat, y: Nat): Nat := zero;
}
typeclass Tag[A: Type] {
  fun tag(): Nat;
}
impl Tag[Nat] {
  fun tag(): Nat := succ zero;
}
val pending: Nat := Monoid.multiply zero Tag.tag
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
  });
}
