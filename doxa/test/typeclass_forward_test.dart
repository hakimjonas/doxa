/// Dependency-order typeclass resolution: forward parent classes, forward
/// impl classes and parent instances, and their diagnostics.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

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
  group('forward typeclass parents', () {
    test('a parent class declared later resolves', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Child[A: Type]: Parent[A] {
  fun child(x: A): Bool;
}
typeclass Parent[A: Type] {
  fun parent(x: A): Bool;
}
impl Parent[Nat] {
  fun parent(x: Nat): Bool := true_;
}
impl Child[Nat] {
  fun child(x: Nat): Bool := true_;
}
fun parentViaChild[A: Child](x: A): Bool := parent x
val result : Bool := parentViaChild Nat zero
'''),
        ),
      );
      expect(env.classRegistry['Child']!.superclassName, 'Parent');
      expect(_ctorName(_evalBinding(env, 'result')), 'true_');
    });

    test('multiple parents declared later keep declaration order', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Both[A: Type]: Left[A] & Right[A] {
  fun both(x: A): Bool;
}
typeclass Left[A: Type] {
  fun left(x: A): Bool;
}
typeclass Right[A: Type] {
  fun right(x: A): Bool;
}
impl Left[Nat] {
  fun left(x: Nat): Bool := true_;
}
impl Right[Nat] {
  fun right(x: Nat): Bool := false_;
}
impl Both[Nat] {
  fun both(x: Nat): Bool := true_;
}
val leftResult : Bool := left zero
val rightResult : Bool := right zero
'''),
        ),
      );
      final both = env.classRegistry['Both']!;
      expect(both.superclasses.map((s) => s.className).toList(), [
        'Left',
        'Right',
      ]);
      expect(_ctorName(_evalBinding(env, 'leftResult')), 'true_');
      expect(_ctorName(_evalBinding(env, 'rightResult')), 'false_');
      final term =
          env.bindings
              .firstWhere((b) => b.name == '_impl_Both_Nat')
              .term
              .toString();
      final leftIndex = term.indexOf('_impl_Left_Nat');
      final rightIndex = term.indexOf('_impl_Right_Nat');
      expect(leftIndex, greaterThanOrEqualTo(0));
      expect(rightIndex, greaterThan(leftIndex));
    });

    test('a multi-level forward parent chain resolves', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Top[A: Type]: Middle[A] {
  fun top(x: A): Bool;
}
typeclass Middle[A: Type]: Bottom[A] {
  fun middle(x: A): Bool;
}
typeclass Bottom[A: Type] {
  fun bottom(x: A): Bool;
}
impl Bottom[Nat] {
  fun bottom(x: Nat): Bool := true_;
}
impl Middle[Nat] {
  fun middle(x: Nat): Bool := true_;
}
impl Top[Nat] {
  fun top(x: Nat): Bool := true_;
}
val result : Bool := bottom zero
'''),
        ),
      );
      expect(env.classRegistry['Top']!.superclassName, 'Middle');
      expect(env.classRegistry['Middle']!.superclassName, 'Bottom');
      expect(_ctorName(_evalBinding(env, 'result')), 'true_');
    });

    test('a parent-dependent default resolves through a later parent', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Child[A: Type]: Parent[A] {
  fun child(x: A): Bool := parent x;
}
typeclass Parent[A: Type] {
  fun parent(x: A): Bool;
}
impl Child[Nat] {
  fun child(x: Nat): Bool := parent x;
}
impl Parent[Nat] {
  fun parent(x: Nat): Bool := true_;
}
val result : Bool := child zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'result')), 'true_');
    });
  });

  group('forward impl class and parent instances', () {
    test('an impl before its class resolves', () {
      final env = checkProgram(
        pp(
          _program('''
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := true_;
}
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
val result : Bool := equals zero zero
'''),
        ),
      );
      expect(env.classRegistry['Eqb']!.instances, hasLength(1));
      expect(_ctorName(_evalBinding(env, 'result')), 'true_');
    });

    test('a single parent instance declared later resolves', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}
impl Ord[Nat] {
  fun cmp(x: Nat, y: Nat): Bool := true_;
}
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := true_;
}
val result : Bool := equals zero zero
'''),
        ),
      );
      final ordTerm =
          env.bindings
              .firstWhere((b) => b.name == '_impl_Ord_Nat')
              .term
              .toString();
      expect(ordTerm, contains('_impl_Eqb_Nat'));
      expect(_ctorName(_evalBinding(env, 'result')), 'true_');
    });

    test('multiple parent instances declared later resolve in order', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Left[A: Type] {
  fun left(x: A): Bool;
}
typeclass Right[A: Type] {
  fun right(x: A): Bool;
}
typeclass Both[A: Type]: Left[A] & Right[A] {
  fun both(x: A): Bool;
}
impl Both[Nat] {
  fun both(x: Nat): Bool := true_;
}
impl Left[Nat] {
  fun left(x: Nat): Bool := true_;
}
impl Right[Nat] {
  fun right(x: Nat): Bool := false_;
}
val leftResult : Bool := left zero
val rightResult : Bool := right zero
'''),
        ),
      );
      final term =
          env.bindings
              .firstWhere((b) => b.name == '_impl_Both_Nat')
              .term
              .toString();
      final leftIndex = term.indexOf('_impl_Left_Nat');
      final rightIndex = term.indexOf('_impl_Right_Nat');
      expect(leftIndex, greaterThanOrEqualTo(0));
      expect(rightIndex, greaterThan(leftIndex));
      expect(_ctorName(_evalBinding(env, 'leftResult')), 'true_');
      expect(_ctorName(_evalBinding(env, 'rightResult')), 'false_');
    });

    test('a parameterised parent instance declared later resolves', () {
      final env = checkProgram(
        pp(
          _program('''
data List[A: Type] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}
impl[A: Type] Ord[List A] {
  fun cmp(x: List A, y: List A): Bool := true_;
}
impl[A: Type] Eqb[List A] {
  fun equals(x: List A, y: List A): Bool := true_;
}
val xs : List Nat := nil;
val result : Bool := equals xs xs
'''),
        ),
      );
      final ordTerm =
          env.bindings
              .firstWhere((b) => b.name == '_impl_Ord_List')
              .term
              .toString();
      expect(ordTerm, contains('_impl_Eqb_List'));
      expect(_ctorName(_evalBinding(env, 'result')), 'true_');
    });

    test('a later subclass provider resolves with a later parent instance', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Parent[A: Type] {
  fun parent(x: A): Bool;
}
typeclass Sibling[A: Type]: Parent[A] {
  fun sibling(x: A): Bool;
}
typeclass Child[A: Type]: Parent[A] {
  fun child(x: A): Bool;
}
impl Child[Nat] {
  fun child(x: Nat): Bool := true_;
}
impl Sibling[Nat] {
  fun sibling(x: Nat): Bool := true_;
}
impl Parent[Nat] {
  fun parent(x: Nat): Bool := true_;
}
val result : Bool := parent zero
'''),
        ),
      );
      expect(env.classRegistry['Sibling']!.instances, hasLength(1));
      expect(env.classRegistry['Child']!.instances, hasLength(1));
      expect(_ctorName(_evalBinding(env, 'result')), 'true_');
    });

    test('use after both forward declarations reduces', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}
impl Ord[Nat] {
  fun cmp(x: Nat, y: Nat): Bool := true_;
}
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := true_;
}
fun both[A: Ord](x: A, y: A): Bool := equals x y
val result : Bool := both Nat zero zero
'''),
        ),
      );
      expect(_ctorName(_evalBinding(env, 'result')), 'true_');
    });

    test('forward declarations stay in source order in the final env', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Child[A: Type]: Parent[A] {
  fun child(x: A): Bool;
}
typeclass Parent[A: Type] {
  fun parent(x: A): Bool;
}
impl Parent[Nat] {
  fun parent(x: Nat): Bool := true_;
}
impl Child[Nat] {
  fun child(x: Nat): Bool := true_;
}
'''),
        ),
      );
      final names = env.bindings.map((b) => b.name).toList();
      final childClass = names.indexOf('Child.rec');
      final parentClass = names.indexOf('Parent.rec');
      expect(childClass, greaterThanOrEqualTo(0));
      expect(parentClass, greaterThan(childClass));
      final dataNames = env.dataDecls.map((d) => d.name).toList();
      expect(dataNames.indexOf('Child'), lessThan(dataNames.indexOf('Parent')));
    });
  });

  group('forward resolution diagnostics', () {
    test(
      'a superclass cycle reports TypeclassUnsupported at the closing ref',
      () {
        const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
typeclass A[A: Type]: B[A] { fun a(x: A): Nat; }
typeclass B[A: Type]: A[A] { fun b(x: A): Nat; }
''';
        final closingStart = source.indexOf(
          'A[A]',
          source.indexOf('typeclass B'),
        );
        expect(
          () => checkProgram(pp(source)),
          throwsA(
            isA<TypeclassUnsupported>()
                .having(
                  (e) => e.reason,
                  'reason',
                  contains('superclass cycle: A -> B -> A'),
                )
                .having((e) => e.span.start, 'span.start', closingStart),
          ),
        );
      },
    );

    test(
      'an unknown parent still reports UnknownTypeclass at its reference',
      () {
        const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
typeclass Child[A: Type]: Missing[A] {
  fun child(x: A): Nat;
}
''';
        final parentStart = source.indexOf('Missing');
        expect(
          () => checkProgram(pp(source)),
          throwsA(
            isA<UnknownTypeclass>()
                .having((e) => e.className, 'className', 'Missing')
                .having((e) => e.span.start, 'span.start', parentStart),
          ),
        );
      },
    );

    test('a permanently missing parent instance reports NoInstanceFound', () {
      const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}
impl Ord[Nat] {
  fun cmp(x: Nat, y: Nat): Bool := true_;
}
''';
      final classRefStart = source.indexOf('Ord[Nat]', source.indexOf('impl'));
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'Nat')
              .having((e) => e.span.start, 'span.start', classRefStart),
        ),
      );
    });

    test('an unknown impl class still reports UnknownTypeclass', () {
      const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
impl Missing[Nat] {
  fun method(x: Nat): Nat := x;
}
''';
      final classStart = source.indexOf('Missing');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<UnknownTypeclass>()
              .having((e) => e.className, 'className', 'Missing')
              .having((e) => e.span.start, 'span.start', classStart),
        ),
      );
    });

    test('an intervening declaration cannot see a pending class', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass Child[A: Type]: Parent[A] {
  fun child(x: A): Bool;
}
val bad : Bool := child zero
typeclass Parent[A: Type] {
  fun parent(x: A): Bool;
}
impl Parent[Nat] {
  fun parent(x: Nat): Bool := true_;
}
impl Child[Nat] {
  fun child(x: Nat): Bool := true_;
}
'''),
          ),
        ),
        throwsA(isA<UnresolvedName>().having((e) => e.name, 'name', 'child')),
      );
    });

    test('an intervening declaration cannot see a pending instance', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}
impl Ord[Nat] {
  fun cmp(x: Nat, y: Nat): Bool := true_;
}
val bad : Bool := equals zero zero
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := true_;
}
'''),
          ),
        ),
        throwsA(
          isA<NoInstanceFound>().having((e) => e.className, 'className', 'Eqb'),
        ),
      );
    });

    test('a dependent class before a cycle reports only the cycle error', () {
      const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
typeclass C[A: Type]: A[A] { fun c(x: A): Nat; }
typeclass A[A: Type]: B[A] { fun a(x: A): Nat; }
typeclass B[A: Type]: A[A] { fun b(x: A): Nat; }
''';
      final closing = source.indexOf('A[A]', source.indexOf('typeclass B'));
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<TypeclassUnsupported>()
              .having(
                (e) => e.reason,
                'reason',
                'superclass cycle: A -> B -> A',
              )
              .having((e) => e.span.start, 'span.start', closing),
        ),
      );
    });

    test('a dependent class after a cycle reports only the cycle error', () {
      const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
typeclass A[A: Type]: B[A] { fun a(x: A): Nat; }
typeclass B[A: Type]: A[A] { fun b(x: A): Nat; }
typeclass C[A: Type]: A[A] { fun c(x: A): Nat; }
''';
      final closing = source.indexOf('A[A]', source.indexOf('typeclass B'));
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<TypeclassUnsupported>()
              .having(
                (e) => e.reason,
                'reason',
                'superclass cycle: A -> B -> A',
              )
              .having((e) => e.span.start, 'span.start', closing),
        ),
      );
    });

    test('an impl depending on a cycle class reports only the cycle error', () {
      const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
typeclass A[A: Type]: B[A] { fun a(x: A): Nat; }
typeclass B[A: Type]: A[A] { fun b(x: A): Nat; }
impl A[Nat] { fun a(x: Nat): Nat := zero; }
''';
      final closing = source.indexOf('A[A]', source.indexOf('typeclass B'));
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<TypeclassUnsupported>()
              .having(
                (e) => e.reason,
                'reason',
                'superclass cycle: A -> B -> A',
              )
              .having((e) => e.span.start, 'span.start', closing),
        ),
      );
    });

    test('a later more-specific parent instance resolves an overlap', () {
      final env = checkProgram(
        pp(
          _program('''
data Pair[A: Type, B: Type] : Type {
  pair : A -> B -> Pair A B;
}
typeclass P[A: Type] {
  fun p(x: A): Bool;
}
impl[A: Type] P[Pair Nat A] {
  fun p(x: Pair Nat A): Bool := true_;
}
impl[B: Type] P[Pair B Bool] {
  fun p(x: Pair B Bool): Bool := false_;
}
typeclass C[A: Type]: P[A] {
  fun c(x: A): Bool;
}
impl C[Pair Nat Bool] {
  fun c(x: Pair Nat Bool): Bool := true_;
}
impl P[Pair Nat Bool] {
  fun p(x: Pair Nat Bool): Bool := true_;
}
val result : Bool := p (pair zero zero)
'''),
        ),
      );
      expect(env.classRegistry['C']!.instances, hasLength(1));
      expect(_ctorName(_evalBinding(env, 'result')), 'true_');
    });

    test(
      'an overlap with no later fixing instance keeps its original error',
      () {
        const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
data Pair[A: Type, B: Type] : Type { pair : A -> B -> Pair A B; }
typeclass P[A: Type] { fun p(x: A): Bool; }
impl[A: Type] P[Pair Nat A] { fun p(x: Pair Nat A): Bool := true_; }
impl[B: Type] P[Pair B Bool] { fun p(x: Pair B Bool): Bool := false_; }
typeclass C[A: Type]: P[A] { fun c(x: A): Bool; }
impl C[Pair Nat Bool] { fun c(x: Pair Nat Bool): Bool := true_; }
impl P[Bool] { fun p(x: Bool): Bool := true_; }
''';
        final spanStart = source.indexOf('C[Pair', source.indexOf('impl C'));
        expect(
          () => checkProgram(pp(source)),
          throwsA(
            isA<OverlappingInstances>()
                .having((e) => e.className, 'className', 'P')
                .having((e) => e.span.start, 'span.start', spanStart),
          ),
        );
      },
    );

    test('a later direct parent instance resolves an initial search cycle', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass P[A: Type] {
  fun p(x: A): Bool;
}
impl[A: P] P[A] {
  fun p(x: A): Bool := true_;
}
typeclass C[A: Type]: P[A] {
  fun c(x: A): Bool;
}
impl C[Nat] {
  fun c(x: Nat): Bool := true_;
}
impl P[Nat] {
  fun p(x: Nat): Bool := true_;
}
val result : Bool := p zero
'''),
        ),
      );
      expect(env.classRegistry['C']!.instances, hasLength(1));
      expect(_ctorName(_evalBinding(env, 'result')), 'true_');
    });

    test('a search cycle with no later fixing instance keeps its error', () {
      const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass P[A: Type] { fun p(x: A): Bool; }
impl[A: P] P[A] { fun p(x: A): Bool := true_; }
typeclass C[A: Type]: P[A] { fun c(x: A): Bool; }
impl C[Nat] { fun c(x: Nat): Bool := true_; }
impl P[Bool] { fun p(x: Bool): Bool := true_; }
''';
      final spanStart = source.indexOf('C[Nat]', source.indexOf('impl C'));
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<InstanceSearchCycle>()
              .having((e) => e.className, 'className', 'P')
              .having((e) => e.targetType, 'targetType', 'Nat')
              .having((e) => e.span.start, 'span.start', spanStart),
        ),
      );
    });

    test('a later direct parent instance resolves a depth failure', () {
      final env = checkProgram(
        pp(
          _program('''
data Box[A: Type] : Type { box : A -> Box A; }
typeclass P[A: Type] {
  fun p(x: A): Bool;
}
impl[A: P] P[Box A] {
  fun p(x: Box A): Bool := true_;
}
typeclass C[A: Type]: P[A] {
  fun c(x: A): Bool;
}
impl C[Box (Box Nat)] {
  fun c(x: Box (Box Nat)): Bool := true_;
}
impl P[Box (Box Nat)] {
  fun p(x: Box (Box Nat)): Bool := true_;
}
'''),
        ),
        instanceSearchBackstop: 1,
      );
      expect(env.classRegistry['C']!.instances, hasLength(1));
    });

    test('a depth failure with no later fixing instance keeps its error', () {
      const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
data Box[A: Type] : Type { box : A -> Box A; }
typeclass P[A: Type] { fun p(x: A): Bool; }
impl[A: P] P[Box A] { fun p(x: Box A): Bool := true_; }
typeclass C[A: Type]: P[A] { fun c(x: A): Bool; }
impl C[Box (Box Nat)] { fun c(x: Box (Box Nat)): Bool := true_; }
impl P[Bool] { fun p(x: Bool): Bool := true_; }
''';
      final spanStart = source.indexOf('C[Box', source.indexOf('impl C'));
      expect(
        () => checkProgram(pp(source), instanceSearchBackstop: 1),
        throwsA(
          isA<InstanceSearchDepthExceeded>()
              .having((e) => e.className, 'className', 'P')
              .having((e) => e.depth, 'depth', 1)
              .having((e) => e.span.start, 'span.start', spanStart),
        ),
      );
    });

    test(
      'a missing parent after deferral keeps its original error and span',
      () {
        const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Eqb[A: Type] { fun equals(x: A, y: A): Bool; }
typeclass Ord[A: Type]: Eqb[A] { fun cmp(x: A, y: A): Bool; }
impl Ord[Nat] { fun cmp(x: Nat, y: Nat): Bool := true_; }
impl Eqb[Bool] { fun equals(x: Bool, y: Bool): Bool := true_; }
''';
        final spanStart = source.indexOf(
          'Ord[Nat]',
          source.indexOf('impl Ord'),
        );
        expect(
          () => checkProgram(pp(source)),
          throwsA(
            isA<NoInstanceFound>()
                .having((e) => e.className, 'className', 'Eqb')
                .having((e) => e.targetType, 'targetType', 'Nat')
                .having((e) => e.span.start, 'span.start', spanStart),
          ),
        );
      },
    );
  });
}
