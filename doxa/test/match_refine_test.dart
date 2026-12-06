/// Kernel match refinement: hypotheses and Pi-returning expected types.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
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
data Eq[A: Type]: A -> A -> Prop {
  refl: (x: A) -> Eq A x x;
}
''';

void main() {
  group('kernel match refinement', () {
    test('a local hypothesis is refined with the scrutinee', () {
      final env = checkProgram(
        pp('''
$_prelude
fun f(m: Nat, h: Eq Nat m m): Eq Nat m m := match m returning (Eq Nat m m) {
  case zero => h
  case succ k => h
}
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('f'));
    });

    test('a Pi-returning arm body is refined with the scrutinee', () {
      final env = checkProgram(
        pp('''
$_prelude
fun f(m: Nat): (h: Eq Nat m m) -> Eq Nat m m :=
  match m returning ((h: Eq Nat m m) -> Eq Nat m m) {
    case zero => (h: Eq Nat zero zero) => h
    case succ k => (h: Eq Nat (succ k) (succ k)) => h
  }
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('f'));
    });

    test('a Pi-typed hypothesis is refined with the scrutinee', () {
      final env = checkProgram(
        pp('''
$_prelude
fun f(m: Nat, h: (x: Nat) -> Eq Nat m x): (x: Nat) -> Eq Nat m x :=
  match m returning ((x: Nat) -> Eq Nat m x) {
    case zero => (x: Nat) => h x
    case succ k => (x: Nat) => h x
  }
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('f'));
    });

    test('a nested-Pi hypothesis is refined with the scrutinee', () {
      final env = checkProgram(
        pp('''
$_prelude
fun f(m: Nat, h: (x: Nat) -> (y: Nat) -> Eq Nat m y): (x: Nat) -> (y: Nat) -> Eq Nat m y :=
  match m returning ((x: Nat) -> (y: Nat) -> Eq Nat m y) {
    case zero => (x: Nat) => (y: Nat) => h x y
    case succ k => (x: Nat) => (y: Nat) => h x y
  }
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('f'));
    });

    test('a data-valued stuck application is refined with the scrutinee', () {
      final env = checkProgram(
        pp('''
$_prelude
fun h(b: Bool, m: Nat): Nat := match b {
  case true_ => m
  case false_ => zero
}

val t: (b: Bool) -> (m: Nat) -> Eq Nat (h b m) (h b zero) -> Eq Nat (h b m) (h b zero) :=
  (b: Bool) => (m: Nat) => (p: Eq Nat (h b m) (h b zero)) => match m {
    case zero => refl (h b zero)
    case succ m_ => p
  }
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('t'));
    });

    test('the fuel skeleton G/hG shape checks', () {
      final env = checkProgram(
        pp('''
$_prelude
fun leq(m: Nat, n: Nat): Bool := match m {
  case zero => true_
  case succ m_ => match n {
    case zero => false_
    case succ n_ => leq m_ n_
  }
}

val gShape: (G1: Nat) -> (hG: Eq Bool (succ zero <= G1) true_) -> Eq Nat zero zero :=
  (G1: Nat) => (hG: Eq Bool (succ zero <= G1) true_) =>
    (match G1 returning ((hG2: Eq Bool (succ zero <= G1) true_) -> Eq Nat zero zero) {
      case zero => (hG0: Eq Bool (succ zero <= zero) true_) => refl zero
      case succ G_ => (hG2: Eq Bool (succ zero <= succ G_) true_) => refl zero
    }) hG
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('gShape'));
    });
  });
}
