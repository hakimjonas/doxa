/// Bare `refl` in an equation-argument position.
///
/// The check-mode `refl` synthesis fills the equality's type and index from
/// the expected equation. These tests pin the natural form at a recursor
/// motive, at a transport's equation argument, and through a local induction
/// hypothesis. The explicit `eqSelf`/`refl x` form stays available. An
/// equation whose two sides are both unconstrained is rejected instead of
/// choosing an index.
library;

import 'package:doxa/src/check.dart' show TypeMismatch;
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
data Eq[A: Type]: A -> A -> Prop {
  refl: (x: A) -> Eq A x x;
}
''';

void main() {
  test('a bare refl elaborates in a recursor motive equation', () {
    final env = checkProgram(
      pp('''
$_prelude
val natRecBare : (n: Nat) -> Nat :=
  (n: Nat) => Nat.rec
    ((k: Nat) => Eq Nat n k -> Nat)
    ((_: Eq Nat n zero) => zero)
    ((k: Nat) => (_: Eq Nat n k -> Nat) => (_: Eq Nat n (succ k)) => zero)
    n
    refl
'''),
    );
    expect(env.bindings.map((b) => b.name), contains('natRecBare'));
  });

  test('a bare refl elaborates as a transport equation argument', () {
    final env = checkProgram(
      pp('''
$_prelude
val eqRecBare : (x: Nat) -> Eq Nat x x :=
  (x: Nat) => Eq.rec
    Nat
    ((a: Nat) => (b: Nat) => (_: Eq Nat a b) => Eq Nat a b)
    x
    x
    ((z: Nat) => refl)
    refl
'''),
    );
    expect(env.bindings.map((b) => b.name), contains('eqRecBare'));
  });

  test('a bare refl elaborates through a local induction hypothesis', () {
    final env = checkProgram(
      pp('''
$_prelude
val ihBare : (x: Nat) -> ((y: Nat) -> (e: Eq Nat y x) -> Nat) -> Nat :=
  (x: Nat) => (ih: (y: Nat) -> (e: Eq Nat y x) -> Nat) => ih x (refl)
'''),
    );
    expect(env.bindings.map((b) => b.name), contains('ihBare'));
  });

  test('the explicit eqSelf and refl x forms still elaborate', () {
    final env = checkProgram(
      pp('''
$_prelude
val eqSelf : (x: Nat) -> Eq Nat x x := (x: Nat) => refl x
val explicit : (x: Nat) -> Eq Nat x x := (x: Nat) => refl x
val explicitTransport : (x: Nat) -> Eq Nat x x :=
  (x: Nat) => Eq.rec
    Nat
    ((a: Nat) => (b: Nat) => (_: Eq Nat a b) => Eq Nat a b)
    x
    x
    ((z: Nat) => refl z)
    (eqSelf x)
'''),
    );
    expect(env.bindings.map((b) => b.name), contains('explicit'));
    expect(env.bindings.map((b) => b.name), contains('explicitTransport'));
  });

  test('an equation with both sides unconstrained is rejected', () {
    expect(
      () => checkProgram(
        pp('''
$_prelude
val f : {A: Type} -> {x: A} -> {y: A} -> Eq A x y -> Nat :=
  {A: Type} => {x: A} => {y: A} => (e: Eq A x y) => zero
val g : (A: Type) -> Nat := (A: Type) => f refl
'''),
      ),
      throwsA(isA<TypeMismatch>()),
    );
  });

  test('a mismatched equation argument is rejected', () {
    expect(
      () => checkProgram(
        pp('''
$_prelude
val bad : Eq Nat zero (succ zero) :=
  Eq.rec
    Nat
    ((a: Nat) => (b: Nat) => (_: Eq Nat a b) => Eq Nat a b)
    zero
    (succ zero)
    ((z: Nat) => refl)
    refl
'''),
      ),
      throwsA(isA<TypeMismatch>()),
    );
  });
}
