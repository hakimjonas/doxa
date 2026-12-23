/// Sound structural recursion: unchanged-parameter cross calls, masking,
/// argument scanning, and recursor layout.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

SProgram pp(String src) {
  final r = parseProgram(src);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

void main() {
  group('structural recursion guard', () {
    test('the reported cross-call on succ n is rejected', () {
      expect(
        () => checkProgram(
          pp('''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
fun f(n: Nat): Nat := match n {
  case zero => g (succ n)
  case succ n_ => n
}
and g(x: Nat): Nat := match x {
  case zero => zero
  case succ x_ => f x_
}
'''),
        ),
        throwsA(isA<NonStructuralRecursion>()),
      );
    });

    test('a cross-call passing the designated parameter unchanged is '
        'accepted while the return edge decreases', () {
      checkProgram(
        pp('''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
data Bool: Type { true_: Bool; false_: Bool; }
fun f(n: Nat): Bool := match n {
  case zero => true_
  case succ k => g n
}
and g(n: Nat): Bool := match n {
  case zero => false_
  case succ k => f k
}
'''),
      );
    });

    test('an unchanged-parameter cycle is rejected', () {
      expect(
        () => checkProgram(
          pp('''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
fun f(n: Nat): Nat := g n
and g(n: Nat): Nat := f n
'''),
        ),
        throwsA(isA<NonStructuralRecursion>()),
      );
    });

    test('nested call in argument zero is walked even when the outer call '
        'passes the designated parameter unchanged', () {
      expect(
        () => checkProgram(
          pp('''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
fun f(n: Nat): Nat := match n {
  case zero => h (f n) n
  case succ k => k
}
and h(a: Nat, b: Nat): Nat {struct b} := b
'''),
        ),
        throwsA(isA<NonStructuralRecursion>()),
      );
    });

    test('the skipped argument-zero reproducer is rejected', () {
      expect(
        () => checkProgram(
          pp('''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
fun f(n: Nat): Nat := match n {
  case zero => g (f n)
  case succ k => k
}
and g(x: Nat): Nat := x
'''),
        ),
        throwsA(isA<NonStructuralRecursion>()),
      );
    });

    test('the callee designated parameter is used without a caller-index '
        'fallback', () {
      expect(
        () => checkProgram(
          pp('''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
fun f(n: Nat, m: Nat): Nat {struct n} := match n {
  case zero => zero
  case succ k => g k (succ k)
}
and g(a: Nat, h: Nat): Nat {struct h} := h
'''),
        ),
        throwsA(isA<NonStructuralRecursion>()),
      );
    });

    test('a let binder shadowing the designated parameter is not a source', () {
      expect(
        () => checkProgram(
          pp('''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
fun f(n: Nat): Nat := {
  val n: Nat := succ n;
  match n {
    case zero => zero
    case succ k => f k
  }
}
'''),
        ),
        throwsA(isA<NonStructuralRecursion>()),
      );
      expect(
        () => checkProgram(
          pp('''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
fun f(n: Nat): Nat := match n {
  case zero => zero
  case succ k => { val n: Nat := succ n; f n }
}
'''),
        ),
        throwsA(isA<NonStructuralRecursion>()),
      );
    });

    test('a let binder shadowing a match subterm is not a subterm', () {
      expect(
        () => checkProgram(
          pp('''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
fun f(n: Nat): Nat := match n {
  case zero => zero
  case succ m => { val m: Nat := succ m; f m }
}
'''),
        ),
        throwsA(isA<NonStructuralRecursion>()),
      );
    });

    test('a three-constructor recursor does not promote an earlier method '
        'binder from a later argument spelling', () {
      checkProgram(
        pp('''
data D: Type { d0: D; d1: D -> D; d2: D; }
fun f(n: D): D := D.rec ((x: D) => D)
  d0
  ((k: D) => (ih: D) => n)
  n
  (d1 n)
'''),
      );
      expect(
        () => checkProgram(
          pp('''
data D: Type { d0: D; d1: D -> D; d2: D; }
fun f(n: D): D := D.rec ((x: D) => D)
  d0
  ((k: D) => (ih: D) => f k)
  n
  (d1 n)
'''),
        ),
        throwsA(isA<NonStructuralRecursion>()),
      );
    });

    test('a recursor constructor binder on the designated parameter is a '
        'subterm and an IH binder is not', () {
      checkProgram(
        pp('''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
fun f(n: Nat): Nat := Nat.rec
  ((k: Nat) => Nat)
  zero
  ((k: Nat) => (ih: Nat) => f k)
  n
'''),
      );
      expect(
        () => checkProgram(
          pp('''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
fun f(n: Nat): Nat := Nat.rec
  ((k: Nat) => Nat)
  zero
  ((k: Nat) => (ih: Nat) => f ih)
  n
'''),
        ),
        throwsA(isA<NonStructuralRecursion>()),
      );
    });
  });
}
