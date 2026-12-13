/// Surface projections from product-form records.
///
/// The kernel-level projection tests live in `record_test.dart`. These tests
/// drive the parser, elaborator, and checker through `checkProgram`.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

const _prelude = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
data Eq[A : Type] : A -> A -> Prop {
  refl : (x : A) -> Eq A x x;
}
''';

/// Parse a program, asserting success.
SProgram _pp(String input) {
  final r = parseProgram(input);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

TopEnv _check(String body) => checkProgram(_pp('$_prelude\n$body'));

/// Evaluate a named top-level binding in [env].
Value _evalBinding(TopEnv env, String name) {
  final binding = env.bindings.firstWhere((b) => b.name == name);
  return eval(binding.term, env.toCtx().env);
}

String _ctorName(Value value) {
  expect(value, isA<VConstr>());
  return (value as VConstr).ctorName;
}

void main() {
  test('Point with two fields constructs and projects both', () {
    final env = _check('''
data Point : Type { x : Nat; y : Nat; }
val p : Point := Point.mk zero (succ zero)
val first : Nat := p.x
val second : Nat := p.y
''');

    expect(_ctorName(_evalBinding(env, 'first')), 'zero');
    expect(_ctorName(_evalBinding(env, 'second')), 'succ');
  });

  test('a parameterised record projects both fields at Pair Nat', () {
    final env = _check('''
data Pair[A : Type] : Type { fst : A; snd : A; }
val p : Pair Nat := Pair.mk zero (succ zero)
val first : Nat := p.fst
val second : Nat := p.snd
''');

    expect(_ctorName(_evalBinding(env, 'first')), 'zero');
    expect(_ctorName(_evalBinding(env, 'second')), 'succ');
  });

  test('a third field projects', () {
    final env = _check('''
data Triple : Type { a : Nat; b : Nat; c : Nat; }
val t : Triple := Triple.mk zero (succ zero) (succ (succ zero))
val third : Nat := t.c
''');

    final third = _evalBinding(env, 'third');
    expect(_ctorName(third), 'succ');
    final inner = (third as VConstr).args.single;
    expect(_ctorName(inner), 'succ');
    expect(_ctorName((inner as VConstr).args.single), 'zero');
  });

  test('a dependent field type mentions the first projection', () {
    final env = _check('''
data Dep : Type { a : Nat; b : Eq Nat a a; }
fun getB(d : Dep) : Eq Nat d.a d.a := d.b
''');

    // The declaration checks only if `b`'s type is `Eq Nat d.a d.a` with
    // `d.a` as the actual projection, not an unconstrained neutral.
    expect(env.bindings.any((b) => b.name == 'getB'), isTrue);
  });

  test('two product-form records coexist and both construct and project', () {
    final env = _check('''
data Point : Type { x : Nat; y : Nat; }
data Pair : Type { fst : Nat; snd : Nat; }
val p : Point := Point.mk zero (succ zero)
val q : Pair := Pair.mk (succ zero) zero
val px : Nat := p.x
val py : Nat := p.y
val qf : Nat := q.fst
val qs : Nat := q.snd
''');

    // Each record keeps its own generated `mk`, scoped to the record.
    expect(env.lookupData('Point')!.ctors.single.name, 'mk');
    expect(env.lookupData('Pair')!.ctors.single.name, 'mk');

    // The qualifier selects the constructor: the two values belong to
    // different data types even though both constructors are named `mk`.
    final p = _evalBinding(env, 'p');
    final q = _evalBinding(env, 'q');
    expect((p as VConstr).dataName, 'Point');
    expect((q as VConstr).dataName, 'Pair');

    expect(_ctorName(_evalBinding(env, 'px')), 'zero');
    expect(_ctorName(_evalBinding(env, 'py')), 'succ');
    expect(_ctorName(_evalBinding(env, 'qf')), 'succ');
    expect(_ctorName(_evalBinding(env, 'qs')), 'zero');
  });

  test('a match on each product record resolves its own mk', () {
    final env = _check('''
data Point : Type { x : Nat; y : Nat; }
data Pair : Type { fst : Bool; snd : Bool; }
val p : Point := Point.mk zero (succ zero)
val q : Pair := Pair.mk true_ false_
val px : Nat := match p { case mk a b => a }
val qf : Bool := match q { case mk a b => a }
val qs : Bool := match q { case mk a b => b }
''');

    expect(_ctorName(_evalBinding(env, 'px')), 'zero');
    expect(_ctorName(_evalBinding(env, 'qf')), 'true_');
    expect(_ctorName(_evalBinding(env, 'qs')), 'false_');
  });

  test('a sum-form constructor mk resolves for a match on its type', () {
    final env = _check('''
data A : Type { mk : Nat -> A }
val a : A := A.mk zero
val n : Nat := match a { case mk m => m }
''');

    expect(_ctorName(_evalBinding(env, 'n')), 'zero');
  });

  /// Assert that [body] is rejected with a reserved declaration name.
  void expectReserved(String body) {
    expect(
      () => checkProgram(_pp('$_prelude\n$body')),
      throwsA(isA<ReservedDeclarationName>()),
    );
  }

  /// Assert that [body] is rejected at the member that names `mk`, not at
  /// the block start.
  void expectReservedAt(String body) {
    final src = '$_prelude\n$body';
    try {
      checkProgram(_pp(src));
      fail('expected ReservedDeclarationName');
    } on ReservedDeclarationName catch (e) {
      expect(e.name, 'mk');
      expect(e.span.start, src.indexOf('mk'));
    }
  }

  /// Assert that [body] is rejected as a duplicate declaration.
  void expectDuplicate(String body) {
    expect(
      () => checkProgram(_pp('$_prelude\n$body')),
      throwsA(isA<DuplicateDeclaration>()),
    );
  }

  test('a top-level val named mk is rejected', () {
    expectReserved('val mk : Nat := zero');
  });

  test('a top-level fun named mk is rejected', () {
    expectReserved('fun mk(n : Nat) : Nat := n');
  });

  test('an opaque fun named mk is rejected', () {
    expectReserved('opaque fun mk(n : Nat) : Nat := n');
  });

  test('a type alias named mk is rejected', () {
    expectReserved('type mk = Nat');
  });

  test('a data type named mk is rejected', () {
    expectReserved('data mk : Type { c : mk }');
  });

  test('a typeclass named mk is rejected', () {
    expectReserved('typeclass mk[A : Type] { fun f(x : A) : A }');
  });

  test('a theorem named mk is rejected', () {
    expectReserved('theorem mk : Eq Nat zero zero := by { exact refl zero }');
  });

  test('a mutual fun block member named mk is rejected at the member', () {
    expectReservedAt('''
fun f(n : Nat) : Nat := n
and mk(n : Nat) : Nat := n
''');
  });

  test('a mutual data block member named mk is rejected at the member', () {
    expectReservedAt('data A : Type { a : A } and data mk : Type { c : mk }');
  });

  test('a val mk before a product record is rejected', () {
    expectReserved('''
val mk : Nat := zero
data Point : Type { x : Nat; y : Nat; }
''');
  });

  test('a fun mk before a product record is rejected', () {
    expectReserved('''
fun mk(n : Nat) : Nat := n
data Point : Type { x : Nat; y : Nat; }
''');
  });

  test('a val mk after a product record is rejected', () {
    expectReserved('''
data Point : Type { x : Nat; y : Nat; }
val mk : Nat := zero
''');
  });

  test('a sum-form mk before a product record in a mutual block is a '
      'duplicate', () {
    expectDuplicate(
      'data A : Type { mk : A } and data Point : Type { x : Nat; y : Nat; }',
    );
  });

  test('a product record before a sum-form mk in a mutual block is a '
      'duplicate', () {
    expectDuplicate(
      'data Point : Type { x : Nat; y : Nat; } and data A : Type { mk : A }',
    );
  });

  test('two product-form records in a mutual data block coexist', () {
    final env = _check('''
data Point : Type { x : Nat; y : Nat; } and data Pair : Type { fst : Nat; snd : Nat; }
val p : Point := Point.mk zero (succ zero)
val q : Pair := Pair.mk (succ zero) zero
val px : Nat := p.x
val py : Nat := p.y
val qf : Nat := q.fst
val qs : Nat := q.snd
''');

    final p = _evalBinding(env, 'p');
    final q = _evalBinding(env, 'q');
    expect((p as VConstr).dataName, 'Point');
    expect((q as VConstr).dataName, 'Pair');

    expect(_ctorName(_evalBinding(env, 'px')), 'zero');
    expect(_ctorName(_evalBinding(env, 'py')), 'succ');
    expect(_ctorName(_evalBinding(env, 'qf')), 'succ');
    expect(_ctorName(_evalBinding(env, 'qs')), 'zero');
  });

  test('a nested record projects through', () {
    final env = _check('''
data Point : Type { x : Nat; y : Nat; }
data Segment : Type {
  seg : (start : Point) -> (end : Point) -> Segment;
}
val s : Segment :=
  Segment.seg (Point.mk zero zero) (Point.mk zero (succ zero))
val ey : Nat := s.end.y
''');

    expect(_ctorName(_evalBinding(env, 'ey')), 'succ');
  });
}
