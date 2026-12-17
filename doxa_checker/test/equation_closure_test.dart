/// Conversion closed under the branch equations: a chain of in-scope
/// equations is transitive, and an equation is congruent under constructors
/// and applied types.
library;

import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/checker.dart';
import 'package:doxa_checker/src/value.dart';
import 'package:test/test.dart';

void main() {
  late Globals globals;

  setUpAll(() {
    globals = loadArtifact('test/fixtures/toy.export.json').globals;
  });

  tearDown(debugClearEquations);

  const dataId = 'toy/Toy';
  const eqId = 'doxa_stdlib/stdlib/prelude/Eq';
  const toy = VData(dataId, <Value>[]);
  const t0 = VNeutral(NVar(1), <Value>[]);
  const t1 = VNeutral(NVar(2), <Value>[]);
  const t2 = VNeutral(NVar(3), <Value>[]);
  const unrelated = VNeutral(NVar(4), <Value>[]);
  const zero = VConstr(dataId, 'zero', <Value>[]);

  VConstr succ(Value arg) => VConstr(dataId, 'succ', [arg]);

  VData eq(Value left, Value right) => VData(eqId, [toy, left, right]);

  Ctx ctxAt(int level) => Ctx(
    [for (var i = 0; i < level; i++) const VType(LConst(0))],
    [for (var i = 0; i < level; i++) VNeutral(NVar(i), const <Value>[])],
    globals,
  );

  test('a chain of equations is transitive', () {
    debugPushEquation(t0, t1, 10);
    debugPushEquation(t1, zero, 10);
    expect(conv(ctxAt(11), t0, zero), isTrue);
    expect(conv(ctxAt(11), zero, t0), isTrue);
    expect(conv(ctxAt(11), t0, succ(zero)), isFalse);
  });

  test('an equation is congruent under a constructor', () {
    debugPushEquation(t0, zero, 10);
    expect(conv(ctxAt(11), succ(t0), succ(zero)), isTrue);
  });

  test('a chain converts an applied type at its argument', () {
    // t0 = succ t1 and t1 = zero, so t0 = succ zero by congruence and
    // transitivity; this is the gcdCoprimeAt shape.
    debugPushEquation(t0, succ(t1), 10);
    debugPushEquation(t1, zero, 10);
    expect(conv(ctxAt(11), eq(zero, t0), eq(zero, succ(zero))), isTrue);
    expect(conv(ctxAt(11), eq(zero, t0), eq(zero, succ(t1))), isTrue);
  });

  test('a cycle of equations terminates and does not identify unrelated '
      'values', () {
    debugPushEquation(t1, t0, 10);
    debugPushEquation(t0, t1, 10);
    expect(conv(ctxAt(11), t0, t1), isTrue);
    expect(conv(ctxAt(11), t0, unrelated), isFalse);
  });

  test('an equation at a deeper level does not chain', () {
    debugPushEquation(t0, t1, 12);
    debugPushEquation(t1, zero, 12);
    expect(conv(ctxAt(11), t0, zero), isFalse);
  });

  test('a chain stops at a hop that is out of scope', () {
    debugPushEquation(t0, t1, 10);
    debugPushEquation(t1, zero, 12);
    expect(conv(ctxAt(11), t0, t1), isTrue);
    expect(conv(ctxAt(11), t0, zero), isFalse);
  });

  test('a chain that does not reach the target does not convert', () {
    debugPushEquation(t0, t1, 10);
    debugPushEquation(t1, t2, 10);
    expect(conv(ctxAt(11), t0, unrelated), isFalse);
    expect(conv(ctxAt(11), t0, t2), isTrue);
  });
}
