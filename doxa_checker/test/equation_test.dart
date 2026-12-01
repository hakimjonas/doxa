/// Branch-equation scope and level behavior.
library;

import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/checker.dart';
import 'package:doxa_checker/src/term.dart';
import 'package:doxa_checker/src/value.dart';
import 'package:test/test.dart';

void main() {
  late Globals globals;

  setUpAll(() {
    globals = loadArtifact('test/fixtures/toy.export.json').globals;
  });

  tearDown(debugClearEquations);

  Ctx ctxAt(int level) => Ctx(
    [for (var i = 0; i < level; i++) const VType(0)],
    [for (var i = 0; i < level; i++) VNeutral(NVar(i), const <Value>[])],
    globals,
  );

  test('an equation identifies its two terms at the comparison level', () {
    const left = VNeutral(NVar(10), <Value>[]);
    const right = VNeutral(NVar(11), <Value>[]);
    debugPushEquation(left, right, 10);
    expect(conv(ctxAt(11), left, right), isTrue);
  });

  test('an equation does not identify a genuinely different variable', () {
    const left = VNeutral(NVar(10), <Value>[]);
    const right = VNeutral(NVar(11), <Value>[]);
    const different = VNeutral(NVar(9), <Value>[]);
    debugPushEquation(left, right, 10);
    expect(conv(ctxAt(11), left, different), isFalse);
  });

  test('an equation is not in scope below its level', () {
    const left = VNeutral(NVar(10), <Value>[]);
    const right = VNeutral(NVar(11), <Value>[]);
    debugPushEquation(left, right, 12);
    expect(conv(ctxAt(11), left, right), isFalse);
  });

  test('a stuck match uses the equation on its scrutinee', () {
    const leftScrutinee = VNeutral(NVar(10), <Value>[]);
    const rightScrutinee = VNeutral(NVar(11), <Value>[]);
    final left = VMatch(leftScrutinee, [
      VMatchArm('zero', 0, const TProp(), Env(const <Value>[], globals)),
    ], level: 10);
    final right = VMatch(rightScrutinee, [
      VMatchArm('zero', 0, const TProp(), Env(const <Value>[], globals)),
    ], level: 11);
    expect(conv(ctxAt(11), left, right), isFalse);
    debugPushEquation(leftScrutinee, rightScrutinee, 11);
    expect(conv(ctxAt(11), left, right), isTrue);
  });
}
