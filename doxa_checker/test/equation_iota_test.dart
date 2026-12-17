/// Iota under a branch equation: a stuck match or recursive definition on a
/// neutral reduces when an in-scope branch equation identifies that neutral
/// with a constructor.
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

  const dataId = 'toy/Toy';
  const scrutinee = VNeutral(NVar(1), <Value>[]);
  const argument = VNeutral(NVar(2), <Value>[]);
  const other = VNeutral(NVar(3), <Value>[]);

  const zero = VConstr(dataId, 'zero', <Value>[]);
  const succ = VConstr(dataId, 'succ', [argument]);

  Ctx ctxAt(int level) => Ctx(
    [for (var i = 0; i < level; i++) const VType(LConst(0))],
    [for (var i = 0; i < level; i++) VNeutral(NVar(i), const <Value>[])],
    globals,
  );

  /// A match on [value] whose zero arm is `zero` and whose succ arm is the
  /// bound pattern variable.
  VMatch matchOn(Value value) => VMatch(value, [
    VMatchArm(
      'zero',
      0,
      const TConstr(dataId, 'zero', <Term>[]),
      Env(const <Value>[], globals),
    ),
    VMatchArm('succ', 1, const TBound(0), Env(const <Value>[], globals)),
  ], level: 10);

  test('an equation t = zero fires the zero branch of a stuck match', () {
    expect(whnfAt(matchOn(scrutinee), 11), isA<VMatch>());
    debugPushEquation(scrutinee, zero, 10);
    final reduced = whnfAt(matchOn(scrutinee), 11);
    expect(reduced, isA<VConstr>());
    expect((reduced as VConstr).ctorName, 'zero');
  });

  test('an equation t = succ k binds k in the succ branch', () {
    debugPushEquation(scrutinee, succ, 10);
    final reduced = whnfAt(matchOn(scrutinee), 11);
    expect(reduced, isA<VNeutral>());
    final head = (reduced as VNeutral).head;
    expect(head, isA<NVar>());
    expect((head as NVar).level, 2);
  });

  test('a stuck match with no equation stays stuck', () {
    expect(whnfAt(matchOn(scrutinee), 11), isA<VMatch>());
  });

  test('an equation at a deeper level does not fire', () {
    debugPushEquation(scrutinee, zero, 12);
    expect(whnfAt(matchOn(scrutinee), 11), isA<VMatch>());
    expect(conv(ctxAt(11), matchOn(scrutinee), zero), isFalse);
  });

  test('an equation between two neutrals does not fire', () {
    debugPushEquation(scrutinee, other, 10);
    expect(whnfAt(matchOn(scrutinee), 11), isA<VMatch>());
  });

  test('a recursive definition unfolds when its decreasing argument is '
      'identified with zero', () {
    final def = globals.defs['toy/double']!;
    final stuck = VFun(def, [scrutinee]);
    expect(whnfAt(stuck, 11), isA<VFun>());
    debugPushEquation(scrutinee, zero, 10);
    final reduced = whnfAt(stuck, 11);
    expect(reduced, isA<VConstr>());
    expect((reduced as VConstr).ctorName, 'zero');
  });

  test('a constructor outside the branch set is rejected for a match', () {
    final match = VMatch(scrutinee, [
      VMatchArm('zero', 0, const TProp(), Env(const <Value>[], globals)),
    ], level: 10);
    debugPushEquation(scrutinee, succ, 10);
    expect(
      () => whnfAt(match, 11),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'NonExhaustiveMatch',
        ),
      ),
    );
  });

  test('a constructor outside the branch set is rejected for a recursor', () {
    const motive = VNeutral(NVar(1), <Value>[]);
    const method = VNeutral(NVar(2), <Value>[]);
    const recursor = VNeutral(NRec(dataId, null, ['zero']), [
      motive,
      method,
      scrutinee,
    ]);
    debugPushEquation(scrutinee, succ, 10);
    expect(
      () => whnfAt(recursor, 11),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'IotaBranchOutsideSet',
        ),
      ),
    );
  });
}
