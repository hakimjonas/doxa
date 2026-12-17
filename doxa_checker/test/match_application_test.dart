/// A stuck match applied to arguments: the arguments are recorded on the
/// match, are compared in conversion, and are applied to the branch result
/// when the match reduces.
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
  const other = VNeutral(NVar(3), <Value>[]);

  const zero = VConstr(dataId, 'zero', <Value>[]);
  const one = VConstr(dataId, 'succ', [zero]);

  Ctx ctxAt(int level) => Ctx(
    [for (var i = 0; i < level; i++) const VType(LConst(0))],
    [for (var i = 0; i < level; i++) VNeutral(NVar(i), const <Value>[])],
    globals,
  );

  /// An arm body that returns the applied argument.
  const identity = TLam(TData(dataId, <Term>[]), TBound(0));

  VMatch matchOn(Value value, {List<Value> spine = const <Value>[]}) => VMatch(
    value,
    [
      VMatchArm('zero', 0, identity, Env(const <Value>[], globals)),
      VMatchArm('succ', 1, identity, Env(const <Value>[], globals)),
    ],
    level: 10,
    spine: spine,
  );

  test('a stuck match applied to an argument stays stuck', () {
    final applied = apply(matchOn(scrutinee), zero);
    expect(applied, isA<VMatch>());
    expect((applied as VMatch).spine, hasLength(1));
    expect(whnf(applied), isA<VMatch>());
  });

  test('stuck match applications convert only with equal arguments', () {
    final ctx = ctxAt(11);
    final oneArg = apply(matchOn(scrutinee), zero);
    final sameArg = apply(matchOn(scrutinee), zero);
    final otherArg = apply(matchOn(scrutinee), one);
    expect(conv(ctx, oneArg, sameArg), isTrue);
    expect(conv(ctx, oneArg, otherArg), isFalse);
  });

  test('a canonical scrutinee applies the stored arguments to the branch '
      'result', () {
    final applied = matchOn(zero, spine: const [one]);
    final reduced = whnf(applied);
    expect(reduced, isA<VConstr>());
    expect((reduced as VConstr).ctorName, 'succ');
  });

  test('an equation that fires the match applies the stored arguments', () {
    final stuck = apply(matchOn(scrutinee), one);
    expect(stuck, isA<VMatch>());
    debugPushEquation(scrutinee, zero, 10);
    final reduced = whnfAt(stuck, 11);
    expect(reduced, isA<VConstr>());
    expect((reduced as VConstr).ctorName, 'succ');
  });

  test('a recursor branch that is a stuck match receives the recursor '
      'arguments', () {
    const motive = VNeutral(NVar(1), <Value>[]);
    const zeroMethod = VNeutral(NVar(2), <Value>[]);
    const extra = VNeutral(NVar(4), <Value>[]);
    final branch = matchOn(other);
    final recursor = VNeutral(const NRec(dataId, null, ['zero', 'succ']), [
      motive,
      zeroMethod,
      branch,
      one,
      extra,
    ]);
    final reduced = whnf(recursor);
    expect(reduced, isA<VMatch>());
    expect((reduced as VMatch).spine, hasLength(3));
  });
}
