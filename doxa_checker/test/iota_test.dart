/// The neutral-scrutinee iota rule: a non-constructor scrutinee leaves the
/// eliminator stuck; only a canonical constructor outside the branch set is
/// ill-typed.
library;

import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/checker.dart';
import 'package:doxa_checker/src/term.dart';
import 'package:doxa_checker/src/value.dart';
import 'package:test/test.dart';

void main() {
  late Artifact artifact;
  late Globals globals;

  setUpAll(() {
    artifact = loadArtifact('test/fixtures/toy.export.json');
    globals = artifact.globals;
  });

  const dataId = 'toy/Toy';
  const motive = VNeutral(NVar(1), <Value>[]);
  const method = VNeutral(NVar(2), <Value>[]);

  VNeutral recursor(Value scrutinee) =>
      VNeutral(const NRec(dataId, null, ['zero']), [motive, method, scrutinee]);

  test('a neutral scrutinee leaves a recursor stuck', () {
    const neutral = VNeutral(NVar(0), <Value>[]);
    final value = whnf(recursor(neutral));
    expect(value, isA<VNeutral>());
    expect((value as VNeutral).head, isA<NRec>());
  });

  test('a stuck name application leaves a recursor stuck', () {
    final def = globals.defs['toy/double']!;
    const neutral = VNeutral(NVar(0), <Value>[]);
    final stuck = VFun(def, [neutral]);
    final value = whnf(recursor(stuck));
    expect(value, isA<VNeutral>());
  });

  test('a constructor inside the branch set reduces', () {
    const zero = VConstr(dataId, 'zero', <Value>[]);
    final value = whnf(recursor(zero));
    expect(value, isA<VNeutral>());
  });

  test('a constructor outside the branch set is rejected', () {
    const neutral = VNeutral(NVar(0), <Value>[]);
    const succ = VConstr(dataId, 'succ', [neutral]);
    expect(
      () => whnf(recursor(succ)),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'IotaBranchOutsideSet',
        ),
      ),
    );
  });

  test('the same stuck match converts across construction levels', () {
    final ctx = Ctx(const <Value>[], const <Value>[], globals);
    final left = VMatch(const VNeutral(NVar(1), <Value>[]), [
      VMatchArm('zero', 0, const TProp(), Env(const <Value>[], globals)),
    ], level: 4);
    final right = VMatch(const VNeutral(NVar(1), <Value>[]), [
      VMatchArm('zero', 0, const TProp(), Env(const <Value>[], globals)),
    ], level: 29);
    expect(conv(ctx, left, right), isTrue);
  });

  test('stuck matches with different scrutinees do not convert', () {
    final ctx = Ctx(const <Value>[], const <Value>[], globals);
    final left = VMatch(const VNeutral(NVar(1), <Value>[]), [
      VMatchArm('zero', 0, const TProp(), Env(const <Value>[], globals)),
    ], level: 4);
    final different = VMatch(const VNeutral(NVar(2), <Value>[]), [
      VMatchArm('zero', 0, const TProp(), Env(const <Value>[], globals)),
    ], level: 29);
    expect(conv(ctx, left, different), isFalse);
  });

  test('a match on a neutral scrutinee stays stuck', () {
    const neutral = VNeutral(NVar(0), <Value>[]);
    final match = eval(
      const TMatch(TBound(0), null, [
        MatchCase('zero', 0, TProp()),
        MatchCase('succ', 1, TProp()),
      ]),
      Env(const [neutral], globals),
    );
    expect(match, isA<VMatch>());
  });
}
