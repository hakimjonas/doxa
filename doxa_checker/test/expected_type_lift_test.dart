/// Expected-type lifting and the fresh-binding rule for compared matches.
library;

import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/checker.dart';
import 'package:doxa_checker/src/term.dart';
import 'package:doxa_checker/src/value.dart';
import 'package:test/test.dart';

void main() {
  const toyId = 'toy/Toy';
  const eqId = 'doxa_stdlib/stdlib/prelude/Eq';
  const zeroTerm = TConstr(toyId, 'zero', <Term>[]);
  const zeroValue = VConstr(toyId, 'zero', <Value>[]);

  late Globals globals;

  setUpAll(() {
    globals = loadArtifact('test/fixtures/toy.export.json').globals;
  });

  tearDown(debugClearEquations);

  Ctx ctxAt(int level) => Ctx(
    [for (var i = 0; i < level; i++) const VType(LConst(0))],
    [for (var i = 0; i < level; i++) VNeutral(NVar(i), const <Value>[])],
    globals,
  );

  test('a shallower match compared deeper binds its pattern above the '
      'context', () {
    // The match was built at level 2 and is compared at level 4, whose
    // context already holds v2. The captured environment entry is v2, so if
    // the pattern binder is allocated at the match's level it aliases v2 and
    // the two arm bodies below convert. With the binder above the context the
    // binder is v4 and the bodies differ.
    final env = Env(const [VNeutral(NVar(2), <Value>[])], globals);
    VMatch matchWith(Term body) => VMatch(const VNeutral(NVar(3), <Value>[]), [
      VMatchArm('succ', 1, body, env),
    ], level: 2);
    debugPushEquation(
      const VNeutral(NVar(2), <Value>[]),
      const VConstr(eqId, 'refl', <Value>[
        VData(toyId, <Value>[]),
        VConstr(toyId, 'zero', <Value>[]),
      ]),
      3,
    );
    expect(
      conv(ctxAt(4), matchWith(const TBound(0)), matchWith(const TBound(1))),
      isFalse,
    );
    // Identical matches still convert, and the equation on v2 does not fire
    // on the binder.
    expect(
      () => conv(
        ctxAt(4),
        matchWith(const TBound(0)),
        matchWith(const TBound(0)),
      ),
      returnsNormally,
    );
  });

  test('a relifted match keeps its captured entries and still reduces', () {
    // The zero arm returns the captured environment entry (the last one), and
    // the succ arm returns its pattern binder. Relifting to level 4 must keep
    // both lookups on the same values.
    const captured = VConstr(toyId, 'succ', [zeroValue]);
    final env = Env(const [VNeutral(NVar(0), <Value>[]), captured], globals);
    final match = VMatch(const VNeutral(NVar(0), <Value>[]), [
      VMatchArm('zero', 0, const TBound(0), env),
      VMatchArm('succ', 1, const TBound(0), env),
    ], level: 2);
    final lifted = reliftValue(match, 4) as VMatch;
    expect(lifted.level, 4);
    expect(lifted.cases.first.env.locals.length, 4);

    // The zero arm binds nothing, so its body is the captured entry.
    final zeroArm = whnf(VMatch(zeroValue, lifted.cases, level: lifted.level));
    expect(zeroArm, isA<VConstr>());
    expect((zeroArm as VConstr).ctorName, 'succ');

    // The succ arm binds k, so its body is the constructor argument.
    final succArm = whnf(
      VMatch(
        const VConstr(toyId, 'succ', [zeroValue]),
        lifted.cases,
        level: lifted.level,
      ),
    );
    expect(succArm, isA<VConstr>());
    expect((succArm as VConstr).ctorName, 'zero');
  });

  test('a relifted stuck match with a nested stuck match converts', () {
    // match n { zero => zero; succ k => match n { zero => zero; succ j => j } }
    // The nested match is on the same neutral as the outer one, which is the
    // shape that used to re-evaluate without bound.
    const n = VNeutral(NVar(0), <Value>[]);
    const inner = TMatch(TBound(1), null, [
      MatchCase('zero', 0, zeroTerm),
      MatchCase('succ', 1, TBound(0)),
    ]);
    final env = Env(const [n], globals);
    final match = VMatch(n, [
      VMatchArm('zero', 0, zeroTerm, env),
      VMatchArm('succ', 1, inner, env),
    ], level: 1);
    final lifted = reliftValue(match, 4) as VMatch;
    expect(lifted.scrutinee, isA<VNeutral>());
    expect(conv(ctxAt(4), lifted, lifted), isTrue);
    // The scrutinee is still neutral, so the lifted match stays stuck.
    expect(whnf(lifted), isA<VMatch>());
  });

  test('a wrong-inductive resolution leaves a definition stuck', () {
    final def = globals.defs['toy/double']!;
    const q = VNeutral(NVar(1), <Value>[]);
    debugPushEquation(
      q,
      const VConstr(eqId, 'refl', <Value>[
        VData(toyId, <Value>[]),
        VConstr(toyId, 'zero', <Value>[]),
      ]),
      10,
    );
    expect(whnfAt(VFun(def, const [q]), 11), isA<VFun>());
  });

  test('a same-inductive resolution unfolds', () {
    final def = globals.defs['toy/double']!;
    const q = VNeutral(NVar(1), <Value>[]);
    debugPushEquation(q, zeroValue, 10);
    final value = whnfAt(VFun(def, const [q]), 11);
    expect(value, isA<VConstr>());
    expect((value as VConstr).ctorName, 'zero');
  });
}
