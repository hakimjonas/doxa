/// The index branch equation `r(C) = i`: an indexed null-motive match checks
/// its arms against the index-dependent expected type, the equation is
/// decomposed by constructor injectivity, and it is scoped to the arm.
library;

import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/checker.dart';
import 'package:doxa_checker/src/env.dart';
import 'package:doxa_checker/src/term.dart';
import 'package:doxa_checker/src/value.dart';
import 'package:test/test.dart';

void main() {
  const toyId = 'toy/Toy';
  const eqId = 'doxa_stdlib/stdlib/prelude/Eq';
  const betweenId = 'mod/Between';
  const nextId = 'mod/Next';

  const toyType = TData(toyId, <Term>[]);
  const toyValue = VData(toyId, <Value>[]);
  const zeroTerm = TConstr(toyId, 'zero', <Term>[]);
  const zeroValue = VConstr(toyId, 'zero', <Value>[]);

  const betweenCtor = CtorDecl(
    dataName: betweenId,
    name: 'step',
    args: [TelescopeEntry('k', toyType)],
    resultIndices: [
      TBound(0),
      TConstr(toyId, 'succ', [TBound(0)]),
    ],
    resultParams: [],
    type: TPi(
      toyType,
      TData(betweenId, [
        TBound(0),
        TConstr(toyId, 'succ', [TBound(0)]),
      ]),
    ),
  );
  const betweenData = DataDecl(
    id: betweenId,
    module: 'mod',
    params: <TelescopeEntry>[],
    indices: [TelescopeEntry(null, toyType), TelescopeEntry(null, toyType)],
    sort: TType(LConst(0)),
    ctors: [betweenCtor],
    paramsCovariant: <bool>[],
    fieldNames: <String>[],
  );

  const nextCtor = CtorDecl(
    dataName: nextId,
    name: 'next',
    args: [TelescopeEntry('k', toyType)],
    resultIndices: [
      TConstr(toyId, 'succ', [TBound(0)]),
    ],
    resultParams: [],
    type: TPi(
      toyType,
      TData(nextId, [
        TConstr(toyId, 'succ', [TBound(0)]),
      ]),
    ),
  );
  const nextData = DataDecl(
    id: nextId,
    module: 'mod',
    params: <TelescopeEntry>[],
    indices: [TelescopeEntry(null, toyType)],
    sort: TType(LConst(0)),
    ctors: [nextCtor],
    paramsCovariant: <bool>[],
    fieldNames: <String>[],
  );

  late Globals globals;

  setUpAll(() {
    final toy = loadArtifact('test/fixtures/toy.export.json').globals;
    globals = Globals(
      defs: toy.defs,
      data: {...toy.data, betweenId: betweenData, nextId: nextData},
      ctors: {
        ...toy.ctors,
        betweenId: {'step': betweenCtor},
        nextId: {'next': nextCtor},
      },
      groups: toy.groups,
    );
    setActiveGlobals(globals);
  });

  test('an indexed null-motive match checks through the index equations', () {
    // h : Between m n; the step branch binds k and has result indices k and
    // succ k, so the expected Between m n is met through k = m and
    // succ k = n.
    const m = VNeutral(NVar(0), <Value>[]);
    const n = VNeutral(NVar(1), <Value>[]);
    const h = VNeutral(NVar(2), <Value>[]);
    final ctx = Ctx(
      [
        toyValue,
        toyValue,
        const VData(betweenId, [m, n]),
      ],
      [m, n, h],
      globals,
    );
    const match = TMatch(TBound(0), null, [
      MatchCase('step', 1, TConstr(betweenId, 'step', [TBound(0)])),
    ]);
    expect(
      () => checkType(ctx, match, const VData(betweenId, [m, n])),
      returnsNormally,
    );
  });

  test('a constructor result index succ k gives k = n by injectivity', () {
    // b : Next (succ n); the next branch binds k with result index succ k.
    // The expected Eq Toy n n is met by refl Toy k only after succ k = succ n
    // is decomposed to k = n.
    const n = VNeutral(NVar(0), <Value>[]);
    const b = VNeutral(NVar(1), <Value>[]);
    const succN = VConstr(toyId, 'succ', [n]);
    final ctx = Ctx(
      [
        toyValue,
        const VData(nextId, [succN]),
      ],
      [n, b],
      globals,
    );
    const match = TMatch(TBound(0), null, [
      MatchCase('next', 1, TConstr(eqId, 'refl', [toyType, TBound(0)])),
    ]);
    expect(
      () => checkType(ctx, match, const VData(eqId, [toyValue, n, n])),
      returnsNormally,
    );
  });

  test('the index equations are scoped to the arm', () {
    const m = VNeutral(NVar(0), <Value>[]);
    const n = VNeutral(NVar(1), <Value>[]);
    const h = VNeutral(NVar(2), <Value>[]);
    const k = VNeutral(NVar(3), <Value>[]);
    final ctx = Ctx(
      [
        toyValue,
        toyValue,
        const VData(betweenId, [m, n]),
      ],
      [m, n, h],
      globals,
    );
    const match = TMatch(TBound(0), null, [
      MatchCase('step', 1, TConstr(betweenId, 'step', [TBound(0)])),
    ]);
    checkType(ctx, match, const VData(betweenId, [m, n]));
    // The arm bound k at level 3; a comparison above the arm level cannot use
    // k = m or succ k = n.
    final after = Ctx(
      [for (var i = 0; i < 5; i++) const VType(LConst(0))],
      [for (var i = 0; i < 5; i++) VNeutral(NVar(i), const <Value>[])],
      globals,
    );
    expect(conv(after, k, m), isFalse);
    expect(conv(after, k, n), isFalse);
  });

  test('a non-indexed match still checks', () {
    const zero = VNeutral(NVar(0), <Value>[]);
    final ctx = Ctx([toyValue], [zero], globals);
    const reflZero = TConstr(eqId, 'refl', [toyType, zeroTerm]);
    const match = TMatch(TBound(0), null, [
      MatchCase('zero', 0, reflZero),
      MatchCase('succ', 1, reflZero),
    ]);
    expect(
      () => checkType(
        ctx,
        match,
        const VData(eqId, [toyValue, zeroValue, zeroValue]),
      ),
      returnsNormally,
    );
  });
}
