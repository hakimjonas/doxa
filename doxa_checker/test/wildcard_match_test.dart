/// Wildcard match-arm semantics: coverage, reduction, and diagnostics.
library;

import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/checker.dart';
import 'package:doxa_checker/src/env.dart';
import 'package:doxa_checker/src/term.dart';
import 'package:doxa_checker/src/value.dart';
import 'package:test/test.dart';

void main() {
  const toyId = 'toy/Toy';
  const smallId = 'mod/SmallTerm';
  const idxId = 'mod/Idx';
  const eqId = 'doxa_stdlib/stdlib/prelude/Eq';

  const toyType = TData(toyId, <Term>[]);
  const toyValue = VData(toyId, <Value>[]);
  const zeroTerm = TConstr(toyId, 'zero', <Term>[]);
  const zeroValue = VConstr(toyId, 'zero', <Value>[]);
  const succZeroTerm = TConstr(toyId, 'succ', <Term>[zeroTerm]);
  const succZeroValue = VConstr(toyId, 'succ', <Value>[zeroValue]);

  const stTrapCtor = CtorDecl(
    dataName: smallId,
    name: 'stTrap',
    args: [TelescopeEntry('x', toyType)],
    resultIndices: <Term>[],
    resultParams: <Term>[],
    type: TPi(toyType, TData(smallId, <Term>[])),
  );
  const stNumCtor = CtorDecl(
    dataName: smallId,
    name: 'stNum',
    args: [TelescopeEntry('x', toyType)],
    resultIndices: <Term>[],
    resultParams: <Term>[],
    type: TPi(toyType, TData(smallId, <Term>[])),
  );
  const smallData = DataDecl(
    id: smallId,
    module: 'mod',
    params: <TelescopeEntry>[],
    indices: <TelescopeEntry>[],
    sort: TType(LConst(0)),
    ctors: [stTrapCtor, stNumCtor],
    paramsCovariant: <bool>[],
    fieldNames: ['x'],
  );

  const iZeroCtor = CtorDecl(
    dataName: idxId,
    name: 'iZero',
    args: <TelescopeEntry>[],
    resultIndices: [zeroTerm],
    resultParams: <Term>[],
    type: TData(idxId, <Term>[zeroTerm]),
  );
  const iSuccCtor = CtorDecl(
    dataName: idxId,
    name: 'iSucc',
    args: [TelescopeEntry('k', toyType)],
    resultIndices: <Term>[
      TConstr(toyId, 'succ', <Term>[TBound(0)]),
    ],
    resultParams: <Term>[],
    type: TPi(
      toyType,
      TData(idxId, <Term>[
        TConstr(toyId, 'succ', <Term>[TBound(0)]),
      ]),
    ),
  );
  const idxData = DataDecl(
    id: idxId,
    module: 'mod',
    params: <TelescopeEntry>[],
    indices: [TelescopeEntry('i', toyType)],
    sort: TType(LConst(0)),
    ctors: [iZeroCtor, iSuccCtor],
    paramsCovariant: <bool>[],
    fieldNames: <String>[],
  );

  late Globals globals;

  setUpAll(() {
    final toy = loadArtifact('test/fixtures/toy.export.json').globals;
    globals = Globals(
      defs: toy.defs,
      data: {...toy.data, smallId: smallData, idxId: idxData},
      ctors: {
        ...toy.ctors,
        smallId: {'stTrap': stTrapCtor, 'stNum': stNumCtor},
        idxId: {'iZero': iZeroCtor, 'iSucc': iSuccCtor},
      },
      groups: toy.groups,
    );
    setActiveGlobals(globals);
  });

  tearDown(debugClearEquations);

  Ctx toyCtx() =>
      Ctx([toyValue], [const VNeutral(NVar(0), <Value>[])], globals);

  Ctx smallCtx() => Ctx(
    [const VData(smallId, <Value>[])],
    [const VNeutral(NVar(0), <Value>[])],
    globals,
  );

  const wildcard = MatchCase(null, 0, zeroTerm);

  test('a wildcard-only match over constructor arguments checks and reduces '
      'without extending the arm environment', () {
    const match = TMatch(TBound(0), null, [wildcard]);
    expect(() => checkType(smallCtx(), match, toyValue), returnsNormally);

    for (final ctorName in ['stTrap', 'stNum']) {
      final scrutinee = TConstr(smallId, ctorName, [succZeroTerm]);
      final result = eval(
        TMatch(scrutinee, null, [const MatchCase(null, 0, TBound(0))]),
        Env([zeroValue], globals),
      );
      expect(result, isA<VConstr>());
      expect((result as VConstr).ctorName, 'zero');
    }
  });

  test('mixed explicit and wildcard arms select the explicit arm first in '
      'both source orders', () {
    const explicit = MatchCase('stTrap', 1, succZeroTerm);
    const wildcardArm = MatchCase(null, 0, zeroTerm);
    for (final cases in [
      [wildcardArm, explicit],
      [explicit, wildcardArm],
    ]) {
      expect(
        () => checkType(
          smallCtx(),
          TMatch(const TBound(0), null, cases),
          toyValue,
        ),
        returnsNormally,
      );

      final trap = eval(
        TMatch(const TConstr(smallId, 'stTrap', [zeroTerm]), null, cases),
        Env(const <Value>[], globals),
      );
      expect(trap, isA<VConstr>());
      expect((trap as VConstr).ctorName, 'succ');

      final num = eval(
        TMatch(const TConstr(smallId, 'stNum', [zeroTerm]), null, cases),
        Env(const <Value>[], globals),
      );
      expect(num, isA<VConstr>());
      expect((num as VConstr).ctorName, 'zero');
    }
  });

  test('a wildcard over indexed non-clashing constructors checks and reduces '
      'while clashing constructors are omitted', () {
    final ctx = Ctx(
      [
        const VData(idxId, <Value>[succZeroValue]),
      ],
      [const VNeutral(NVar(0), <Value>[])],
      globals,
    );
    const match = TMatch(TBound(0), null, [wildcard]);
    expect(() => checkType(ctx, match, toyValue), returnsNormally);

    const explicitOnly = TMatch(TBound(0), null, [
      MatchCase('iSucc', 1, zeroTerm),
    ]);
    expect(() => checkType(ctx, explicitOnly, toyValue), returnsNormally);

    final reduced = eval(
      const TMatch(TConstr(idxId, 'iSucc', [zeroTerm]), null, [wildcard]),
      Env(const <Value>[], globals),
    );
    expect(reduced, isA<VConstr>());
    expect((reduced as VConstr).ctorName, 'zero');
  });

  test('an explicit arm with the wrong binder count keeps MatchArmArity', () {
    const match = TMatch(TBound(0), null, [MatchCase('stTrap', 0, zeroTerm)]);
    expect(
      () => checkType(smallCtx(), match, toyValue),
      throwsA(
        isA<CheckerError>()
            .having((error) => error.kind, 'kind', 'MatchArmArity')
            .having(
              (error) => error.message,
              'message',
              'match arm "stTrap" binds 0 variables, the constructor has 1',
            ),
      ),
    );

    expect(
      () => eval(
        const TMatch(TConstr(smallId, 'stTrap', [zeroTerm]), null, [
          MatchCase('stTrap', 0, zeroTerm),
        ]),
        Env(const <Value>[], globals),
      ),
      throwsA(
        isA<CheckerError>()
            .having((error) => error.kind, 'kind', 'MatchArmArity')
            .having(
              (error) => error.message,
              'message',
              'match arm binds 0 variables but the constructor has 1',
            ),
      ),
    );
  });

  test(
    'an omitted constructor without a wildcard keeps NonExhaustiveMatch',
    () {
      const match = TMatch(TBound(0), null, [MatchCase('stTrap', 1, zeroTerm)]);
      expect(
        () => checkType(smallCtx(), match, toyValue),
        throwsA(
          isA<CheckerError>().having(
            (error) => error.kind,
            'kind',
            'NonExhaustiveMatch',
          ),
        ),
      );
    },
  );

  test('duplicate wildcard arms are rejected in checking and inference', () {
    const match = TMatch(TBound(0), null, [
      MatchCase(null, 0, zeroTerm),
      MatchCase(null, 0, zeroTerm),
    ]);
    for (final check in [
      () => checkType(smallCtx(), match, toyValue),
      () => inferType(smallCtx(), match),
    ]) {
      expect(
        check,
        throwsA(
          isA<CheckerError>()
              .having((error) => error.kind, 'kind', 'DuplicateWildcardArm')
              .having((error) => error.rule, 'rule', 'CORE 8.3'),
        ),
      );
    }
  });

  test('a wildcard arm with binders is rejected in checking, inference, and '
      'reduction', () {
    const match = TMatch(TBound(0), null, [MatchCase(null, 1, zeroTerm)]);
    for (final check in [
      () => checkType(smallCtx(), match, toyValue),
      () => inferType(smallCtx(), match),
    ]) {
      expect(
        check,
        throwsA(
          isA<CheckerError>()
              .having((error) => error.kind, 'kind', 'MatchArmArity')
              .having((error) => error.rule, 'rule', 'CORE 8.3')
              .having(
                (error) => error.message,
                'message',
                contains('wildcard match arm binds 1 variables'),
              ),
        ),
      );
    }
    expect(
      () => eval(
        const TMatch(TConstr(smallId, 'stTrap', [zeroTerm]), null, [
          MatchCase(null, 1, zeroTerm),
        ]),
        Env(const <Value>[], globals),
      ),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'MatchArmArity',
        ),
      ),
    );
  });

  test('a leading wildcard in a mixed null-motive match rejects a '
      'scrutinee-dependent inferred result', () {
    const match = TMatch(TBound(0), null, [
      MatchCase(null, 0, TConstr(eqId, 'refl', <Term>[toyType, TBound(0)])),
      MatchCase('zero', 0, zeroTerm),
    ]);
    expect(
      () => inferType(toyCtx(), match),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'NullMotiveDependentResult',
        ),
      ),
    );
  });

  test('the wildcard fixture artifact checks', () {
    final artifact = loadArtifact('test/fixtures/wildcard_match.export.json');
    final summary = checkArtifact(artifact);
    expect(summary.formatVersion, 3);
    expect(summary.fragment, 'min');
    expect(summary.declarations, 8);
    expect(summary.inductives, 4);
    expect(summary.definitions, 4);
    expect(summary.groups, 0);
  });
}
