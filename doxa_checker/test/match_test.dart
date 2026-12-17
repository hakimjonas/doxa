/// Null-motive checking and inference behavior.
library;

import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/checker.dart';
import 'package:doxa_checker/src/env.dart';
import 'package:doxa_checker/src/term.dart';
import 'package:doxa_checker/src/value.dart';
import 'package:test/test.dart';

void main() {
  late Globals globals;

  setUpAll(() {
    globals = loadArtifact('test/fixtures/toy.export.json').globals;
  });

  Ctx toyContext() => Ctx(
    [const VData('toy/Toy', <Value>[])],
    [const VNeutral(NVar(0), <Value>[])],
    globals,
  );

  const match = TMatch(TBound(0), null, [
    MatchCase('zero', 0, TProp()),
    MatchCase('succ', 1, TProp()),
  ]);

  test('a null-motive match in a checking position uses the expected type', () {
    expect(
      () => checkType(toyContext(), match, const VType(LConst(1))),
      returnsNormally,
    );
  });

  test('a checking-position arm is checked against the expected type', () {
    // Both arms have type Type 1. Checked against the expected Toy, the first
    // arm is rejected. A rule that inferred the first arm and reused its type
    // as the result would accept the match without consulting Toy, so this
    // negative discriminates the checking rule from the first-arm rule.
    const bad = TMatch(TBound(0), null, [
      MatchCase('zero', 0, TProp()),
      MatchCase('succ', 1, TProp()),
    ]);
    expect(
      () => checkType(toyContext(), bad, const VData('toy/Toy', <Value>[])),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'TypeMismatch',
        ),
      ),
    );
  });

  test('a null-motive match in an inferring position uses the first arm', () {
    expect(inferType(toyContext(), match), isA<VType>());
  });

  test('a dependent first-arm result is rejected', () {
    // In the succ arm the body is refl Toy p, whose inferred type is
    // Eq Toy p p. That type mentions the arm's pattern binder p, so it is
    // not a valid null-motive result.
    const dependent = TMatch(TBound(0), null, [
      MatchCase(
        'succ',
        1,
        TConstr('doxa_stdlib/stdlib/prelude/Eq', 'refl', [
          TData('toy/Toy', <Term>[]),
          TBound(0),
        ]),
      ),
      MatchCase('zero', 0, TProp()),
    ]);
    expect(
      () => inferType(toyContext(), dependent),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'NullMotiveDependentResult',
        ),
      ),
    );
  });

  test('an indexed inference-position match is rejected', () {
    const box = DataDecl(
      id: 'mod/Box',
      module: 'mod',
      params: <TelescopeEntry>[],
      indices: [TelescopeEntry(null, TData('mod/Nat', <Term>[]))],
      sort: TType(LConst(0)),
      ctors: <CtorDecl>[],
      paramsCovariant: <bool>[],
      fieldNames: <String>[],
    );
    final globals = Globals(
      defs: const <String, TopDef>{},
      data: {'mod/Box': box},
      ctors: const <String, Map<String, CtorDecl>>{},
      groups: const <String, Group>{},
    );
    final ctx = Ctx(
      const [
        VData('mod/Box', <Value>[VNeutral(NVar(0), <Value>[])]),
      ],
      const [VNeutral(NVar(0), <Value>[])],
      globals,
    );
    expect(
      () => inferType(
        ctx,
        const TMatch(TBound(0), null, [MatchCase('box', 0, TProp())]),
      ),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'NullMotiveInferPosition',
        ),
      ),
    );
  });
}
