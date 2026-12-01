/// Null-motive checking and inference behavior.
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
      () => checkType(toyContext(), match, const VType(1)),
      returnsNormally,
    );
  });

  test('a null-motive match in an inferring position uses the first arm', () {
    expect(inferType(toyContext(), match), isA<VType>());
  });
}
