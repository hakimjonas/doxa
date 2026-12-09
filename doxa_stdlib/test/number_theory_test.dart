/// The Int/Rat bridge for the number-theory layer type-checks with the Doxa
/// CLI.
///
/// The bridge lives in `test/number_theory_rat.doxa` and imports both
/// `rational.doxa` and `natTheory.doxa`. The Nat-specific function is now
/// `squareNat`, so the former top-level collision is gone; the file stays
/// separate to keep the number-theory module free of the rational dependency.
/// The test drives the sibling `doxa_tooling` checkout when it is present.
library;

import 'dart:io';

import 'package:test/test.dart';

void main() {
  test('the Int/Rat bridge checks', () async {
    final checker = File('../doxa_tooling/bin/doxa.dart');
    if (!checker.existsSync()) {
      markTestSkipped(
        'standalone package checkout: ../doxa_tooling/bin/doxa.dart is '
        'not present',
      );
      return;
    }
    final result = await Process.run(Platform.resolvedExecutable, [
      checker.path,
      'check',
      'test/number_theory_rat.doxa',
    ]);
    expect(
      result.exitCode,
      0,
      reason:
          'doxa check test/number_theory_rat.doxa failed\n'
          'stdout:\n${result.stdout}\n'
          'stderr:\n${result.stderr}',
    );
  }, timeout: const Timeout(Duration(minutes: 2)));
}
