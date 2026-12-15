/// The standard-library examples check through the sibling CLI, the required
/// domain files exist, and the example README index matches the directory.
///
/// The test drives the CLI from the sibling `doxa_tooling/` checkout when one
/// is present. A standalone copy of the package has no checker, so the check
/// test is skipped there; the package itself declares no dependency on the
/// kernel or the tooling.
library;

import 'dart:io';

import 'package:test/test.dart';

const _requiredDomains = [
  'algebra.doxa',
  'bool.doxa',
  'eq.doxa',
  'eqb.doxa',
  'int.doxa',
  'list.doxa',
  'nat.doxa',
  'numberTheory.doxa',
  'option.doxa',
  'prop.doxa',
  'proofs.doxa',
  'rational.doxa',
  'sigma.doxa',
  'vec.doxa',
];

Set<String> _exampleFiles() =>
    Directory('example')
        .listSync()
        .whereType<File>()
        .map((file) => file.uri.pathSegments.last)
        .where((name) => name.endsWith('.doxa'))
        .toSet();

void main() {
  test('the required example domain files exist', () {
    for (final name in _requiredDomains) {
      expect(
        File('example/$name').existsSync(),
        isTrue,
        reason: 'missing example/$name',
      );
    }
  });

  test('the example README index matches the directory', () {
    final listed = <String>{};
    final row = RegExp(r'^\|\s*`([^`]+\.doxa)`\s*\|');
    for (final line in File('example/README.md').readAsLinesSync()) {
      final match = row.firstMatch(line);
      if (match != null) {
        listed.add(match.group(1)!);
      }
    }
    final actual = _exampleFiles();
    expect(
      actual.difference(listed),
      isEmpty,
      reason:
          'example files missing from example/README.md: ${actual.difference(listed)}',
    );
    expect(
      listed.difference(actual),
      isEmpty,
      reason:
          'example/README.md lists missing files: ${listed.difference(actual)}',
    );
  });

  test('every example checks through the sibling CLI', () async {
    final checker = File('../doxa_tooling/bin/doxa.dart');
    if (!checker.existsSync()) {
      markTestSkipped(
        'standalone package checkout: ../doxa_tooling/bin/doxa.dart is '
        'not present',
      );
      return;
    }
    final names = _exampleFiles().toList()..sort();
    for (final name in names) {
      final target = 'example/$name';
      final result = await Process.run(Platform.resolvedExecutable, [
        checker.path,
        'check',
        target,
      ]);
      final stdout = result.stdout.toString().trim();
      expect(
        result.exitCode,
        0,
        reason:
            'doxa check $target failed\n'
            'stdout:\n${result.stdout}\n'
            'stderr:\n${result.stderr}',
      );
      expect(
        stdout.startsWith('OK: '),
        isTrue,
        reason: 'doxa check $target did not print OK output:\n$stdout',
      );
    }
    // Each example is a fresh CLI process. The list has 18 files on
    // 2026-12-15; `rational.doxa` checks in about eleven seconds and the
    // full list took about fifty seconds here. The budget keeps the eight
    // minutes of the sibling stdlib location test for the slower CI runner.
  }, timeout: const Timeout(Duration(minutes: 8)));
}
