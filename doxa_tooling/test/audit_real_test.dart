/// The real registry and rational export must audit with no findings.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/audit.dart';
import 'package:doxa_tooling/src/export.dart';
import 'package:test/test.dart';

void main() {
  test('the real registry and export have no findings', () {
    final dir = Directory.systemTemp.createTempSync('doxa-audit-real-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final source = SourceFile(
      filename: '../doxa_stdlib/lib/stdlib/rational.doxa',
      text: File('../doxa_stdlib/lib/stdlib/rational.doxa').readAsStringSync(),
    );
    final exported = exportFragment(
      root: source,
      allowedModules: rationalModules,
      fragmentName: 'rational-v1',
      outDir: dir,
    );
    final artifact = jsonDecode(exported.text) as Map<String, Object?>;
    final result = auditArtifact(
      artifact: artifact,
      registryText: File('../docs/STATEMENTS.md').readAsStringSync(),
      registryPath: '../docs/STATEMENTS.md',
    );

    expect(result.findings, isEmpty);
    expect(result.entryCount, 15);
    expect(result.surface['declarations'], 638);
    expect(result.surface['modules'], 24);
    expect(result.surface['groups'], 35);
    expect(result.surface['derivedRecursors'], 51);
    expect(result.surface['opaque'], 0);
    expect(result.surface['quotient'], 0);
    expect(result.surface['sprop'], 0);
    expect(result.surface['maxClosureSize'], 294);

    final entries =
        (result.manifest['entries']! as List<Object?>)
            .cast<Map<String, Object?>>();
    final entry13 = entries.firstWhere((entry) => entry['number'] == 13);
    final declarations =
        (entry13['declarations']! as List<Object?>)
            .cast<Map<String, Object?>>();
    final ids = [for (final declaration in declarations) declaration['id']];
    expect(ids, contains('doxa_stdlib/stdlib/rational/_impl_Ring_Rat'));
    expect(ids, contains('doxa_stdlib/stdlib/rational/_impl_CommRing_Rat'));
    expect(entry13['humanStatement'], contains('ratMultiply ratOne x = x'));

    final entry14 = entries.firstWhere((entry) => entry['number'] == 14);
    final entry14Declarations =
        (entry14['declarations']! as List<Object?>)
            .cast<Map<String, Object?>>();
    final entry14Ids = [
      for (final declaration in entry14Declarations) declaration['id'],
    ];
    expect(
      entry14Ids,
      containsAll(<String>[
        'doxa_stdlib/stdlib/algebraVec/vaddNegateLeft',
        'doxa_stdlib/stdlib/algebraVec/vaddNegateRight',
        'doxa_stdlib/stdlib/algebraVec/vaddComm',
        'doxa_stdlib/stdlib/algebraVec/vaddCommRing',
      ]),
    );
  });
}
