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
    expect(result.entryCount, 13);
    expect(result.surface['declarations'], 420);
    expect(result.surface['modules'], 11);
    expect(result.surface['groups'], 28);
    expect(result.surface['derivedRecursors'], 39);
    expect(result.surface['opaque'], 0);
    expect(result.surface['quotient'], 0);
    expect(result.surface['sprop'], 0);
    expect(result.surface['maxClosureSize'], 279);
  });
}
