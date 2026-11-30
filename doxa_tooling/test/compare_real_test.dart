/// The real trust manifest, lock update, and committed lock are stable.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/audit.dart';
import 'package:doxa_tooling/src/compare.dart';
import 'package:doxa_tooling/src/export.dart';
import 'package:test/test.dart';

void main() {
  test('the real trust manifest and lock are stable', () {
    final dir = Directory.systemTemp.createTempSync('doxa-compare-real-');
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
    final audit = auditArtifact(
      artifact: artifact,
      registryText: File('../docs/STATEMENTS.md').readAsStringSync(),
      registryPath: '../docs/STATEMENTS.md',
    );

    final first = compareArtifact(
      trust: audit.manifest,
      lockText: null,
      lockPath: '${dir.path}/lock1.json',
      update: true,
    );
    final second = compareArtifact(
      trust: audit.manifest,
      lockText: null,
      lockPath: '${dir.path}/lock2.json',
      update: true,
    );
    expect(first.text, second.text);
    expect(
      File('${dir.path}/lock1.json').readAsStringSync(),
      File('${dir.path}/lock2.json').readAsStringSync(),
    );

    final committed = File('../docs/statement-hashes.json').readAsStringSync();
    expect(first.text, committed);

    final compared = compareArtifact(
      trust: audit.manifest,
      lockText: committed,
      lockPath: '../docs/statement-hashes.json',
    );
    expect(compared.findings, isEmpty);
    expect(compared.counts['locked'], 35);
    expect(compared.counts['matched'], 35);
    expect(compared.counts['mismatched'], 0);
    expect(compared.counts['missing'], 0);
    expect(compared.counts['unlocked'], 0);
  });
}
