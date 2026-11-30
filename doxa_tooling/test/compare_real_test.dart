/// The real specification, trust manifest, and lock are stable, and the
/// command-line strict gate uses the right exit codes.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/audit.dart';
import 'package:doxa_tooling/src/compare.dart';
import 'package:doxa_tooling/src/export.dart';
import 'package:test/test.dart';

void main() {
  late Directory temp;
  late String specPath;
  late String trustPath;
  late String exportPath;

  setUpAll(() {
    temp = Directory.systemTemp.createTempSync('doxa-compare-real-');
    specPath = '../doxa_stdlib/lib/spec/statements.doxa';
    final source = SourceFile(
      filename: '../doxa_stdlib/lib/stdlib/rational.doxa',
      text: File('../doxa_stdlib/lib/stdlib/rational.doxa').readAsStringSync(),
    );
    final exported = exportFragment(
      root: source,
      allowedModules: rationalModules,
      fragmentName: 'rational-v1',
      outDir: temp,
    );
    exportPath = exported.path;
    trustPath = '${temp.path}/trust.json';
    final artifact = jsonDecode(exported.text) as Map<String, Object?>;
    final audit = auditArtifact(
      artifact: artifact,
      registryText: File('../docs/STATEMENTS.md').readAsStringSync(),
      registryPath: '../docs/STATEMENTS.md',
    );
    File(trustPath).writeAsStringSync(audit.text);
  });

  tearDownAll(() {
    if (temp.existsSync()) temp.deleteSync(recursive: true);
  });

  test('the real specification and lock are stable', () {
    final first = compareFiles(
      specPath: specPath,
      trustPath: trustPath,
      hashesPath: '${temp.path}/lock1.json',
      update: true,
    );
    final second = compareFiles(
      specPath: specPath,
      trustPath: trustPath,
      hashesPath: '${temp.path}/lock2.json',
      update: true,
    );
    expect(first.text, second.text);
    expect(
      File('${temp.path}/lock1.json').readAsStringSync(),
      File('${temp.path}/lock2.json').readAsStringSync(),
    );

    final committed = File('../docs/statement-hashes.json').readAsStringSync();
    expect(first.text, committed);

    final compared = compareFiles(
      specPath: specPath,
      trustPath: trustPath,
      hashesPath: '../docs/statement-hashes.json',
    );
    expect(compared.findings, isEmpty);
    expect(compared.counts['declarations'], 35);
    expect(compared.counts['statements'], 35);
    expect(compared.counts['matched'], 35);
    expect(compared.counts['mismatched'], 0);
    expect(compared.counts['stale'], 0);
    expect(compared.counts['extra'], 0);
    expect(compared.counts['missingStatements'], 0);

    final specText = File(specPath).readAsStringSync();
    expect(RegExp(r'_statement: Prop').allMatches(specText), hasLength(33));
    expect(RegExp(r'_statement: Type').allMatches(specText), hasLength(2));
    expect(specText, isNot(contains('bezoutPair_statement')));
  });

  test('--strict exits 1 only when findings are present', () async {
    final badLock = File('${temp.path}/bad-lock.json');
    final lock =
        jsonDecode(File('../docs/statement-hashes.json').readAsStringSync())
            as Map<String, Object?>;
    final declarations = Map<String, Object?>.of(
      lock['declarations']! as Map<String, Object?>,
    );
    declarations['doxa_stdlib/stdlib/proofs/divAddMod'] = 'b' * 64;
    lock['declarations'] = declarations;
    badLock.writeAsStringSync(jsonEncode(lock));

    final clean = await Process.run(Platform.resolvedExecutable, [
      'run',
      'bin/doxa.dart',
      'compare',
      '--spec',
      specPath,
      '--trust',
      trustPath,
      '--hashes',
      '../docs/statement-hashes.json',
      '--export',
      exportPath,
      '--strict',
    ]);
    expect(clean.exitCode, 0, reason: clean.stderr as String);
    expect(clean.stdout, contains('matched 35'));

    final reportOnly = await Process.run(Platform.resolvedExecutable, [
      'run',
      'bin/doxa.dart',
      'compare',
      '--spec',
      specPath,
      '--trust',
      trustPath,
      '--hashes',
      badLock.path,
      '--export',
      exportPath,
    ]);
    expect(reportOnly.exitCode, 0, reason: reportOnly.stderr as String);
    expect(reportOnly.stdout, contains('stale-lock'));

    final strict = await Process.run(Platform.resolvedExecutable, [
      'run',
      'bin/doxa.dart',
      'compare',
      '--spec',
      specPath,
      '--trust',
      trustPath,
      '--hashes',
      badLock.path,
      '--export',
      exportPath,
      '--strict',
    ]);
    expect(strict.exitCode, 1, reason: strict.stderr as String);

    final usage = await Process.run(Platform.resolvedExecutable, [
      'run',
      'bin/doxa.dart',
      'compare',
      '--trust',
      trustPath,
      '--hashes',
      '../docs/statement-hashes.json',
    ]);
    expect(usage.exitCode, 2);
    expect(usage.stderr, contains('Usage: doxa'));
  });
}
