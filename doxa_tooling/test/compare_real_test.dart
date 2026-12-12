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
      exportPath: exportPath,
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
    expect(compared.counts['declarations'], 55);
    expect(compared.counts['statements'], 55);
    expect(compared.counts['matched'], 55);
    expect(compared.counts['mismatched'], 0);
    expect(compared.counts['stale'], 0);
    expect(compared.counts['extra'], 0);
    expect(compared.counts['missingStatements'], 0);

    final specText = File(specPath).readAsStringSync();
    expect(RegExp(r'_statement: Prop').allMatches(specText), hasLength(42));
    expect(RegExp(r'_statement: Type').allMatches(specText), hasLength(13));
    expect(specText, isNot(contains('bezoutPair_statement')));
  }, timeout: const Timeout(Duration(minutes: 3)));

  test(
    'the export path resolves from the trust manifest and the override',
    () async {
      final trustDir = Directory('${temp.path}/trust-dir')..createSync();
      final exportDir = Directory('${temp.path}/export-dir')..createSync();
      final exportCopy = File('${exportDir.path}/export.json')
        ..writeAsStringSync(File(exportPath).readAsStringSync());
      final trust =
          jsonDecode(File(trustPath).readAsStringSync())
              as Map<String, Object?>;
      final export = Map<String, Object?>.of(
        trust['export']! as Map<String, Object?>,
      );
      export['path'] = exportCopy.path;
      trust['export'] = export;
      final trustCopy = File('${trustDir.path}/trust.json')
        ..writeAsStringSync(jsonEncode(trust));

      final fromManifest = compareFiles(
        specPath: specPath,
        trustPath: trustCopy.path,
        hashesPath: '../docs/statement-hashes.json',
      );
      expect(fromManifest.findings, isEmpty);
      expect(fromManifest.counts['matched'], 55);

      final cli = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa.dart',
        'compare',
        '--spec',
        specPath,
        '--trust',
        trustCopy.path,
        '--hashes',
        '../docs/statement-hashes.json',
        '--strict',
      ]);
      expect(cli.exitCode, 0, reason: cli.stderr as String);
      expect(cli.stdout, contains('matched 55'));

      export['path'] = '${trustDir.path}/missing.json';
      trust['export'] = export;
      trustCopy.writeAsStringSync(jsonEncode(trust));
      expect(
        () => compareFiles(
          specPath: specPath,
          trustPath: trustCopy.path,
          hashesPath: '../docs/statement-hashes.json',
        ),
        throwsA(
          isA<CompareError>().having(
            (error) => error.kind,
            'kind',
            'CompareExportNotFound',
          ),
        ),
      );

      final overridden = compareFiles(
        specPath: specPath,
        trustPath: trustCopy.path,
        hashesPath: '../docs/statement-hashes.json',
        exportPath: exportCopy.path,
      );
      expect(overridden.findings, isEmpty);
      expect(overridden.counts['matched'], 55);

      export.remove('path');
      trust['export'] = export;
      trustCopy.writeAsStringSync(jsonEncode(trust));
      File(
        '${trustDir.path}/export.json',
      ).writeAsStringSync(File(exportPath).readAsStringSync());
      final sibling = compareFiles(
        specPath: specPath,
        trustPath: trustCopy.path,
        hashesPath: '../docs/statement-hashes.json',
      );
      expect(sibling.findings, isEmpty);
      expect(sibling.counts['matched'], 55);
    },
    timeout: const Timeout(Duration(minutes: 3)),
  );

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
    expect(clean.stdout, contains('matched 55'));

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
  }, timeout: const Timeout(Duration(minutes: 3)));
}
