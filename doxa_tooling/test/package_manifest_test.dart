/// Generic multi-root export and the package-wide standard-library manifest.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/audit.dart';
import 'package:doxa_tooling/src/export.dart';
import 'package:doxa_tooling/src/trust.dart';
import 'package:test/test.dart';

const _stdlibCoreSha256 =
    '47fa6f99c8156c349164d754def0f8336d1648f18aac2921005746029cf7afc0';
const _stdlibExportSha256 =
    '6ca9a7fefff6200bca26f2b4520ff1802dee2f6e5b932990fa7cc2f8c2e314a1';
const _stdlibManifestSha256 =
    '02b8a57f8c2378c59db84d1b7e50e9dd4e3fa8218e09382e772eef0e0ee34295';

const _facadeIds = [
  'doxa_stdlib/stdlib/Algebra/package',
  'doxa_stdlib/stdlib/Bool/package',
  'doxa_stdlib/stdlib/Eq/package',
  'doxa_stdlib/stdlib/Eqb/package',
  'doxa_stdlib/stdlib/Int/package',
  'doxa_stdlib/stdlib/List/package',
  'doxa_stdlib/stdlib/Nat/package',
  'doxa_stdlib/stdlib/Option/package',
  'doxa_stdlib/stdlib/Proofs/package',
  'doxa_stdlib/stdlib/Prop/package',
  'doxa_stdlib/stdlib/Rational/package',
  'doxa_stdlib/stdlib/Sigma/package',
  'doxa_stdlib/stdlib/Vec/package',
];

Map<String, Object?> _json(String text) =>
    jsonDecode(text) as Map<String, Object?>;

String _sha256Text(String text) => sha256.convert(utf8.encode(text)).toString();

Map<String, Object?> _manifestOf(Map<String, Object?> artifact) =>
    artifact['manifest']! as Map<String, Object?>;

List<Map<String, Object?>> _coreDeclarations(Map<String, Object?> artifact) {
  final core = artifact['core']! as Map<String, Object?>;
  return (core['declarations']! as List<Object?>).cast<Map<String, Object?>>();
}

void main() {
  group('generic multi-root export', () {
    test('files and directories export deterministically', () {
      final temp = Directory.systemTemp.createTempSync('doxa-generic-');
      addTearDown(() => temp.deleteSync(recursive: true));
      final lib = Directory('${temp.path}/lib')..createSync();
      final nested = Directory('${lib.path}/Nested')..createSync();
      File('${lib.path}/base.doxa').writeAsStringSync('''
data Base : Type {
  base : Base;
}

val baseValue : Base := base
''');
      File('${nested.path}/extra.doxa').writeAsStringSync('''
import "../base.doxa"

val baseCopy : Base := baseValue
''');
      final basePath = '${lib.path}/base.doxa';
      final extraPath = '${nested.path}/extra.doxa';
      final outDir = Directory('${temp.path}/out')..createSync();

      final forward = exportRootPaths(
        paths: [basePath, extraPath],
        fragmentName: 'custom-fragment',
        outDir: outDir,
      );
      final reverse = exportRootPaths(
        paths: [extraPath, basePath],
        fragmentName: 'custom-fragment',
        outDir: Directory('${temp.path}/out2'),
      );
      final directory = exportRootPaths(
        paths: [lib.path],
        fragmentName: 'custom-fragment',
        outDir: Directory('${temp.path}/out3'),
      );
      final again = exportRootPaths(
        paths: [lib.path],
        fragmentName: 'custom-fragment',
        outDir: Directory('${temp.path}/out4'),
      );

      expect(forward.declarationCount, 5);
      expect(forward.text, reverse.text);
      expect(directory.text, forward.text);
      expect(again.text, directory.text);
      expect(forward.coreSha256, reverse.coreSha256);
      final artifact = _json(forward.text);
      final manifest = _manifestOf(artifact);
      expect(manifest['fragment'], 'custom-fragment');
      expect(
        (manifest['modules']! as List<Object?>)
            .cast<Map<String, Object?>>()
            .map((module) => module['id']),
        ([
          moduleIdForPath(basePath),
          moduleIdForPath(extraPath),
          preludeModuleId,
        ]..sort()),
      );
    });

    test('an empty fragment name is rejected by the API', () {
      final temp = Directory.systemTemp.createTempSync('doxa-generic-empty-');
      addTearDown(() => temp.deleteSync(recursive: true));
      final file = File('${temp.path}/one.doxa')
        ..writeAsStringSync('val one := Type\n');
      expect(
        () => exportRootPaths(
          paths: [file.path],
          fragmentName: '',
          outDir: Directory('${temp.path}/out'),
          write: false,
        ),
        throwsA(
          isA<ExportError>().having(
            (error) => error.kind,
            'kind',
            'ExportInvalidFragment',
          ),
        ),
      );
    });

    test(
      'the CLI accepts multiple files and rejects empty fragments',
      () async {
        final temp = Directory.systemTemp.createTempSync('doxa-generic-cli-');
        addTearDown(() => temp.deleteSync(recursive: true));
        final lib = Directory('${temp.path}/lib')..createSync();
        File('${lib.path}/first.doxa').writeAsStringSync('''
data First : Type {
  first : First;
}
''');
        File('${lib.path}/second.doxa').writeAsStringSync('''
import "first.doxa"

val made : First := first
''');
        final out = '${temp.path}/out';

        final ok = await Process.run(Platform.resolvedExecutable, [
          'run',
          'bin/doxa.dart',
          'export',
          '--out',
          out,
          '--fragment',
          'cli-fragment',
          '${lib.path}/first.doxa',
          '${lib.path}/second.doxa',
        ]);
        expect(ok.exitCode, 0, reason: '${ok.stderr}');
        final artifact = _json(File('$out/export.json').readAsStringSync());
        final manifest = _manifestOf(artifact);
        expect(manifest['fragment'], 'cli-fragment');
        expect(_coreDeclarations(artifact), hasLength(4));

        final empty = await Process.run(Platform.resolvedExecutable, [
          'run',
          'bin/doxa.dart',
          'export',
          '--out',
          out,
          '--fragment',
          '',
          '${lib.path}/first.doxa',
        ]);
        expect(empty.exitCode, 2);
        expect(empty.stderr, contains('ExportInvalidFragment'));

        final missingName = await Process.run(Platform.resolvedExecutable, [
          'run',
          'bin/doxa.dart',
          'export',
          '--out',
          out,
          '--fragment',
        ]);
        expect(missingName.exitCode, 2);
        expect(missingName.stderr, contains('ExportInvalidFragment'));
      },
    );
  });

  group('package-wide standard-library artifact', () {
    late Directory temp;
    late ExportResult exported;
    late Map<String, Object?> artifact;
    late Map<String, Object?> manifest;

    setUpAll(() {
      temp = Directory.systemTemp.createTempSync('doxa-package-');
      exported = exportRootPaths(
        paths: ['../doxa_stdlib/lib/stdlib'],
        fragmentName: 'stdlib',
        outDir: temp,
      );
      artifact = _json(exported.text);
      manifest = _manifestOf(artifact);
    });

    tearDownAll(() {
      if (temp.existsSync()) temp.deleteSync(recursive: true);
    });

    test(
      'exports 38 modules, 641 declarations, and declaration-free facades',
      () {
        expect(exported.declarationCount, 641);
        expect(manifest['fragment'], 'stdlib');
        expect(manifest['coreSha256'], _stdlibCoreSha256);
        expect(exported.coreSha256, _stdlibCoreSha256);
        expect(_sha256Text(exported.text), _stdlibExportSha256);
        expect(manifest['modules'], hasLength(38));
        expect(manifest['groups'], hasLength(36));
        expect(
          _coreDeclarations(
            artifact,
          ).any((declaration) => declaration.containsKey('fieldNames')),
          isFalse,
        );
        expect(
          (manifest['skipped']! as List<Object?>)
              .cast<Map<String, Object?>>()
              .where((record) => record['reason'] == 'derived-recursor'),
          hasLength(53),
        );
        expect(
          (manifest['skipped']! as List<Object?>)
              .cast<Map<String, Object?>>()
              .where((record) => record['reason'] == 'module-outside-fragment'),
          isEmpty,
        );

        final declarations = _coreDeclarations(artifact);
        expect(
          declarations.where(
            (declaration) => declaration['kind'] == 'inductive',
          ),
          hasLength(28),
        );
        expect(
          declarations.where(
            (declaration) => declaration['kind'] == 'definition',
          ),
          hasLength(613),
        );
        final ids = {for (final declaration in declarations) declaration['id']};
        expect(ids, contains('doxa_stdlib/stdlib/option/Option'));
        expect(ids, contains('doxa_stdlib/stdlib/option/optionMap'));
        expect(ids, contains('doxa_stdlib/stdlib/option/getOrElse'));

        final moduleRecords =
            (manifest['modules']! as List<Object?>)
                .cast<Map<String, Object?>>();
        final moduleIds = {
          for (final module in moduleRecords) module['id'] as String,
        };
        for (final facade in _facadeIds) {
          expect(moduleIds, contains(facade));
          expect(
            declarations.where(
              (declaration) =>
                  (declaration['id'] as String).startsWith('$facade/'),
            ),
            isEmpty,
            reason: facade,
          );
          final record = moduleRecords.firstWhere(
            (module) => module['id'] == facade,
          );
          final source = File(
            '../doxa_stdlib/lib/stdlib/${facade.substring('doxa_stdlib/stdlib/'.length)}.doxa',
          );
          expect(
            record['sha256'],
            sha256.convert(source.readAsBytesSync()).toString(),
            reason: facade,
          );
        }
        final prelude = moduleRecords.firstWhere(
          (module) => module['id'] == preludeModuleId,
        );
        expect(prelude['path'], preludeSourcePath);
        expect(prelude['sha256'], _sha256Text(preludeSource));
      },
    );

    test(
      'module records and graph include facade imports and prelude edges',
      () {
        final graph = manifest['graph']! as Map<String, Object?>;
        final modules = (graph['modules']! as Map<String, Object?>).map(
          (key, value) =>
              MapEntry(key, (value as List<Object?>).cast<String>()),
        );
        expect(modules, hasLength(38));
        expect(modules[preludeModuleId], isEmpty);
        expect(modules['doxa_stdlib/stdlib/option'], [preludeModuleId]);
        expect(modules['doxa_stdlib/stdlib/Algebra/package'], [
          'doxa_stdlib/stdlib/algebra',
          'doxa_stdlib/stdlib/algebraBool',
          'doxa_stdlib/stdlib/algebraInt',
          'doxa_stdlib/stdlib/algebraVec',
          'doxa_stdlib/stdlib/prelude',
          'doxa_stdlib/stdlib/rational',
        ]);
        expect(modules['doxa_stdlib/stdlib/Eqb/package'], [
          'doxa_stdlib/stdlib/eqb',
          'doxa_stdlib/stdlib/eqbInstances',
          'doxa_stdlib/stdlib/prelude',
        ]);
        for (final facade in _facadeIds) {
          expect(modules[facade], contains(preludeModuleId), reason: facade);
        }
        final edges = (graph['edges']! as Map<String, Object?>).map(
          (key, value) =>
              MapEntry(key, (value as List<Object?>).cast<String>()),
        );
        expect(edges, hasLength(641));
      },
    );

    test('the checked-in trust manifest regenerates with 641 records', () {
      final built = buildTrustManifestFile(exportPath: exported.path);
      final again = buildTrustManifestFile(exportPath: exported.path);
      final checkedInText =
          File('../docs/trust/stdlib.json').readAsStringSync();
      expect(built.declarationCount, 641);
      expect(built.fragment, 'stdlib');
      expect(built.manifest['coreSha256'], _stdlibCoreSha256);
      expect(built.text, again.text);
      expect(built.text, checkedInText);
      expect(_sha256Text(checkedInText), _stdlibManifestSha256);
      expect(checkedInText.contains(temp.path), isFalse);
      expect(checkedInText.contains(Directory.current.absolute.path), isFalse);

      final verified = verifyTrustManifestFile(
        exportPath: exported.path,
        manifestPath: '../docs/trust/stdlib.json',
      );
      expect(verified.declarationCount, 641);
      expect(verified.text, checkedInText);
      final checkedIn = _json(checkedInText);
      expect(checkedIn['fragment'], 'stdlib');
      expect(checkedIn['declarations'], hasLength(641));
    });

    test('the package-wide audit has 15 entries and no findings', () {
      final result = auditArtifact(
        artifact: artifact,
        registryText: File('../docs/STATEMENTS.md').readAsStringSync(),
        registryPath: '../docs/STATEMENTS.md',
      );
      expect(result.findings, isEmpty);
      expect(result.entryCount, 15);
      expect(result.surface['declarations'], 641);
      expect(result.surface['modules'], 38);
      expect(result.surface['groups'], 36);
      expect(result.surface['derivedRecursors'], 53);
      expect(result.surface['opaque'], 0);
      expect(result.surface['quotient'], 0);
      expect(result.surface['sprop'], 0);
      expect(result.surface['maxClosureSize'], 294);
      expect(result.manifest['groups'], hasLength(36));
    });
  });
}
