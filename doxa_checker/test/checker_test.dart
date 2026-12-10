/// Checker smoke tests and the independence guard.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/artifact.dart' show decodeTerm;
import 'package:test/test.dart';

Map<String, Object?> _toy() =>
    jsonDecode(File('test/fixtures/toy.export.json').readAsStringSync())
        as Map<String, Object?>;

File _write(Map<String, Object?> artifact) {
  final file = File(
    '${Directory.systemTemp.createTempSync('doxa_checker-').path}/artifact.json',
  );
  file.writeAsStringSync(jsonEncode(artifact));
  return file;
}

void main() {
  test('the toy artifact checks', () {
    final artifact = loadArtifact('test/fixtures/toy.export.json');
    final summary = checkArtifact(artifact);
    expect(summary.fragment, 'toy-v1');
    expect(summary.declarations, 9);
    expect(summary.inductives, 4);
    expect(summary.definitions, 5);
    expect(summary.groups, 1);
  });

  test('the Acc.rect synthetic artifact checks', () {
    final artifact = loadArtifact('test/fixtures/acc_rect.export.json');
    final summary = checkArtifact(artifact);
    expect(summary.fragment, 'toy-v1');
    expect(summary.declarations, 5);
    expect(summary.inductives, 3);
    expect(summary.definitions, 2);
    expect(summary.groups, 0);
    expect(
      artifact.globals.data.containsKey('doxa_stdlib/stdlib/prelude/Acc'),
      isTrue,
    );
    expect(artifact.globals.defs.containsKey('acc_rect/accRectToy'), isTrue);
  });

  test('the stuck-recursor spine artifact checks', () {
    // vaddAssoc applies Vec.ind past its fixed spine. The pre-fix checker
    // duplicated the over-applied arguments on every stuck re-entry and
    // grew to 30 GiB; the fixture is the 13-declaration dependency closure.
    final artifact = loadArtifact(
      'test/fixtures/stuck_recursor_spine.json',
      root: '..',
    );
    final summary = checkArtifact(artifact);
    expect(summary.fragment, 'rational-v1');
    expect(summary.declarations, 13);
    expect(summary.inductives, 4);
    expect(summary.definitions, 9);
    expect(summary.groups, 0);
  });

  test('a core hash mismatch is rejected', () {
    final artifact = _toy();
    final manifest = artifact['manifest']! as Map<String, Object?>;
    manifest['coreSha256'] = '0' * 64;
    expect(
      () => loadArtifact(_write(artifact).path),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'CoreHashMismatch',
        ),
      ),
    );
  });

  test('--root skips the ambient prelude hash', () {
    expect(
      () => loadArtifact('test/fixtures/toy.export.json', root: '..'),
      returnsNormally,
    );
  });

  test('a corrupted module hash is rejected with --root', () {
    final artifact = _toy();
    final manifest = artifact['manifest']! as Map<String, Object?>;
    final modules =
        (manifest['modules']! as List<Object?>).cast<Map<String, Object?>>();
    final toy = modules.firstWhere((module) => module['id'] == 'toy');
    toy['sha256'] = '0' * 64;
    expect(
      () => loadArtifact(_write(artifact).path, root: '..'),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'ModuleHashMismatch',
        ),
      ),
    );
  });

  test('an unsupported capability is rejected', () {
    final artifact = _toy();
    final manifest = artifact['manifest']! as Map<String, Object?>;
    manifest['capabilities'] = [
      ...(manifest['capabilities']! as List<Object?>),
      'quotients',
    ];
    expect(
      () => loadArtifact(_write(artifact).path),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'UnsupportedCapability',
        ),
      ),
    );
  });

  test('an unsupported fragment is rejected', () {
    final artifact = _toy();
    final manifest = artifact['manifest']! as Map<String, Object?>;
    manifest['fragment'] = 'other-v1';
    expect(
      () => loadArtifact(_write(artifact).path),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'UnsupportedFragment',
        ),
      ),
    );
  });

  test('an unknown term tag is rejected', () {
    expect(
      () => decodeTerm({'tag': 'bogus'}),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'UnknownTermTag',
        ),
      ),
    );
  });

  test('the package has no kernel or tooling dependency', () {
    const forbidden = [
      'package:doxa/',
      'package:doxa_tooling/',
      'package:doxa_stdlib/',
      'package:rumil',
    ];
    final files = <File>[
      File('pubspec.yaml'),
      ...Directory('lib')
          .listSync(recursive: true)
          .whereType<File>()
          .where((file) => file.path.endsWith('.dart')),
      ...Directory('bin')
          .listSync(recursive: true)
          .whereType<File>()
          .where((file) => file.path.endsWith('.dart')),
    ];
    for (final file in files) {
      final text = file.readAsStringSync();
      for (final needle in forbidden) {
        expect(
          text,
          isNot(contains(needle)),
          reason: '${file.path} contains $needle',
        );
      }
    }
  });
}
