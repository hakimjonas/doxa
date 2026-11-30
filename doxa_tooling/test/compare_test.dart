/// The statement lock comparison: matches, changes, missing and unlocked
/// declarations, malformed locks, update determinism, and exit codes.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa_tooling/src/compare.dart';
import 'package:test/test.dart';

String _hash(String digit) => digit * 64;

Map<String, Object?> _declaration(String id, String hash) => {
  'id': id,
  'kind': 'val',
  'statementHash': hash,
};

Map<String, Object?> _entry(
  int number,
  List<Map<String, Object?>> declarations,
) => {
  'number': number,
  'title': 'Synthetic entry',
  'declarations': declarations,
  'source': 'Synthetic source.',
  'humanStatement': 'Synthetic statement.',
  'trustNotes': 'None.',
  'docsEntry': 'Synthetic docs.',
  'dependsOn': <Object?>[],
  'checks': {
    'declarationsResolved': true,
    'dependenciesInClosure': true,
    'trustSurfaceClean': true,
  },
};

Map<String, Object?> _trust(List<Map<String, Object?>> entries) => {
  'formatVersion': 1,
  'export': {
    'fragment': 'test-v1',
    'coreSha256': '0' * 64,
    'compiler': {'name': 'doxa', 'version': 'test'},
  },
  'entries': entries,
};

String _lock(
  Map<String, String> declarations, {
  String fragment = 'test-v1',
  int formatVersion = 1,
}) => jsonEncode({
  'formatVersion': formatVersion,
  'fragment': fragment,
  'declarations': declarations,
});

CompareResult _compare(
  Map<String, Object?> trust,
  String? lock, {
  String? lockPath,
  bool update = false,
}) => compareArtifact(
  trust: trust,
  lockText: lock,
  lockPath: lockPath,
  update: update,
);

void main() {
  group('comparison', () {
    test('a clean lock matches every declaration', () {
      final trust = _trust([
        _entry(1, [
          _declaration('mod/a', _hash('a')),
          _declaration('mod/b', _hash('b')),
        ]),
      ]);
      final result = _compare(
        trust,
        _lock({'mod/a': _hash('a'), 'mod/b': _hash('b')}),
      );

      expect(result.findings, isEmpty);
      expect(result.counts, {
        'locked': 2,
        'matched': 2,
        'mismatched': 0,
        'missing': 0,
        'unlocked': 0,
      });
      expect(result.summary, contains('locked 2, matched 2'));
      expect(result.summary, contains('findings: none'));
    });

    test('a changed hash is a mismatch', () {
      final trust = _trust([
        _entry(1, [_declaration('mod/a', _hash('a'))]),
      ]);
      final result = _compare(trust, _lock({'mod/a': _hash('b')}));

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'mismatch');
      expect(result.findings.single['id'], 'mod/a');
      expect(result.findings.single['locked'], _hash('b'));
      expect(result.findings.single['actual'], _hash('a'));
      expect(result.counts['mismatched'], 1);
      expect(result.counts['matched'], 0);
    });

    test('a trust declaration with no lock entry is unlocked', () {
      final trust = _trust([
        _entry(1, [_declaration('mod/a', _hash('a'))]),
      ]);
      final result = _compare(trust, _lock({'mod/b': _hash('b')}));

      expect(result.findings.map((finding) => finding['kind']).toSet(), {
        'unlocked',
        'missing',
      });
      expect(
        result.findings.firstWhere(
          (finding) => finding['kind'] == 'unlocked',
        )['id'],
        'mod/a',
      );
      expect(result.counts['unlocked'], 1);
      expect(result.counts['missing'], 1);
    });

    test('a lock entry not in the trust manifest is missing', () {
      final trust = _trust([
        _entry(1, [_declaration('mod/a', _hash('a'))]),
      ]);
      final result = _compare(
        trust,
        _lock({'mod/a': _hash('a'), 'mod/extra': _hash('c')}),
      );

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'missing');
      expect(result.findings.single['id'], 'mod/extra');
      expect(result.counts['missing'], 1);
      expect(result.counts['locked'], 2);
    });

    test('a malformed lock is an unparsable finding', () {
      final trust = _trust([
        _entry(1, [_declaration('mod/a', _hash('a'))]),
      ]);
      final result = _compare(trust, '{');

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'unparsable');
      expect(result.counts['locked'], 0);
    });

    test('a lock for another fragment is unparsable', () {
      final trust = _trust([
        _entry(1, [_declaration('mod/a', _hash('a'))]),
      ]);
      final result = _compare(
        trust,
        _lock({'mod/a': _hash('a')}, fragment: 'other-v1'),
      );

      expect(result.findings.single['kind'], 'unparsable');
      expect(result.findings.single['message'], contains('fragment'));
    });
  });

  group('update and exit codes', () {
    test('update is deterministic and sorts declarations by id', () {
      final trust = _trust([
        _entry(1, [
          _declaration('mod/b', _hash('b')),
          _declaration('mod/a', _hash('a')),
        ]),
      ]);
      final first = _compare(trust, null, update: true);
      final second = _compare(trust, null, update: true);

      expect(first.text, second.text);
      expect(first.updated, isTrue);
      final decoded = jsonDecode(first.text) as Map<String, Object?>;
      final declarations = decoded['declarations']! as Map<String, Object?>;
      expect(declarations.keys.toList(), ['mod/a', 'mod/b']);
      expect(first.counts['locked'], 2);

      final compared = _compare(trust, first.text);
      expect(compared.findings, isEmpty);
    });

    test('--strict exits 1 only when findings are present', () async {
      final temp = Directory.systemTemp.createTempSync('doxa-compare-cli-');
      addTearDown(() => temp.deleteSync(recursive: true));

      final trustFile = File('${temp.path}/trust.json')..writeAsStringSync(
        jsonEncode(
          _trust([
            _entry(1, [_declaration('mod/a', _hash('a'))]),
          ]),
        ),
      );
      final cleanLock = File('${temp.path}/clean.json')
        ..writeAsStringSync(_lock({'mod/a': _hash('a')}));
      final changedLock = File('${temp.path}/changed.json')
        ..writeAsStringSync(_lock({'mod/a': _hash('b')}));

      final clean = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa.dart',
        'compare',
        '--trust',
        trustFile.path,
        '--hashes',
        cleanLock.path,
        '--strict',
      ]);
      expect(clean.exitCode, 0, reason: clean.stderr as String);
      expect(clean.stdout, contains('findings: none'));

      final reportOnly = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa.dart',
        'compare',
        '--trust',
        trustFile.path,
        '--hashes',
        changedLock.path,
      ]);
      expect(reportOnly.exitCode, 0, reason: reportOnly.stderr as String);
      expect(reportOnly.stdout, contains('mismatch'));

      final strict = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa.dart',
        'compare',
        '--trust',
        trustFile.path,
        '--hashes',
        changedLock.path,
        '--strict',
      ]);
      expect(strict.exitCode, 1, reason: strict.stderr as String);

      final usage = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa.dart',
        'compare',
        '--trust',
        trustFile.path,
      ]);
      expect(usage.exitCode, 2);
      expect(usage.stderr, contains('Usage: doxa'));
    });
  });
}
