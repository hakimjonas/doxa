/// The statement comparator: hashes, conversion, findings, update
/// determinism, and the lock format.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/compare.dart';
import 'package:test/test.dart';

const _specPath = '/tmp/opencode/doxa-spec/statements.doxa';
const _hashA =
    'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa';
const _hashB =
    'bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb';

Map<String, Object?> _trust(Map<String, String> declarations) => {
  'formatVersion': 1,
  'export': {
    'fragment': 'test-v1',
    'coreSha256': '0' * 64,
    'compiler': {'name': 'doxa', 'version': 'test'},
  },
  'entries': [
    {
      'number': 1,
      'checks': {'declarationsResolved': true},
      'declarations': [
        for (final entry in declarations.entries)
          {'id': entry.key, 'kind': 'val', 'statementHash': entry.value},
      ],
    },
  ],
};

StatementSpec _statement(
  String declarationName,
  String hash, {
  Term? body,
  String sort = 'Prop',
}) => StatementSpec(
  name: '${declarationName}_statement',
  declarationName: declarationName,
  sort: sort,
  hash: hash,
  body: body ?? const TProp(),
);

Map<String, Object?> _projectionPiJson(String field) => {
  'tag': 'pi',
  'icit': 'explicit',
  'domain': {'tag': 'data', 'id': 'mod/Rec', 'args': <Object?>[]},
  'codomain': {
    'tag': 'proj',
    'expr': {'tag': 'bound', 'index': 0},
    'field': field,
  },
};

Term _projectionPi(String field) =>
    TPi(const TData('Rec', <Term>[]), TProj(const TBound(0), field));

Map<String, Object?> _natMatchPiJson() => {
  'tag': 'pi',
  'icit': 'explicit',
  'domain': {'tag': 'data', 'id': 'mod/Nat', 'args': <Object?>[]},
  'codomain': {
    'tag': 'match',
    'scrutinee': {'tag': 'bound', 'index': 0},
    'motive': null,
    'cases': [
      {
        'ctor': 'zero',
        'nBinders': 0,
        'body': {
          'tag': 'ctor',
          'data': 'mod/Nat',
          'name': 'zero',
          'args': <Object?>[],
        },
      },
      {
        'ctor': 'succ',
        'nBinders': 1,
        'body': {'tag': 'bound', 'index': 0},
      },
    ],
  },
};

Term _natMatchPi({bool succZeroArm = false}) => TPi(
  const TData('Nat', <Term>[]),
  TMatch(const TBound(0), null, [
    TMatchCase(
      'zero',
      0,
      succZeroArm
          ? const TConstr('Nat', 'succ', [TConstr('Nat', 'zero', <Term>[])])
          : const TConstr('Nat', 'zero', <Term>[]),
      const <String?>[],
    ),
    const TMatchCase('succ', 1, TBound(0), <String?>[null]),
  ]),
);

String _lock(
  Map<String, String> declarations, {
  String fragment = 'test-v1',
  String spec = _specPath,
}) => jsonEncode({
  'formatVersion': 1,
  'fragment': fragment,
  'spec': spec,
  'declarations': declarations,
});

CompareResult _compare({
  required Map<String, Object?> trust,
  required Map<String, StatementSpec> statements,
  String? lock,
  String? lockPath,
  Map<String, Object?>? exportTypes,
  TopEnv? specEnv,
  bool update = false,
}) => compareStatements(
  trust: trust,
  statements: statements,
  specPath: _specPath,
  lockText: lock,
  lockPath: lockPath,
  exportTypes: exportTypes,
  specEnv: specEnv,
  update: update,
);

void main() {
  group('hash comparison', () {
    test('a clean statement and lock match', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {'a': _statement('a', _hashA)},
        lock: _lock({'mod/a': _hashA}),
      );

      expect(result.findings, isEmpty);
      expect(result.counts, {
        'declarations': 1,
        'statements': 1,
        'matched': 1,
        'mismatched': 0,
        'stale': 0,
        'extra': 0,
        'missingStatements': 0,
        'locked': 1,
      });
      expect(result.summary, contains('matched 1'));
      expect(result.summary, contains('findings: none'));
    });

    test('a changed statement hash is a mismatch', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {'a': _statement('a', _hashB)},
        lock: _lock({'mod/a': _hashB}),
      );

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'mismatch');
      expect(result.findings.single['id'], 'mod/a');
      expect(result.counts['mismatched'], 1);
      expect(result.counts['matched'], 0);
    });

    test('a declaration with no statement is a finding', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: <String, StatementSpec>{},
        lock: _lock({'mod/a': _hashA}),
      );

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'missing-statement');
      expect(result.findings.single['id'], 'mod/a');
      expect(result.counts['missingStatements'], 1);
    });

    test('a stale lock hash is a finding', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {'a': _statement('a', _hashA)},
        lock: _lock({'mod/a': _hashB}),
      );

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'stale-lock');
      expect(result.findings.single['id'], 'mod/a');
      expect(result.counts['stale'], 1);
      expect(result.counts['matched'], 0);
    });

    test('an extra lock entry is a finding', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {'a': _statement('a', _hashA)},
        lock: _lock({'mod/a': _hashA, 'mod/extra': _hashB}),
      );

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'extra-lock');
      expect(result.findings.single['id'], 'mod/extra');
      expect(result.counts['extra'], 1);
    });

    test('a lock for another fragment is stale', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {'a': _statement('a', _hashA)},
        lock: _lock({'mod/a': _hashA}, fragment: 'other-v1'),
      );

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'stale-lock');
      expect(result.findings.single['message'], contains('fragment'));
    });

    test('a lock for another specification is stale', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {'a': _statement('a', _hashA)},
        lock: _lock({'mod/a': _hashA}, spec: 'other/statements.doxa'),
      );

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'stale-lock');
      expect(result.findings.single['message'], contains('specification'));
    });

    test('a malformed lock is an unparsable finding', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {'a': _statement('a', _hashA)},
        lock: '{',
      );

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'unparsable');
    });
  });

  group('conversion', () {
    test('convertible types match even without a hash shortcut', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {
          'a': _statement('a', _hashA, body: const TData('Nat', <Term>[])),
        },
        lock: _lock({'mod/a': _hashA}),
        exportTypes: {
          'mod/a': {'tag': 'data', 'id': 'mod/Nat', 'args': <Object?>[]},
        },
        specEnv: TopEnv(<TopBinding>[]),
      );

      expect(result.findings, isEmpty);
      expect(result.counts['matched'], 1);
    });

    test('a conversion failure reports both pretty-printed terms', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {
          'a': _statement('a', _hashA, body: const TData('Nat', <Term>[])),
        },
        lock: _lock({'mod/a': _hashA}),
        exportTypes: {
          'mod/a': {'tag': 'data', 'id': 'mod/Bool', 'args': <Object?>[]},
        },
        specEnv: TopEnv(<TopBinding>[]),
      );

      expect(result.findings, hasLength(1));
      final finding = result.findings.single;
      expect(finding['kind'], 'mismatch');
      expect(finding['exportType'], 'Bool');
      expect(finding['specType'], 'Nat');
      expect(result.counts['mismatched'], 1);
    });

    test('a convertible type with a different hash is a STOP', () {
      expect(
        () => _compare(
          trust: _trust({'mod/a': _hashA}),
          statements: {
            'a': _statement('a', _hashB, body: const TData('Nat', <Term>[])),
          },
          lock: _lock({'mod/a': _hashB}),
          exportTypes: {
            'mod/a': {'tag': 'data', 'id': 'mod/Nat', 'args': <Object?>[]},
          },
          specEnv: TopEnv(<TopBinding>[]),
        ),
        throwsA(
          isA<CompareError>().having(
            (error) => error.kind,
            'kind',
            'CompareHashEncodingUnstable',
          ),
        ),
      );
    });

    test('a stuck projection over a neutral binder converts', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {
          'a': _statement('a', _hashA, body: _projectionPi('_super')),
        },
        lock: _lock({'mod/a': _hashA}),
        exportTypes: {'mod/a': _projectionPiJson('_super')},
        specEnv: TopEnv(<TopBinding>[]),
      );

      expect(result.findings, isEmpty);
      expect(result.counts['matched'], 1);
    });

    test('a projection mismatch reports both pretty-printed terms', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {
          'a': _statement('a', _hashA, body: _projectionPi('other')),
        },
        lock: _lock({'mod/a': _hashA}),
        exportTypes: {'mod/a': _projectionPiJson('_super')},
        specEnv: TopEnv(<TopBinding>[]),
      );

      expect(result.findings, hasLength(1));
      final finding = result.findings.single;
      expect(finding['kind'], 'mismatch');
      expect(finding['exportType'], '(_a: Rec) -> _a._super');
      expect(finding['specType'], '(_a: Rec) -> _a.other');
      expect(finding['message'], contains('conversion failed'));
      expect(result.counts['mismatched'], 1);
    });

    test('a projection does not convert with a non-projection term', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {
          'a': _statement(
            'a',
            _hashA,
            body: const TPi(TData('Rec', <Term>[]), TBound(0)),
          ),
        },
        lock: _lock({'mod/a': _hashA}),
        exportTypes: {'mod/a': _projectionPiJson('_super')},
        specEnv: TopEnv(<TopBinding>[]),
      );

      expect(result.findings, hasLength(1));
      final finding = result.findings.single;
      expect(finding['kind'], 'mismatch');
      expect(finding['exportType'], '(_a: Rec) -> _a._super');
      expect(finding['specType'], '(_a: Rec) -> _a');
      expect(result.counts['mismatched'], 1);
    });

    test('a stuck match over a neutral scrutinee converts', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {'a': _statement('a', _hashA, body: _natMatchPi())},
        lock: _lock({'mod/a': _hashA}),
        exportTypes: {'mod/a': _natMatchPiJson()},
        specEnv: TopEnv(<TopBinding>[]),
      );

      expect(result.findings, isEmpty);
      expect(result.counts['matched'], 1);
    });

    test('a match mismatch reports both pretty-printed terms', () {
      final result = _compare(
        trust: _trust({'mod/a': _hashA}),
        statements: {
          'a': _statement('a', _hashA, body: _natMatchPi(succZeroArm: true)),
        },
        lock: _lock({'mod/a': _hashA}),
        exportTypes: {'mod/a': _natMatchPiJson()},
        specEnv: TopEnv(<TopBinding>[]),
      );

      expect(result.findings, hasLength(1));
      final finding = result.findings.single;
      expect(finding['kind'], 'mismatch');
      expect(finding['exportType'], contains('match _a'));
      expect(finding['specType'], contains('match _a'));
      expect(finding['exportType'], isNot(finding['specType']));
      expect(finding['message'], contains('conversion failed'));
      expect(result.counts['mismatched'], 1);
    });
  });

  group('update', () {
    test('update is deterministic and sorts declarations by id', () {
      final temp = Directory.systemTemp.createTempSync('doxa-compare-update-');
      addTearDown(() => temp.deleteSync(recursive: true));
      final trust = _trust({'mod/b': _hashB, 'mod/a': _hashA});
      final statements = {
        'a': _statement('a', _hashA),
        'b': _statement('b', _hashB),
      };
      final first = _compare(
        trust: trust,
        statements: statements,
        lockPath: '${temp.path}/lock1.json',
        update: true,
      );
      final second = _compare(
        trust: trust,
        statements: statements,
        lockPath: '${temp.path}/lock2.json',
        update: true,
      );

      expect(first.text, second.text);
      expect(
        File('${temp.path}/lock1.json').readAsStringSync(),
        File('${temp.path}/lock2.json').readAsStringSync(),
      );
      final decoded = jsonDecode(first.text) as Map<String, Object?>;
      expect(decoded['fragment'], 'test-v1');
      expect(decoded['spec'], _specPath);
      final declarations = decoded['declarations']! as Map<String, Object?>;
      expect(declarations.keys.toList(), ['mod/a', 'mod/b']);
      expect(first.counts['locked'], 2);

      final compared = _compare(
        trust: trust,
        statements: statements,
        lock: first.text,
      );
      expect(compared.findings, isEmpty);
      expect(compared.counts['matched'], 2);
    });
  });
}
