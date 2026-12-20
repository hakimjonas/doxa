/// The trust audit: registry parsing, resolution, closure, cycles, surface,
/// determinism, and the strict exit code.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa_tooling/src/audit.dart';
import 'package:test/test.dart';

String _module(String id) {
  final slash = id.lastIndexOf('/');
  return slash < 0 ? id : id.substring(0, slash);
}

Map<String, Object?> _artifact({
  required List<String> ids,
  Set<String> inductive = const {},
  Set<String> opaque = const {},
  Set<String> quotient = const {},
  Set<String> quotInd = const {},
  Set<String> sprop = const {},
  Map<String, String> kinds = const {},
  Map<String, Map<String, Object?>> classes = const {},
  Map<String, String> groupsOf = const {},
  Map<String, List<String>> edges = const {},
  List<Map<String, Object?>> groups = const [],
}) {
  final modules = {for (final id in ids) _module(id)}.toList()..sort();
  return {
    'manifest': {
      'formatVersion': 1,
      'fragment': 'test-v1',
      'compiler': {'name': 'doxa', 'version': 'test'},
      'coreSha256': '0' * 64,
      'modules': [
        for (final module in modules)
          {'id': module, 'path': '$module.doxa', 'sha256': '0' * 64},
      ],
      'skipped': <Object?>[],
      'groups': groups,
      'graph': {
        'modules': {for (final module in modules) module: <String>[]},
        'edges': edges,
      },
    },
    'core': {
      'declarations': [
        for (final id in ids)
          {
            'id': id,
            'kind': inductive.contains(id) ? 'inductive' : 'definition',
            'opaque': opaque.contains(id),
            'recursion':
                groupsOf.containsKey(id)
                    ? {'group': groupsOf[id], 'decreasingArg': 0, 'arity': 1}
                    : null,
            if (quotient.contains(id))
              'body': {
                'tag': 'quotMk',
                'arg': {'tag': 'prop'},
              },
            if (quotInd.contains(id))
              'body': {
                'tag': 'quotInd',
                'motive': {'tag': 'prop'},
                'proof': {'tag': 'prop'},
              },
            if (sprop.contains(id)) 'type': {'tag': 'sprop'},
          },
      ],
    },
    'semantic': {
      'declarations': [
        for (final id in ids)
          {
            'id': id,
            'kind': kinds[id] ?? (inductive.contains(id) ? 'data' : 'val'),
            'module': _module(id),
            'statementHash': 'hash-$id',
            if (classes.containsKey(id)) 'class': classes[id],
          },
      ],
    },
  };
}

String _registry(
  String declarations, {
  String depends = 'None.',
  String title = 'Synthetic entry',
  int number = 1,
}) => '''
# Statements

## $number. $title

| Field | Content |
|---|---|
| Declaration | $declarations |
| Source | Synthetic source. |
| Human statement | Synthetic statement. |
| Depends on | $depends |
| Trust notes | None. |
| Docs entry | Synthetic docs. |
''';

AuditResult _audit(
  Map<String, Object?> artifact,
  String registry, {
  String path = 'docs/STATEMENTS.md',
}) => auditArtifact(
  artifact: artifact,
  registryText: registry,
  registryPath: path,
);

void main() {
  group('registry parsing and resolution', () {
    test('a clean entry resolves, closes, and reports the surface', () {
      final artifact = _artifact(
        ids: ['mod/A', 'mod/a', 'mod/b'],
        inductive: {'mod/A'},
        edges: {
          'mod/a': ['mod/b'],
          'mod/b': ['mod/A'],
          'mod/A': ['mod/A'],
        },
      );
      final result = _audit(artifact, _registry('`a`', depends: '`b`'));

      expect(result.findings, isEmpty);
      expect(result.entryCount, 1);
      final entry = result.manifest['entries']! as List<Object?>;
      final record = entry.single as Map<String, Object?>;
      expect(record['number'], 1);
      expect(record['title'], 'Synthetic entry');
      expect(record['source'], 'Synthetic source.');
      expect(record['humanStatement'], 'Synthetic statement.');
      expect(record['trustNotes'], 'None.');
      expect(record['docsEntry'], 'Synthetic docs.');
      expect(record['declarations'], [
        {'id': 'mod/a', 'kind': 'val', 'statementHash': 'hash-mod/a'},
      ]);
      expect(record['dependsOn'], [
        {'token': 'b', 'id': 'mod/b', 'inClosure': true},
      ]);
      expect(record['checks'], {
        'declarationsResolved': true,
        'dependenciesInClosure': true,
        'trustSurfaceClean': true,
      });
      expect(result.surface['declarations'], 3);
      expect(result.surface['modules'], 1);
      expect(result.surface['maxClosureSize'], 3);
    });

    test('the trust manifest records the export path', () {
      final artifact = _artifact(ids: ['mod/a']);
      final result = auditArtifact(
        artifact: artifact,
        registryText: _registry('`a`'),
        registryPath: 'docs/STATEMENTS.md',
        exportPath: '/tmp/export.json',
      );
      final exported = result.manifest['export']! as Map<String, Object?>;
      expect(exported['path'], '/tmp/export.json');
      expect(exported['fragment'], 'test-v1');
      expect(exported['coreSha256'], '0' * 64);
      expect(exported['compiler'], {'name': 'doxa', 'version': 'test'});
    });

    test('an unresolved declaration token is a finding', () {
      final artifact = _artifact(ids: ['mod/a']);
      final result = _audit(artifact, _registry('`missing`'));

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'unresolved-declaration');
      expect(result.findings.single['token'], 'missing');
      final record =
          (result.manifest['entries']! as List<Object?>).single
              as Map<String, Object?>;
      expect(record['checks'], {
        'declarationsResolved': false,
        'dependenciesInClosure': true,
        'trustSurfaceClean': true,
      });
    });

    test('an ambiguous token is a finding with its candidates', () {
      final artifact = _artifact(ids: ['mod/a', 'other/a']);
      final result = _audit(artifact, _registry('`a`'));

      expect(result.findings, hasLength(1));
      final finding = result.findings.single;
      expect(finding['kind'], 'ambiguous-declaration');
      expect(finding['token'], 'a');
      expect(finding['candidates'], ['mod/a', 'other/a']);
    });

    test('an instance bracket resolves to the matching impl', () {
      final artifact = _artifact(
        ids: ['mod/Eqb', 'mod/Rat', 'mod/_impl_Eqb_Rat'],
        kinds: {
          'mod/Eqb': 'typeclass',
          'mod/Rat': 'data',
          'mod/_impl_Eqb_Rat': 'impl',
        },
        classes: {
          'mod/Eqb': {
            'id': 'mod/Eqb',
            'params': ['A'],
            'superclass': null,
            'methods': <String>[],
          },
          'mod/_impl_Eqb_Rat': {
            'id': 'mod/Eqb',
            'target': [
              {'tag': 'data', 'id': 'mod/Rat', 'args': <Object?>[]},
            ],
          },
        },
      );
      final result = _audit(artifact, _registry('`Eqb[Rat]`'));

      expect(result.findings, isEmpty);
      final record =
          (result.manifest['entries']! as List<Object?>).single
              as Map<String, Object?>;
      final declarations = record['declarations']! as List<Object?>;
      expect(
        (declarations.single as Map<String, Object?>)['id'],
        'mod/_impl_Eqb_Rat',
      );
      expect((declarations.single as Map<String, Object?>)['kind'], 'impl');
    });

    test('a closed target bracket resolves only its exact argument', () {
      final artifact = _artifact(
        ids: [
          'mod/Eqb',
          'mod/List',
          'mod/Nat',
          'mod/Bool',
          'mod/_impl_Eqb_List_Nat',
        ],
        kinds: {
          'mod/Eqb': 'typeclass',
          'mod/List': 'data',
          'mod/Nat': 'data',
          'mod/Bool': 'data',
          'mod/_impl_Eqb_List_Nat': 'impl',
        },
        classes: {
          'mod/Eqb': {
            'id': 'mod/Eqb',
            'params': ['A'],
            'superclass': null,
            'methods': <String>[],
          },
          'mod/_impl_Eqb_List_Nat': {
            'id': 'mod/Eqb',
            'target': [
              {
                'tag': 'data',
                'id': 'mod/List',
                'args': [
                  {'tag': 'data', 'id': 'mod/Nat', 'args': <Object?>[]},
                ],
              },
            ],
          },
        },
      );
      final matched = _audit(artifact, _registry('`Eqb[List[Nat]]`'));
      expect(matched.findings, isEmpty);
      final record =
          (matched.manifest['entries']! as List<Object?>).single
              as Map<String, Object?>;
      final declarations =
          (record['declarations']! as List<Object?>)
              .cast<Map<String, Object?>>();
      expect(declarations.single['id'], 'mod/_impl_Eqb_List_Nat');

      final unmatched = _audit(artifact, _registry('`Eqb[List[Bool]]`'));
      expect(unmatched.findings, hasLength(1));
      expect(unmatched.findings.single['kind'], 'unresolved-instance');
      expect(unmatched.findings.single['token'], 'Eqb[List[Bool]]');
    });

    test('a parameterized target bracket binds pattern variables', () {
      final artifact = _artifact(
        ids: [
          'mod/Eqb',
          'mod/List',
          'mod/Nat',
          'mod/Bool',
          'mod/_impl_Eqb_List',
        ],
        kinds: {
          'mod/Eqb': 'typeclass',
          'mod/List': 'data',
          'mod/Nat': 'data',
          'mod/Bool': 'data',
          'mod/_impl_Eqb_List': 'impl',
        },
        classes: {
          'mod/Eqb': {
            'id': 'mod/Eqb',
            'params': ['A'],
            'superclass': null,
            'methods': <String>[],
          },
          'mod/_impl_Eqb_List': {
            'id': 'mod/Eqb',
            'target': [
              {
                'tag': 'data',
                'id': 'mod/List',
                'args': [
                  {'tag': 'bound', 'index': 1},
                ],
              },
            ],
          },
        },
      );
      for (final token in ['Eqb[List[Nat]]', 'Eqb[List[Bool]]']) {
        final result = _audit(artifact, _registry('`$token`'));
        expect(result.findings, isEmpty, reason: token);
        final record =
            (result.manifest['entries']! as List<Object?>).single
                as Map<String, Object?>;
        final declarations =
            (record['declarations']! as List<Object?>)
                .cast<Map<String, Object?>>();
        expect(declarations.single['id'], 'mod/_impl_Eqb_List', reason: token);
      }
    });

    test('a repeated target variable requires the arguments to agree', () {
      final artifact = _artifact(
        ids: [
          'mod/Same',
          'mod/List',
          'mod/Nat',
          'mod/Bool',
          'mod/_impl_Same_List_same',
        ],
        kinds: {
          'mod/Same': 'typeclass',
          'mod/List': 'data',
          'mod/Nat': 'data',
          'mod/Bool': 'data',
          'mod/_impl_Same_List_same': 'impl',
        },
        classes: {
          'mod/Same': {
            'id': 'mod/Same',
            'params': ['A', 'B'],
            'superclass': null,
            'methods': <String>[],
          },
          'mod/_impl_Same_List_same': {
            'id': 'mod/Same',
            'target': [
              {
                'tag': 'data',
                'id': 'mod/List',
                'args': [
                  {'tag': 'bound', 'index': 1},
                ],
              },
              {'tag': 'bound', 'index': 1},
            ],
          },
        },
      );
      final matched = _audit(artifact, _registry('`Same[List[Nat],Nat]`'));
      expect(matched.findings, isEmpty);
      final record =
          (matched.manifest['entries']! as List<Object?>).single
              as Map<String, Object?>;
      final declarations =
          (record['declarations']! as List<Object?>)
              .cast<Map<String, Object?>>();
      expect(declarations.single['id'], 'mod/_impl_Same_List_same');

      final mismatched = _audit(artifact, _registry('`Same[List[Nat],Bool]`'));
      expect(mismatched.findings, hasLength(1));
      expect(mismatched.findings.single['kind'], 'unresolved-instance');
      expect(mismatched.findings.single['token'], 'Same[List[Nat],Bool]');
    });

    test('a closed target resolves over a generic target for its goal', () {
      final artifact = _artifact(
        ids: [
          'mod/Eqb',
          'mod/List',
          'mod/Nat',
          'mod/Bool',
          'mod/_impl_Eqb_List_Nat',
          'mod/_impl_Eqb_List',
        ],
        kinds: {
          'mod/Eqb': 'typeclass',
          'mod/List': 'data',
          'mod/Nat': 'data',
          'mod/Bool': 'data',
          'mod/_impl_Eqb_List_Nat': 'impl',
          'mod/_impl_Eqb_List': 'impl',
        },
        classes: {
          'mod/Eqb': {
            'id': 'mod/Eqb',
            'params': ['A'],
            'superclass': null,
            'methods': <String>[],
          },
          'mod/_impl_Eqb_List_Nat': {
            'id': 'mod/Eqb',
            'target': [
              {
                'tag': 'data',
                'id': 'mod/List',
                'args': [
                  {'tag': 'data', 'id': 'mod/Nat', 'args': <Object?>[]},
                ],
              },
            ],
          },
          'mod/_impl_Eqb_List': {
            'id': 'mod/Eqb',
            'target': [
              {
                'tag': 'data',
                'id': 'mod/List',
                'args': [
                  {'tag': 'bound', 'index': 1},
                ],
              },
            ],
          },
        },
      );

      String resolvedId(String token) {
        final result = _audit(artifact, _registry('`$token`'));
        expect(result.findings, isEmpty, reason: token);
        final record =
            (result.manifest['entries']! as List<Object?>).single
                as Map<String, Object?>;
        final declarations =
            (record['declarations']! as List<Object?>)
                .cast<Map<String, Object?>>();
        return declarations.single['id']! as String;
      }

      expect(resolvedId('Eqb[List[Nat]]'), 'mod/_impl_Eqb_List_Nat');
      expect(resolvedId('Eqb[List[Bool]]'), 'mod/_impl_Eqb_List');
    });

    test('a repeated target resolves over a distinct target', () {
      final artifact = _artifact(
        ids: [
          'mod/Same',
          'mod/List',
          'mod/Nat',
          'mod/_impl_Same_repeated',
          'mod/_impl_Same_distinct',
        ],
        kinds: {
          'mod/Same': 'typeclass',
          'mod/List': 'data',
          'mod/Nat': 'data',
          'mod/_impl_Same_repeated': 'impl',
          'mod/_impl_Same_distinct': 'impl',
        },
        classes: {
          'mod/Same': {
            'id': 'mod/Same',
            'params': ['A', 'B'],
            'superclass': null,
            'methods': <String>[],
          },
          'mod/_impl_Same_repeated': {
            'id': 'mod/Same',
            'target': [
              {
                'tag': 'data',
                'id': 'mod/List',
                'args': [
                  {'tag': 'bound', 'index': 1},
                ],
              },
              {'tag': 'bound', 'index': 1},
            ],
          },
          'mod/_impl_Same_distinct': {
            'id': 'mod/Same',
            'target': [
              {
                'tag': 'data',
                'id': 'mod/List',
                'args': [
                  {'tag': 'bound', 'index': 1},
                ],
              },
              {'tag': 'bound', 'index': 2},
            ],
          },
        },
      );
      final result = _audit(artifact, _registry('`Same[List[Nat],Nat]`'));
      expect(result.findings, isEmpty);
      final record =
          (result.manifest['entries']! as List<Object?>).single
              as Map<String, Object?>;
      final declarations =
          (record['declarations']! as List<Object?>)
              .cast<Map<String, Object?>>();
      expect(declarations.single['id'], 'mod/_impl_Same_repeated');
    });

    test('incomparable targets report the maximal candidate ids', () {
      final artifact = _artifact(
        ids: [
          'mod/Eqb',
          'mod/Pair',
          'mod/Nat',
          'mod/Bool',
          'mod/_impl_Eqb_Pair_B_Bool',
          'mod/_impl_Eqb_Pair_Nat_A',
        ],
        kinds: {
          'mod/Eqb': 'typeclass',
          'mod/Pair': 'data',
          'mod/Nat': 'data',
          'mod/Bool': 'data',
          'mod/_impl_Eqb_Pair_B_Bool': 'impl',
          'mod/_impl_Eqb_Pair_Nat_A': 'impl',
        },
        classes: {
          'mod/Eqb': {
            'id': 'mod/Eqb',
            'params': ['A'],
            'superclass': null,
            'methods': <String>[],
          },
          'mod/_impl_Eqb_Pair_Nat_A': {
            'id': 'mod/Eqb',
            'target': [
              {
                'tag': 'data',
                'id': 'mod/Pair',
                'args': [
                  {'tag': 'data', 'id': 'mod/Nat', 'args': <Object?>[]},
                  {'tag': 'bound', 'index': 1},
                ],
              },
            ],
          },
          'mod/_impl_Eqb_Pair_B_Bool': {
            'id': 'mod/Eqb',
            'target': [
              {
                'tag': 'data',
                'id': 'mod/Pair',
                'args': [
                  {'tag': 'bound', 'index': 1},
                  {'tag': 'data', 'id': 'mod/Bool', 'args': <Object?>[]},
                ],
              },
            ],
          },
        },
      );
      final result = _audit(artifact, _registry('`Eqb[Pair[Nat,Bool]]`'));
      expect(result.findings, hasLength(1));
      final finding = result.findings.single;
      expect(finding['kind'], 'ambiguous-instance');
      expect(finding['token'], 'Eqb[Pair[Nat,Bool]]');
      expect(finding['candidates'], [
        'mod/_impl_Eqb_Pair_B_Bool',
        'mod/_impl_Eqb_Pair_Nat_A',
      ]);
      expect(finding['message'], contains('maximal'));
    });

    test('an unsupported target shape remains unmatched', () {
      final artifact = _artifact(
        ids: ['mod/Eqb', 'mod/Rat', 'mod/_impl_Eqb_Rat'],
        kinds: {
          'mod/Eqb': 'typeclass',
          'mod/Rat': 'data',
          'mod/_impl_Eqb_Rat': 'impl',
        },
        classes: {
          'mod/Eqb': {
            'id': 'mod/Eqb',
            'params': ['A'],
            'superclass': null,
            'methods': <String>[],
          },
          'mod/_impl_Eqb_Rat': {
            'id': 'mod/Eqb',
            'target': [
              {
                'tag': 'app',
                'fn': {'tag': 'name', 'id': 'mod/Rat'},
                'arg': {'tag': 'bound', 'index': 1},
              },
            ],
          },
        },
      );
      final result = _audit(artifact, _registry('`Eqb[Rat]`'));
      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'unresolved-instance');
      expect(result.findings.single['token'], 'Eqb[Rat]');
    });

    test('a bracketed token with no matching impl is a finding', () {
      final artifact = _artifact(
        ids: ['mod/Eqb', 'mod/Rat'],
        kinds: {'mod/Eqb': 'typeclass', 'mod/Rat': 'data'},
      );
      final result = _audit(artifact, _registry('`Eqb[Rat]`'));

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'unresolved-instance');
      expect(result.findings.single['token'], 'Eqb[Rat]');
      final record =
          (result.manifest['entries']! as List<Object?>).single
              as Map<String, Object?>;
      expect(
        (record['checks']! as Map<String, Object?>)['declarationsResolved'],
        isFalse,
      );
    });

    test('a dependency outside the closure is a finding', () {
      final artifact = _artifact(
        ids: ['mod/a', 'mod/b', 'mod/c'],
        edges: {
          'mod/a': ['mod/b'],
        },
      );
      final result = _audit(artifact, _registry('`a`', depends: '`c`'));

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'dependency-outside-closure');
      final record =
          (result.manifest['entries']! as List<Object?>).single
              as Map<String, Object?>;
      expect(record['dependsOn'], [
        {'token': 'c', 'id': 'mod/c', 'inClosure': false},
      ]);
      expect(
        (record['checks']! as Map<String, Object?>)['dependenciesInClosure'],
        isFalse,
      );
    });
  });

  group('trust surface', () {
    test('an opaque declaration in the closure is a finding', () {
      final artifact = _artifact(
        ids: ['mod/a', 'mod/opaque'],
        opaque: {'mod/opaque'},
        edges: {
          'mod/a': ['mod/opaque'],
        },
      );
      final result = _audit(artifact, _registry('`a`'));

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'trust-surface');
      expect(result.findings.single['id'], 'mod/opaque');
      expect(result.findings.single['message'], 'opaque declaration');
      expect(result.surface['opaque'], 1);
      final record =
          (result.manifest['entries']! as List<Object?>).single
              as Map<String, Object?>;
      expect(
        (record['checks']! as Map<String, Object?>)['trustSurfaceClean'],
        isFalse,
      );
    });

    test('quotient and SProp forms are surface counts and findings', () {
      final artifact = _artifact(
        ids: ['mod/a', 'mod/q', 'mod/s'],
        quotient: {'mod/q'},
        sprop: {'mod/s'},
        edges: {
          'mod/a': ['mod/q', 'mod/s'],
        },
      );
      final result = _audit(artifact, _registry('`a`'));

      expect(result.findings, hasLength(2));
      expect(result.surface['quotient'], 1);
      expect(result.surface['sprop'], 1);
      expect(result.findings.map((f) => f['id']).toList(), ['mod/q', 'mod/s']);
    });

    test('Quot.ind is a quotient surface count and trust-surface finding', () {
      final artifact = _artifact(
        ids: ['mod/a', 'mod/qind'],
        quotInd: {'mod/qind'},
        edges: {
          'mod/a': ['mod/qind'],
        },
      );
      final result = _audit(artifact, _registry('`a`'));

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'trust-surface');
      expect(result.findings.single['id'], 'mod/qind');
      expect(result.findings.single['message'], 'quotient form');
      expect(result.surface['quotient'], 1);
    });
  });

  group('cycles', () {
    test('a cycle outside a recursion group is a finding', () {
      final artifact = _artifact(
        ids: ['mod/cycA', 'mod/cycB'],
        edges: {
          'mod/cycA': ['mod/cycB'],
          'mod/cycB': ['mod/cycA'],
        },
      );
      final result = _audit(artifact, _registry('`cycA`', depends: '`cycB`'));

      expect(result.findings, hasLength(1));
      expect(result.findings.single['kind'], 'cycle');
      expect(result.findings.single['ids'], ['mod/cycA', 'mod/cycB']);
    });

    test('a group-covered cycle and an inductive self-loop are allowed', () {
      final artifact = _artifact(
        ids: ['mod/A', 'mod/loopA', 'mod/loopB'],
        inductive: {'mod/A'},
        groupsOf: {
          'mod/loopA': 'mod/group/loopA',
          'mod/loopB': 'mod/group/loopA',
        },
        edges: {
          'mod/A': ['mod/A'],
          'mod/loopA': ['mod/loopB'],
          'mod/loopB': ['mod/loopA'],
        },
        groups: [
          {
            'id': 'mod/group/loopA',
            'members': ['loopA', 'loopB'],
          },
        ],
      );
      final result = _audit(artifact, _registry('`loopA`', depends: '`loopB`'));

      expect(result.findings, isEmpty);
      final groups = result.manifest['groups']! as List<Object?>;
      final group = groups.single as Map<String, Object?>;
      expect(group['members'], ['loopA', 'loopB']);
      expect(group['isScc'], isTrue);
    });
  });

  group('determinism and exit codes', () {
    test('two runs produce byte-identical manifests', () {
      final artifact = _artifact(
        ids: ['mod/a', 'mod/b'],
        edges: {
          'mod/a': ['mod/b'],
        },
      );
      final registry = _registry('`a`', depends: '`b`');
      final first = _audit(artifact, registry);
      final second = _audit(artifact, registry);

      expect(first.text, second.text);
      expect(first.summary, contains('doxa audit: 1 entry'));
      expect(first.summary, contains('findings: none'));
    });

    test('--strict exits 1 only when findings are present', () async {
      final temp = Directory.systemTemp.createTempSync('doxa-audit-cli-');
      addTearDown(() => temp.deleteSync(recursive: true));

      final cleanExport = File('${temp.path}/clean.json')
        ..writeAsStringSync(jsonEncode(_artifact(ids: ['mod/a'])));
      final cleanRegistry = File('${temp.path}/clean.md')
        ..writeAsStringSync(_registry('`a`'));
      final cleanOut = '${temp.path}/clean-trust.json';

      final clean = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa.dart',
        'audit',
        '--export',
        cleanExport.path,
        '--registry',
        cleanRegistry.path,
        '--out',
        cleanOut,
        '--strict',
      ]);
      expect(clean.exitCode, 0, reason: clean.stderr as String);
      expect(File(cleanOut).existsSync(), isTrue);
      expect(clean.stdout, contains('findings: none'));

      final badExport = File('${temp.path}/bad.json')
        ..writeAsStringSync(jsonEncode(_artifact(ids: ['mod/a'])));
      final badRegistry = File('${temp.path}/bad.md')
        ..writeAsStringSync(_registry('`missing`'));
      final badOut = '${temp.path}/bad-trust.json';

      final reportOnly = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa.dart',
        'audit',
        '--export',
        badExport.path,
        '--registry',
        badRegistry.path,
        '--out',
        badOut,
      ]);
      expect(reportOnly.exitCode, 0, reason: reportOnly.stderr as String);
      expect(reportOnly.stdout, contains('unresolved-declaration'));

      final strict = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa.dart',
        'audit',
        '--export',
        badExport.path,
        '--registry',
        badRegistry.path,
        '--out',
        badOut,
        '--strict',
      ]);
      expect(strict.exitCode, 1, reason: strict.stderr as String);
    });
  });
}
