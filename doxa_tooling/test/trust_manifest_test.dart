/// The per-declaration trust manifest: checked-in generation, drift failure,
/// semantic fields, and reliesOn kinds.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/export.dart';
import 'package:doxa_tooling/src/trust.dart';
import 'package:test/test.dart';

const _manifestPath = '../docs/trust/rational-v1.json';
const _rationalCoreSha256 =
    '34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f';

Map<String, Object?> _declaration(Map<String, Object?> manifest, String id) {
  final declarations = manifest['declarations']! as List<Object?>;
  return declarations.cast<Map<String, Object?>>().firstWhere(
    (declaration) => declaration['id'] == id,
  );
}

void main() {
  late Directory tempDir;
  late String exportPath;
  late TrustManifestResult manifest;
  late String checkedInText;
  late Map<String, Object?> checkedIn;

  setUpAll(() {
    tempDir = Directory.systemTemp.createTempSync('doxa-trust-manifest-');
    final source = SourceFile(
      filename: '../doxa_stdlib/lib/stdlib/rational.doxa',
      text: File('../doxa_stdlib/lib/stdlib/rational.doxa').readAsStringSync(),
    );
    exportFragment(
      root: source,
      allowedModules: rationalModules,
      fragmentName: 'rational-v1',
      outDir: tempDir,
    );
    exportPath = '${tempDir.path}/export.json';
    manifest = buildTrustManifestFile(exportPath: exportPath);
    checkedInText = File(_manifestPath).readAsStringSync();
    checkedIn = jsonDecode(checkedInText) as Map<String, Object?>;
  });

  tearDownAll(() {
    if (tempDir.existsSync()) tempDir.deleteSync(recursive: true);
  });

  test('the checked-in rational-v1 manifest matches the export', () {
    expect(manifest.declarationCount, 638);
    expect(manifest.fragment, 'rational-v1');
    expect(manifest.manifest['coreSha256'], _rationalCoreSha256);
    expect(manifest.text, checkedInText);

    final verified = verifyTrustManifestFile(
      exportPath: exportPath,
      manifestPath: _manifestPath,
    );
    expect(verified.declarationCount, 638);
    expect(verified.text, checkedInText);

    expect(checkedIn['formatVersion'], 1);
    expect(checkedIn['fragment'], 'rational-v1');
    expect(checkedIn['coreSha256'], _rationalCoreSha256);
    expect(checkedInText.contains(tempDir.path), isFalse);
    expect(checkedInText.contains('\n  "declarations": [\n'), isTrue);

    final declarations =
        (checkedIn['declarations']! as List<Object?>)
            .cast<Map<String, Object?>>();
    expect(declarations, hasLength(638));
    final ids = [for (final declaration in declarations) declaration['id']];
    expect(ids, orderedEquals([...ids]..sort()));
    for (final declaration in declarations) {
      expect(declaration.keys.toSet(), {
        'id',
        'kind',
        'module',
        'trust',
        'tacticBlocks',
        'recursion',
        'restsOn',
      }, reason: '${declaration['id']}');
      expect(declaration['trust'], {
        'opaque': false,
        'quotient': false,
        'sprop': false,
      });
    }

    final even0 = _declaration(checkedIn, 'doxa_stdlib/stdlib/natTheory/even0');
    expect(even0['kind'], 'theorem');
    final even0Blocks =
        (even0['tacticBlocks']! as List).cast<Map<String, Object?>>();
    expect(even0Blocks, hasLength(1));
    expect(even0Blocks.single['kind'], 'headline');
    final even0Span = even0Blocks.single['span']! as Map<String, Object?>;
    final natTheorySource =
        File('../doxa_stdlib/lib/stdlib/natTheory.doxa').readAsStringSync();
    expect(
      natTheorySource
          .substring(even0Span['start']! as int, even0Span['end']! as int)
          .trim(),
      startsWith('by {'),
    );
    expect(even0['recursion'], isNull);
    expect(even0['restsOn'], isEmpty);

    final modStepLt = _declaration(
      checkedIn,
      'doxa_stdlib/stdlib/proofs/modStepLt',
    );
    final modStepBlocks =
        (modStepLt['tacticBlocks']! as List).cast<Map<String, Object?>>();
    expect(modStepBlocks, hasLength(2));
    expect(modStepBlocks.map((block) => block['kind']), everyElement('nested'));

    final divBySub = _declaration(
      checkedIn,
      'doxa_stdlib/stdlib/descent/divBySub',
    );
    expect(divBySub['recursion'], {
      'form': 'decreases',
      'argument': null,
      'explicit': null,
      'measure': 'm',
      'decreasingBy': isNotNull,
      'encoding': 'acc-rect',
      'group': null,
      'decreasingArg': null,
      'arity': null,
    });
    final divRecursion = divBySub['recursion']! as Map<String, Object?>;
    final divBlocks =
        (divBySub['tacticBlocks']! as List).cast<Map<String, Object?>>();
    expect(divBlocks, hasLength(1));
    expect(divBlocks.single['kind'], 'decreasing_by');
    expect(divBlocks.single['span'], divRecursion['decreasingBy']);

    for (final name in ['divGuard', 'modGuard']) {
      final record = _declaration(
        checkedIn,
        'doxa_stdlib/stdlib/guardDescent/$name',
      );
      final recursion = record['recursion']! as Map<String, Object?>;
      expect(recursion['form'], 'decreases');
      expect(recursion['measure'], 'm');
      expect(recursion['decreasingBy'], isNotNull);
      expect(recursion['encoding'], 'acc-rect');
      final blocks =
          (record['tacticBlocks']! as List).cast<Map<String, Object?>>();
      expect(blocks.single['kind'], 'decreasing_by');
      expect(blocks.single['span'], recursion['decreasingBy']);
    }

    expect(
      _declaration(checkedIn, 'doxa_stdlib/stdlib/proofs/ltLeq')['recursion'],
      {
        'form': 'struct',
        'argument': 'h',
        'explicit': true,
        'measure': null,
        'decreasingBy': null,
        'encoding': null,
        'group': 'doxa_stdlib/stdlib/proofs/group/ltLeq',
        'decreasingArg': 2,
        'arity': 3,
      },
    );
    expect(
      _declaration(checkedIn, 'doxa_stdlib/stdlib/proofs/natWf')['recursion'],
      {
        'form': 'struct',
        'argument': 'n',
        'explicit': false,
        'measure': null,
        'decreasingBy': null,
        'encoding': null,
        'group': 'doxa_stdlib/stdlib/proofs/group/natWf',
        'decreasingArg': 0,
        'arity': 1,
      },
    );
    expect(
      _declaration(
        checkedIn,
        'doxa_stdlib/stdlib/proofs/natWfHelp',
      )['recursion'],
      {
        'form': 'struct',
        'argument': 'h',
        'explicit': true,
        'measure': null,
        'decreasingBy': null,
        'encoding': null,
        'group': 'doxa_stdlib/stdlib/proofs/group/natWfHelp',
        'decreasingArg': 3,
        'arity': 4,
      },
    );
    expect(
      _declaration(
        checkedIn,
        'doxa_stdlib/stdlib/eqbInstances/equalsList',
      )['recursion'],
      {
        'form': 'struct',
        'argument': 'xs',
        'explicit': true,
        'measure': null,
        'decreasingBy': null,
        'encoding': null,
        'group': 'doxa_stdlib/stdlib/eqbInstances/group/equalsList',
        'decreasingArg': 1,
        'arity': 4,
      },
    );

    final modLt = _declaration(checkedIn, 'doxa_stdlib/stdlib/proofs/modLt');
    expect(modLt['restsOn'], [
      {
        'id': 'doxa_stdlib/stdlib/proofs/modAccLtSucc',
        'kinds': ['tacticBlock'],
      },
      {
        'id': 'doxa_stdlib/stdlib/proofs/modStepLt',
        'kinds': ['tacticBlock'],
      },
    ]);
    final intDivMod = _declaration(
      checkedIn,
      'doxa_stdlib/stdlib/int/intDivMod',
    );
    final intDivModRests =
        (intDivMod['restsOn']! as List).cast<Map<String, Object?>>();
    expect(
      intDivModRests.map((entry) => entry['id']),
      contains('doxa_stdlib/stdlib/proofs/modStepLt'),
    );
    expect(
      _declaration(checkedIn, 'doxa_stdlib/stdlib/algebra/Ring.multiply'),
      containsPair('tacticBlocks', isEmpty),
    );
    expect(
      _declaration(checkedIn, 'doxa_stdlib/stdlib/eqb/Eqb.equals'),
      containsPair('tacticBlocks', isEmpty),
    );
  }, timeout: const Timeout(Duration(minutes: 2)));

  test('a mutated or missing record fails verification precisely', () {
    Map<String, Object?> mutated() =>
        jsonDecode(checkedInText) as Map<String, Object?>;

    final mutatedField = mutated();
    final declarations =
        (mutatedField['declarations']! as List<Object?>)
            .cast<Map<String, Object?>>();
    final natWf = declarations.firstWhere(
      (declaration) => declaration['id'] == 'doxa_stdlib/stdlib/proofs/natWf',
    );
    final recursion = natWf['recursion']! as Map<String, Object?>;
    recursion['explicit'] = true;
    final mutatedText = renderTrustManifest(mutatedField);
    final fieldDrift = firstTrustManifestDrift(
      expected: manifest.manifest,
      expectedText: manifest.text,
      checkedInText: mutatedText,
    );
    expect(fieldDrift, isNotNull);
    expect(fieldDrift, contains('doxa_stdlib/stdlib/proofs/natWf'));
    expect(fieldDrift, contains('recursion.explicit'));
    expect(fieldDrift, contains('expected false'));
    expect(fieldDrift, contains('found true'));

    final mutatedFile = File('${tempDir.path}/mutated.json')
      ..writeAsStringSync(mutatedText);
    expect(
      () => verifyTrustManifestFile(
        exportPath: exportPath,
        manifestPath: mutatedFile.path,
      ),
      throwsA(
        isA<TrustError>()
            .having((error) => error.kind, 'kind', 'TrustManifestDrift')
            .having(
              (error) => error.message,
              'message',
              allOf(
                contains('doxa_stdlib/stdlib/proofs/natWf'),
                contains('recursion.explicit'),
              ),
            ),
      ),
    );

    final missingRecord = mutated();
    final missingDeclarations =
        (missingRecord['declarations']! as List<Object?>)
            .cast<Map<String, Object?>>();
    final removed = missingDeclarations.removeAt(10);
    final missingText = renderTrustManifest(missingRecord);
    final missingDrift = firstTrustManifestDrift(
      expected: manifest.manifest,
      expectedText: manifest.text,
      checkedInText: missingText,
    );
    expect(missingDrift, isNotNull);
    expect(missingDrift, contains(removed['id']! as String));
    expect(missingDrift, contains('missing'));
  }, timeout: const Timeout(Duration(minutes: 2)));

  test('restsOn kinds cover opaque, quotient, SProp, and decreasing_by', () {
    final artifact = <String, Object?>{
      'manifest': <String, Object?>{
        'fragment': 'test-v1',
        'coreSha256': '0' * 64,
        'graph': <String, Object?>{
          'edges': <String, Object?>{
            'mod/E': ['mod/A', 'mod/B', 'mod/D'],
            'mod/D': ['mod/C'],
            'mod/A': <String>[],
            'mod/B': <String>[],
            'mod/C': <String>[],
          },
        },
      },
      'core': <String, Object?>{
        'declarations': <Object?>[
          {
            'id': 'mod/A',
            'kind': 'definition',
            'opaque': true,
            'recursion': null,
            'type': {'tag': 'prop'},
            'body': {'tag': 'prop'},
          },
          {
            'id': 'mod/B',
            'kind': 'definition',
            'opaque': false,
            'recursion': null,
            'type': {'tag': 'prop'},
            'body': {
              'tag': 'quotMk',
              'arg': {'tag': 'prop'},
            },
          },
          {
            'id': 'mod/C',
            'kind': 'definition',
            'opaque': false,
            'recursion': null,
            'type': {'tag': 'sprop'},
            'body': {'tag': 'prop'},
          },
          {
            'id': 'mod/D',
            'kind': 'definition',
            'opaque': false,
            'recursion': null,
            'type': {'tag': 'prop'},
            'body': {'tag': 'prop'},
          },
          {
            'id': 'mod/E',
            'kind': 'definition',
            'opaque': false,
            'recursion': null,
            'type': {'tag': 'prop'},
            'body': {'tag': 'prop'},
          },
        ],
      },
      'semantic': <String, Object?>{
        'declarations': <Object?>[
          {'id': 'mod/A', 'kind': 'fun', 'module': 'mod'},
          {'id': 'mod/B', 'kind': 'fun', 'module': 'mod'},
          {'id': 'mod/C', 'kind': 'fun', 'module': 'mod'},
          {
            'id': 'mod/D',
            'kind': 'fun',
            'module': 'mod',
            'tacticBlocks': [
              {
                'kind': 'decreasing_by',
                'span': {'start': 1, 'end': 2},
              },
            ],
            'recursion': {
              'form': 'decreases',
              'measure': 'm',
              'decreasingBy': {'start': 1, 'end': 2},
            },
          },
          {'id': 'mod/E', 'kind': 'fun', 'module': 'mod'},
        ],
      },
    };
    final result = buildTrustManifest(artifact);
    final e = _declaration(result.manifest, 'mod/E');
    expect(e['restsOn'], [
      {
        'id': 'mod/A',
        'kinds': ['opaque'],
      },
      {
        'id': 'mod/B',
        'kinds': ['quotient'],
      },
      {
        'id': 'mod/C',
        'kinds': ['sprop'],
      },
      {
        'id': 'mod/D',
        'kinds': ['decreasingBy', 'tacticBlock'],
      },
    ]);
    expect(_declaration(result.manifest, 'mod/A')['trust'], {
      'opaque': true,
      'quotient': false,
      'sprop': false,
    });
    expect(_declaration(result.manifest, 'mod/B')['trust'], {
      'opaque': false,
      'quotient': true,
      'sprop': false,
    });
    expect(_declaration(result.manifest, 'mod/C')['trust'], {
      'opaque': false,
      'quotient': false,
      'sprop': true,
    });
  });

  test('quotInd counts as quotient trust and reaches restsOn', () {
    final artifact = <String, Object?>{
      'manifest': <String, Object?>{
        'fragment': 'test-v1',
        'coreSha256': '0' * 64,
        'graph': <String, Object?>{
          'edges': <String, Object?>{
            'mod/Use': ['mod/Qind'],
            'mod/Qind': <String>[],
          },
        },
      },
      'core': <String, Object?>{
        'declarations': <Object?>[
          {
            'id': 'mod/Use',
            'kind': 'definition',
            'opaque': false,
            'recursion': null,
            'type': {'tag': 'prop'},
            'body': {'tag': 'prop'},
          },
          {
            'id': 'mod/Qind',
            'kind': 'definition',
            'opaque': false,
            'recursion': null,
            'type': {'tag': 'prop'},
            'body': {
              'tag': 'quotInd',
              'motive': {'tag': 'prop'},
              'proof': {'tag': 'prop'},
            },
          },
        ],
      },
      'semantic': <String, Object?>{
        'declarations': <Object?>[
          {'id': 'mod/Use', 'kind': 'fun', 'module': 'mod'},
          {'id': 'mod/Qind', 'kind': 'fun', 'module': 'mod'},
        ],
      },
    };
    final result = buildTrustManifest(artifact);
    expect(_declaration(result.manifest, 'mod/Qind')['trust'], {
      'opaque': false,
      'quotient': true,
      'sprop': false,
    });
    expect(_declaration(result.manifest, 'mod/Use')['restsOn'], [
      {
        'id': 'mod/Qind',
        'kinds': ['quotient'],
      },
    ]);
  });

  test('the CLI writes and verifies the manifest and fails on drift', () async {
    final outPath = '${tempDir.path}/written.json';
    final writeResult = await Process.run(Platform.resolvedExecutable, [
      'run',
      'bin/doxa.dart',
      'trust',
      '--export',
      exportPath,
      '--out',
      outPath,
    ]);
    expect(writeResult.exitCode, 0, reason: writeResult.stderr.toString());
    expect(File(outPath).readAsStringSync(), checkedInText);

    final okResult = await Process.run(Platform.resolvedExecutable, [
      'run',
      'bin/doxa.dart',
      'trust',
      '--export',
      exportPath,
      '--verify',
      _manifestPath,
    ]);
    expect(okResult.exitCode, 0, reason: okResult.stderr.toString());
    expect(okResult.stdout, contains('trust manifest: OK'));

    final mutated = jsonDecode(checkedInText) as Map<String, Object?>;
    final even0 = _declaration(mutated, 'doxa_stdlib/stdlib/natTheory/even0');
    (even0['trust']! as Map<String, Object?>)['opaque'] = true;
    final driftPath = '${tempDir.path}/drift.json';
    File(driftPath).writeAsStringSync(renderTrustManifest(mutated));
    final driftResult = await Process.run(Platform.resolvedExecutable, [
      'run',
      'bin/doxa.dart',
      'trust',
      '--export',
      exportPath,
      '--verify',
      driftPath,
    ]);
    expect(driftResult.exitCode, 1);
    expect(driftResult.stdout, isEmpty);
    expect(driftResult.stderr, contains('doxa_stdlib/stdlib/natTheory/even0'));
    expect(driftResult.stderr, contains('trust.opaque'));
    expect(driftResult.stderr, contains('found true'));
  }, timeout: const Timeout(Duration(minutes: 2)));
}
