/// The review command reports the statement, dependencies, SCC, trust
/// flags, source-level outline, and a diff against a previous export.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/audit.dart';
import 'package:doxa_tooling/src/export.dart';
import 'package:doxa_tooling/src/review.dart';
import 'package:test/test.dart';

const _fixture = 'test/fixtures/review_fixture.doxa';
const _tacticMetaFixture = 'test/fixtures/tactic_indexed_induction_meta.doxa';

Map<String, Object?> _declaration(Map<String, Object?> json, String name) {
  final declarations =
      (json['declarations']! as List).cast<Map<String, Object?>>();
  return declarations.firstWhere(
    (declaration) => declaration['id'].toString().endsWith('/$name'),
  );
}

Map<String, Object?> _review(
  String path, {
  String? declaration,
  String? previous,
}) {
  final result = reviewFile(
    path: path,
    declaration: declaration,
    previousExportPath: previous,
  );
  return jsonDecode(result.text) as Map<String, Object?>;
}

void main() {
  test('the review reports the statement, dependencies, and trust flags', () {
    final json = _review(_fixture);
    expect(json['formatVersion'], 1);
    expect(json['fragment'], 'review-v1');

    final plain = _declaration(json, 'plain');
    final statement = plain['statement']! as Map<String, Object?>;
    expect(statement['type'], 'Eq Nat zero zero');
    expect(statement['hash'], matches(RegExp(r'^[0-9a-f]{64}$')));
    expect(
      plain['dependencies'],
      containsAll(<String>[
        'doxa_stdlib/stdlib/nat/Nat',
        'doxa_stdlib/stdlib/prelude/Eq',
      ]),
    );
    expect(plain['trust'], {
      'opaque': false,
      'quotient': false,
      'sprop': false,
      'tacticBlockHeadline': false,
    });
    expect(plain['tacticBlocks'], isEmpty);
    expect(plain['recursion'], isNull);
    expect(plain['restsOn'], isEmpty);

    expect(
      (_declaration(json, 'opaqueZero')['trust']! as Map)['opaque'],
      isTrue,
    );
    expect((_declaration(json, 'inject')['trust']! as Map)['quotient'], isTrue);
    expect(
      (_declaration(json, 'totalEq')['trust']! as Map)['quotient'],
      isTrue,
    );
    expect(_declaration(json, 'useTotalEq')['restsOn'], [
      {
        'id': 'review_fixture/totalEq',
        'kinds': ['quotient'],
      },
    ]);
    expect((_declaration(json, 'UnitS')['trust']! as Map)['sprop'], isTrue);
    final byRefl = _declaration(json, 'byRefl');
    expect((byRefl['trust']! as Map)['tacticBlockHeadline'], isTrue);
    final byReflBlocks =
        (byRefl['tacticBlocks']! as List).cast<Map<String, Object?>>();
    expect(byReflBlocks, hasLength(1));
    expect(byReflBlocks.single['kind'], 'headline');
    final byReflSpan = byReflBlocks.single['span']! as Map<String, Object?>;
    final fixtureText = File(_fixture).readAsStringSync();
    expect(
      fixtureText
          .substring(byReflSpan['start']! as int, byReflSpan['end']! as int)
          .trim(),
      startsWith('by {'),
    );
    expect(_declaration(json, 'useByRefl')['restsOn'], [
      {
        'id': 'review_fixture/byRefl',
        'kinds': ['tacticBlock'],
      },
    ]);

    final countdown = _declaration(json, 'countdown');
    expect(countdown['group'], 'review_fixture/group/countdown');
    expect(countdown['scc'], contains('review_fixture/countdown'));
    expect(countdown['recursion'], {
      'form': 'struct',
      'argument': 'n',
      'explicit': false,
      'measure': null,
      'decreasingBy': null,
      'encoding': null,
      'group': 'review_fixture/group/countdown',
      'decreasingArg': 0,
      'arity': 1,
    });
    expect(countdown['restsOn'], isEmpty);

    final have =
        ((_declaration(json, 'outlinedHave')['outline']! as Map)['steps']!
                    as List)
                .single
            as Map<String, Object?>;
    expect(have['kind'], 'have');
    expect(have['name'], 'h');
    final calc =
        ((_declaration(json, 'outlinedCalc')['outline']! as Map)['steps']!
                    as List)
                .single
            as Map<String, Object?>;
    expect(calc['kind'], 'calc');
    expect(calc['type'], 'zero = zero');
    final val =
        ((_declaration(json, 'outlinedVal')['outline']! as Map)['steps']!
                    as List)
                .single
            as Map<String, Object?>;
    expect(val['kind'], 'val');
    expect(val['name'], 'h');
    expect(val['type'], 'Eq Nat zero zero');

    final audit = json['audit']! as Map<String, Object?>;
    final surface = audit['surface']! as Map<String, Object?>;
    expect(surface['opaque'], 1);
    expect(surface['quotient'], 3);
    expect(surface['sprop'], 1);
  });

  test('the human report names the declaration and its trust flags', () {
    final result = reviewFile(path: _fixture, declaration: 'plain');
    expect(result.summary, contains('declaration: review_fixture/plain'));
    expect(result.summary, contains('statement: Eq Nat zero zero'));
    expect(
      result.summary,
      contains('dependencies: doxa_stdlib/stdlib/nat/Nat'),
    );
    expect(
      result.summary,
      contains(
        'trust: opaque no, quotient no, SProp no, '
        'tactic-block headline no',
      ),
    );
    expect(result.summary, contains('tactic blocks: none'));
    expect(result.summary, contains('recursion: none'));
    expect(result.summary, contains('restsOn: none'));
    expect(result.summary, contains('outline: none found in the source.'));
  });

  test('the diff reports statement, dependency, and trust changes', () {
    final tempDir = Directory.systemTemp.createTempSync('doxa-review-diff-');
    final tempPath = 'test/fixtures/review_diff_fixture_$pid.doxa';
    final tempFile = File(tempPath);
    addTearDown(() {
      if (tempFile.existsSync()) tempFile.deleteSync();
      if (tempDir.existsSync()) tempDir.deleteSync(recursive: true);
    });

    final original = File(_fixture).readAsStringSync();
    tempFile.writeAsStringSync(original);
    final root = moduleIdForPath(tempPath);
    exportFragment(
      root: SourceFile(filename: tempPath, text: original),
      allowedModules: {...rationalModules, root},
      fragmentName: 'review-v1',
      outDir: tempDir,
      allowReservedTerms: true,
    );
    final previous = '${tempDir.path}/export.json';

    final changed = original
        .replaceFirst(
          'val plain: Eq Nat zero zero := refl zero',
          'val plain: Eq Nat zero (plus zero zero) := refl zero',
        )
        .replaceFirst(
          'val dep: Eq Nat zero zero := refl zero',
          'val dep: Eq Nat zero zero := eqSelf zero',
        )
        .replaceFirst(
          'opaque val opaqueZero: Nat := zero',
          'val opaqueZero: Nat := zero',
        )
        .replaceFirst(
          'theorem byRefl: Eq Nat zero zero := by {\n  refl\n  }',
          'theorem byRefl: Eq Nat zero zero := refl zero',
        )
        .replaceFirst(
          'fun countdown(n: Nat): Nat := match n {',
          'fun countdown(n: Nat): Nat {struct n} := match n {',
        );
    expect(changed, isNot(original));
    tempFile.writeAsStringSync(changed);

    final json = _review(tempPath, previous: previous);
    final diff = json['diff']! as Map<String, Object?>;
    expect(diff['status'], 'present');

    final statements =
        (diff['statementChanges']! as List).cast<Map<String, Object?>>();
    expect(statements.map((change) => change['id']), contains('$root/plain'));

    final dependencies =
        (diff['dependencyChanges']! as List).cast<Map<String, Object?>>();
    final dep = dependencies.firstWhere(
      (change) => change['id'] == '$root/dep',
    );
    expect(dep['added'], contains('doxa_stdlib/stdlib/proofs/eqSelf'));

    final trust = (diff['trustChanges']! as List).cast<Map<String, Object?>>();
    final opaque = trust.firstWhere(
      (change) => change['id'] == '$root/opaqueZero',
    );
    expect(opaque['flag'], 'opaque');
    expect(opaque['from'], isTrue);
    expect(opaque['to'], isFalse);

    final tacticChange = trust.firstWhere(
      (change) =>
          change['id'] == '$root/byRefl' && change['flag'] == 'tacticBlocks',
    );
    final removedBlocks =
        (tacticChange['removed']! as List).cast<Map<String, Object?>>();
    expect(removedBlocks, hasLength(1));
    expect(removedBlocks.single['kind'], 'headline');
    expect(tacticChange['added'], isEmpty);
    expect(tacticChange['changed'], isEmpty);

    final recursionChange = trust.firstWhere(
      (change) =>
          change['id'] == '$root/countdown' && change['flag'] == 'recursion',
    );
    expect(
      (recursionChange['from']! as Map<String, Object?>)['explicit'],
      isFalse,
    );
    expect(
      (recursionChange['to']! as Map<String, Object?>)['explicit'],
      isTrue,
    );

    final restsOnChange = trust.firstWhere(
      (change) =>
          change['id'] == '$root/useByRefl' && change['flag'] == 'restsOn',
    );
    expect(restsOnChange['from'], [
      {
        'id': '$root/byRefl',
        'kinds': ['tacticBlock'],
      },
    ]);
    expect(restsOnChange['to'], isEmpty);
    expect(diff['notes'], isEmpty);

    final previousArtifact =
        jsonDecode(File(previous).readAsStringSync()) as Map<String, Object?>;
    final audit = auditArtifact(
      artifact: previousArtifact,
      registryText: File('../docs/STATEMENTS.md').readAsStringSync(),
      registryPath: '../docs/STATEMENTS.md',
    );
    final auditPath = '${tempDir.path}/audit.json';
    File(auditPath).writeAsStringSync(audit.text);

    final supplied = reviewFile(
      path: tempPath,
      exportPath: previous,
      auditPath: auditPath,
    );
    final suppliedJson = jsonDecode(supplied.text) as Map<String, Object?>;
    expect((suppliedJson['audit']! as Map)['source'], 'supplied');
    expect((suppliedJson['audit']! as Map)['matchesExport'], isTrue);
    expect(
      (_declaration(suppliedJson, 'plain')['statement']! as Map)['type'],
      'Eq Nat zero zero',
    );
  }, timeout: const Timeout(Duration(minutes: 2)));

  test('the normal export keeps the rational-v1 hash and no block record', () {
    final dir = Directory.systemTemp.createTempSync('doxa-review-export-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final source = SourceFile(
      filename: '../doxa_stdlib/lib/stdlib/rational.doxa',
      text: File('../doxa_stdlib/lib/stdlib/rational.doxa').readAsStringSync(),
    );
    final result = exportFragment(
      root: source,
      allowedModules: rationalModules,
      fragmentName: 'rational-v1',
      outDir: dir,
    );
    expect(
      sha256.convert(utf8.encode(result.text)).toString(),
      'a8b9528b53fb1a57146ee85f4f2d5765460b922ef8d642fd6235f2e904519a71',
    );
    expect(result.declarationCount, 638);
    final json = jsonDecode(result.text) as Map<String, Object?>;
    final core = json['core']! as Map<String, Object?>;
    expect(core.containsKey('blocks'), isFalse);
    expect(
      (json['manifest']! as Map<String, Object?>)['coreSha256'],
      '34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f',
    );
  }, timeout: const Timeout(Duration(minutes: 2)));

  test('the review export is opt-in', () {
    final source = SourceFile(
      filename: _fixture,
      text: File(_fixture).readAsStringSync(),
    );
    expect(
      () => exportFragment(
        root: source,
        allowedModules: {...rationalModules, moduleIdForPath(_fixture)},
        fragmentName: 'review-v1',
        outDir: Directory.systemTemp,
        write: false,
      ),
      throwsA(isA<ExportError>()),
    );
  });

  test('a parse error in the reviewed file is refused', () {
    final dir = Directory.systemTemp.createTempSync('doxa-review-parse-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final path = '${dir.path}/broken.doxa';
    File(path).writeAsStringSync('data D : Type { d : D; }\nval bad : D :=\n');

    expect(
      () => reviewFile(path: path),
      throwsA(
        isA<ReviewError>()
            .having((e) => e.kind, 'kind', 'ReviewParseFailed')
            .having(
              (e) => e.message,
              'message',
              contains('expected an expression'),
            ),
      ),
    );
  });

  test('the human report shows recursion, tactic blocks, and restsOn', () {
    final nested = reviewFile(path: _fixture, declaration: 'useByRefl');
    expect(
      nested.summary,
      contains('restsOn: review_fixture/byRefl (tacticBlock)'),
    );
    final countdown = reviewFile(path: _fixture, declaration: 'countdown');
    expect(
      countdown.summary,
      contains(
        'recursion: struct n, default, '
        'group review_fixture/group/countdown, decreasingArg 0, arity 1',
      ),
    );
    final byRefl = reviewFile(path: _fixture, declaration: 'byRefl');
    expect(byRefl.summary, contains('tactic blocks: headline '));
  }, timeout: const Timeout(Duration(minutes: 2)));

  test('the human report shows a nested measured match', () {
    const path = 'test/programs/positive/wf_nested_sub.doxa';
    final result = reviewFile(path: path, declaration: 'subMeasure');
    expect(result.summary, contains('recursion: decreases'));
    expect(result.summary, contains('measure sub m (succ zero)'));
    expect(result.summary, contains('encoding acc-rect'));
    expect(result.summary, contains('nested measured match'));
  }, timeout: const Timeout(Duration(minutes: 2)));

  test('the diff reports a nested measured match change', () {
    final tempDir = Directory.systemTemp.createTempSync('doxa-review-nested-');
    addTearDown(() => tempDir.deleteSync(recursive: true));
    const path = 'test/programs/positive/wf_nested_sub.doxa';
    final source = SourceFile(
      filename: path,
      text: File(path).readAsStringSync(),
    );
    final rootModule = moduleIdForPath(path);
    final exported = exportFragment(
      root: source,
      allowedModules: {...rationalModules, rootModule},
      fragmentName: 'review-v1',
      outDir: tempDir,
      allowReservedTerms: true,
    );
    final artifact = jsonDecode(exported.text) as Map<String, Object?>;
    final semantic =
        (artifact['semantic']! as Map<String, Object?>)['declarations']!
            as List<Object?>;
    final record = semantic.cast<Map<String, Object?>>().firstWhere(
      (entry) => entry['id'] == '$rootModule/subMeasure',
    );
    final recursion = (record['recursion']! as Map).cast<String, Object?>();
    recursion.remove('nestedMeasuredMatch');
    final previousPath = '${tempDir.path}/previous.json';
    File(previousPath).writeAsStringSync(jsonEncode(artifact));

    final json = _review(
      path,
      declaration: 'subMeasure',
      previous: previousPath,
    );
    final diff = json['diff']! as Map<String, Object?>;
    final trustChanges =
        (diff['trustChanges']! as List).cast<Map<String, Object?>>();
    final change = trustChanges.singleWhere(
      (entry) => entry['flag'] == 'recursion',
    );
    final from = (change['from']! as Map).cast<String, Object?>();
    final to = (change['to']! as Map).cast<String, Object?>();
    expect(from.containsKey('nestedMeasuredMatch'), isFalse);
    expect(to['nestedMeasuredMatch'], isTrue);

    final result = reviewFile(
      path: path,
      declaration: 'subMeasure',
      previousExportPath: previousPath,
    );
    final changeLine = result.summary
        .split('\n')
        .firstWhere(
          (line) => line.contains('$rootModule/subMeasure: recursion '),
        );
    final sides = changeLine.split(' -> ');
    expect(sides, hasLength(2));
    expect(sides.first, isNot(contains('nested measured match')));
    expect(sides.last, contains('nested measured match'));
  }, timeout: const Timeout(Duration(minutes: 2)));

  test('the diff compares tactic blocks and restsOn from semantic data', () {
    final tempDir = Directory.systemTemp.createTempSync('doxa-review-trust-');
    addTearDown(() => tempDir.deleteSync(recursive: true));
    final source = SourceFile(
      filename: _fixture,
      text: File(_fixture).readAsStringSync(),
    );
    final exported = exportFragment(
      root: source,
      allowedModules: {...rationalModules, moduleIdForPath(_fixture)},
      fragmentName: 'review-v1',
      outDir: tempDir,
      allowReservedTerms: true,
    );
    final original = exported.text;

    Map<String, Object?> artifactWithByRefl(
      void Function(Map<String, Object?> record) mutate,
    ) {
      final artifact = jsonDecode(original) as Map<String, Object?>;
      final semantic =
          (artifact['semantic']! as Map<String, Object?>)['declarations']!
              as List<Object?>;
      final record = semantic.cast<Map<String, Object?>>().firstWhere(
        (entry) => entry['id'] == 'review_fixture/byRefl',
      );
      mutate(record);
      return artifact;
    }

    final removedPath = '${tempDir.path}/removed.json';
    File(removedPath).writeAsStringSync(
      jsonEncode(artifactWithByRefl((record) => record.remove('tacticBlocks'))),
    );
    final removedJson = _review(_fixture, previous: removedPath);
    final removedDiff = removedJson['diff']! as Map<String, Object?>;
    final removedTrust =
        (removedDiff['trustChanges']! as List).cast<Map<String, Object?>>();
    final addedChange = removedTrust.firstWhere(
      (change) =>
          change['id'] == 'review_fixture/byRefl' &&
          change['flag'] == 'tacticBlocks',
    );
    final addedBlocks =
        (addedChange['added']! as List).cast<Map<String, Object?>>();
    expect(addedBlocks, hasLength(1));
    expect(addedBlocks.single['kind'], 'headline');
    expect(addedChange['removed'], isEmpty);
    expect(addedChange['changed'], isEmpty);
    final restsOnChange = removedTrust.firstWhere(
      (change) =>
          change['id'] == 'review_fixture/useByRefl' &&
          change['flag'] == 'restsOn',
    );
    expect(restsOnChange['from'], isEmpty);
    expect(restsOnChange['to'], [
      {
        'id': 'review_fixture/byRefl',
        'kinds': ['tacticBlock'],
      },
    ]);

    final changedPath = '${tempDir.path}/changed.json';
    File(changedPath).writeAsStringSync(
      jsonEncode(
        artifactWithByRefl((record) {
          final blocks =
              (record['tacticBlocks']! as List).cast<Map<String, Object?>>();
          final span = blocks.single['span'];
          record['tacticBlocks'] = [
            {'kind': 'nested', 'span': span},
          ];
        }),
      ),
    );
    final changedJson = _review(_fixture, previous: changedPath);
    final changedDiff = changedJson['diff']! as Map<String, Object?>;
    final changedTrust =
        (changedDiff['trustChanges']! as List).cast<Map<String, Object?>>();
    final kindChange = changedTrust.firstWhere(
      (change) =>
          change['id'] == 'review_fixture/byRefl' &&
          change['flag'] == 'tacticBlocks',
    );
    expect(kindChange['added'], isEmpty);
    expect(kindChange['removed'], isEmpty);
    final changedBlocks =
        (kindChange['changed']! as List).cast<Map<String, Object?>>();
    expect(changedBlocks, hasLength(1));
    final changedPair = changedBlocks.single;
    expect((changedPair['from']! as Map<String, Object?>)['kind'], 'nested');
    expect((changedPair['to']! as Map<String, Object?>)['kind'], 'headline');
  }, timeout: const Timeout(Duration(minutes: 2)));

  test('an older export without semantic trust fields still reviews', () {
    final tempDir = Directory.systemTemp.createTempSync('doxa-review-old-');
    addTearDown(() => tempDir.deleteSync(recursive: true));
    final source = SourceFile(
      filename: _fixture,
      text: File(_fixture).readAsStringSync(),
    );
    final exported = exportFragment(
      root: source,
      allowedModules: {...rationalModules, moduleIdForPath(_fixture)},
      fragmentName: 'review-v1',
      outDir: tempDir,
      allowReservedTerms: true,
    );
    final artifact = jsonDecode(exported.text) as Map<String, Object?>;
    final semantic =
        (artifact['semantic']! as Map<String, Object?>)['declarations']!
            as List<Object?>;
    for (final value in semantic) {
      final record = (value as Map).cast<String, Object?>();
      record.remove('tacticBlocks');
      record.remove('recursion');
    }
    final oldPath = '${tempDir.path}/old.json';
    File(oldPath).writeAsStringSync(jsonEncode(artifact));
    final result = reviewFile(path: _fixture, exportPath: oldPath);
    final json = jsonDecode(result.text) as Map<String, Object?>;
    final byRefl = _declaration(json, 'byRefl');
    expect((byRefl['trust']! as Map)['tacticBlockHeadline'], isTrue);
    expect(byRefl['tacticBlocks'], isEmpty);
    expect(byRefl['recursion'], isNull);
    expect(_declaration(json, 'useByRefl')['restsOn'], isEmpty);
  }, timeout: const Timeout(Duration(minutes: 2)));

  test('a nested open tactic goal meta reviews without export failure', () {
    final json = _review(_tacticMetaFixture);
    final inIsCons = _declaration(json, 'inIsCons');
    expect(inIsCons['id'], '${moduleIdForPath(_tacticMetaFixture)}/inIsCons');
    final statement = inIsCons['statement']! as Map<String, Object?>;
    expect(
      statement['type'],
      '(_a: Nat) -> (_b: List Nat) -> In _a _b -> '
      'Eq Bool (isConsList _b) true_',
    );
    expect(statement['hash'], matches(RegExp(r'^[0-9a-f]{64}$')));
    final trust = inIsCons['trust']! as Map<String, Object?>;
    expect(trust['tacticBlockHeadline'], isTrue);
  }, timeout: const Timeout(Duration(minutes: 2)));

  test('the CLI emits the review JSON', () async {
    final result = await Process.run(Platform.resolvedExecutable, [
      'run',
      'bin/doxa.dart',
      'review',
      '--json',
      '--decl',
      'plain',
      _fixture,
    ]);
    expect(result.exitCode, 0, reason: result.stderr.toString());
    final json = jsonDecode(result.stdout as String) as Map<String, Object?>;
    final plain = _declaration(json, 'plain');
    expect(plain['statement'], isA<Map<String, Object?>>());
    expect((plain['trust']! as Map)['opaque'], isFalse);
    expect(plain['tacticBlocks'], isEmpty);
    expect(plain['recursion'], isNull);
    expect(plain['restsOn'], isEmpty);
  }, timeout: const Timeout(Duration(minutes: 2)));
}
