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

    expect(
      (_declaration(json, 'opaqueZero')['trust']! as Map)['opaque'],
      isTrue,
    );
    expect((_declaration(json, 'inject')['trust']! as Map)['quotient'], isTrue);
    expect((_declaration(json, 'UnitS')['trust']! as Map)['sprop'], isTrue);
    expect(
      (_declaration(json, 'byRefl')['trust']! as Map)['tacticBlockHeadline'],
      isTrue,
    );

    final countdown = _declaration(json, 'countdown');
    expect(countdown['group'], 'review_fixture/group/countdown');
    expect(countdown['scc'], contains('review_fixture/countdown'));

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
    expect(surface['quotient'], 1);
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
    expect(
      diff['notes'],
      contains('tacticBlockHeadline is source-level and is not compared'),
    );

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
      '4c068f8b555d329b20db2ed9668b90e934eb7239c9d28d525bedfa396db9b8f8',
    );
    expect(result.declarationCount, 638);
    final json = jsonDecode(result.text) as Map<String, Object?>;
    final core = json['core']! as Map<String, Object?>;
    expect(core.containsKey('blocks'), isFalse);
    expect(
      (json['manifest']! as Map<String, Object?>)['coreSha256'],
      '4b65483bdcf14ad43d515328d6695893e04bf3265efd86ead51eab9915ffe289',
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
  }, timeout: const Timeout(Duration(minutes: 2)));
}
