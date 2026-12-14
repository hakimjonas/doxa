/// Checker smoke tests and the independence guard.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/artifact.dart' show decodeTerm;
import 'package:doxa_checker/src/checker.dart' show Ctx, inferType;
import 'package:doxa_checker/src/term.dart';
import 'package:doxa_checker/src/value.dart';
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

  test('the mutual-block fixture checks', () {
    final artifact = loadArtifact('test/fixtures/mutual_block.export.json');
    final summary = checkArtifact(artifact);
    expect(summary.fragment, 'toy-v1');
    expect(summary.declarations, 21);
    expect(summary.inductives, 7);
    expect(summary.definitions, 14);
    expect(summary.groups, 0);
    expect(artifact.globals.blocks, [
      ['mutual_block/Even', 'mutual_block/Odd'],
      ['mutual_block/Tree', 'mutual_block/Forest'],
    ]);
    for (final id in [
      'evenToNat',
      'oddToNat',
      'evenSelf',
      'treeSize',
      'forestSize',
    ]) {
      expect(
        artifact.globals.defs.containsKey('mutual_block/$id'),
        isTrue,
        reason: 'missing mutual_block/$id',
      );
    }
  });

  test('the checker agrees with the kernel on the block type and iota', () {
    final artifact = loadArtifact('test/fixtures/mutual_block.export.json');
    final globals = artifact.globals;
    final ctx = Ctx(const <Value>[], const <Value>[], globals);
    const even = 'mutual_block/Even';
    const odd = 'mutual_block/Odd';
    const nat = 'mutual_block/Nat';

    const head = TMutualRec([even, odd], even, [null, null], [
      'ezero',
      'esucc',
      'osucc',
    ]);
    final type = whnf(inferType(ctx, head));
    expect(type, isA<VPi>());
    final motive = (type as VPi).domain;
    expect(motive, isA<VPi>());
    final motiveDomain = whnf((motive as VPi).domain);
    expect(motiveDomain, isA<VData>());
    expect((motiveDomain as VData).name, even);
    final sort = whnf(
      motive.codomain.apply(const VNeutral(NVar(0), <Value>[])),
    );
    expect(sort, isA<VType>());
    expect((sort as VType).level, 0);

    Term natValue(int n) {
      var value = const TConstr(nat, 'zero', <Term>[]);
      for (var i = 0; i < n; i++) {
        value = TConstr(nat, 'succ', <Term>[value]);
      }
      return value;
    }

    Term ezero() => const TConstr(even, 'ezero', <Term>[]);
    Term esucc(Term o) => TConstr(even, 'esucc', <Term>[o]);
    Term osucc(Term e) => TConstr(odd, 'osucc', <Term>[e]);
    Term leaf() => const TConstr('mutual_block/Tree', 'leaf', <Term>[]);
    Term fnil() => const TConstr('mutual_block/Forest', 'fnil', <Term>[]);
    Term node(Term f1, Term f2) =>
        TConstr('mutual_block/Tree', 'node', <Term>[f1, f2]);
    Term fcons(Term t, Term f) =>
        TConstr('mutual_block/Forest', 'fcons', <Term>[t, f]);

    Term normalForm(String id, Term argument) {
      final body = globals.defs['mutual_block/$id']!.body;
      final function = eval(body, Env(const <Value>[], globals));
      return quote(
        apply(function, eval(argument, Env(const <Value>[], globals))),
        0,
      );
    }

    expect(normalForm('evenToNat', ezero()), natValue(0));
    expect(normalForm('evenToNat', esucc(osucc(ezero()))), natValue(2));
    expect(normalForm('oddToNat', osucc(esucc(osucc(ezero())))), natValue(3));
    expect(normalForm('treeSize', leaf()), natValue(0));
    expect(normalForm('forestSize', fnil()), natValue(0));
    expect(
      normalForm('treeSize', node(fcons(leaf(), fnil()), fnil())),
      natValue(2),
    );
    expect(
      normalForm('treeSize', node(fnil(), fcons(leaf(), fnil()))),
      natValue(1),
    );
    expect(normalForm('forestSize', fcons(leaf(), fnil())), natValue(1));

    // The block head applied to the evenToNat prefix and a canonical Even
    // has type Nat.
    final body = globals.defs['mutual_block/evenToNat']!.body;
    final application = TApp(body, esucc(osucc(ezero())));
    final inferred = whnf(inferType(ctx, application));
    expect(inferred, isA<VData>());
    expect((inferred as VData).name, nat);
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
