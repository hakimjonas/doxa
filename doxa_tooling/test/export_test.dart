/// The declaration export: toy golden, manifest, core records, terms,
/// skips, canonical encoding, determinism, and v1 failure modes.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/core_term.dart';
import 'package:doxa_tooling/src/export.dart';
import 'package:test/test.dart';

SourceFile _source(String path) =>
    SourceFile(filename: path, text: File(path).readAsStringSync());

ExportResult _exportToy(Directory out, {bool write = true}) => exportFragment(
  root: _source('test/fixtures/export/toy.doxa'),
  allowedModules: {'toy', preludeModuleId},
  fragmentName: 'toy-v1',
  outDir: out,
  write: write,
);

Map<String, Object?> _json(ExportResult result) =>
    jsonDecode(result.text) as Map<String, Object?>;

bool _containsTag(Object? node, String tag) {
  if (node is Map) {
    if (node['tag'] == tag) return true;
    for (final value in node.values) {
      if (_containsTag(value, tag)) return true;
    }
    return false;
  }
  if (node is List) {
    for (final value in node) {
      if (_containsTag(value, tag)) return true;
    }
  }
  return false;
}

bool _hasProjField(Object? node, String field) {
  if (node is Map) {
    if (node['tag'] == 'proj' && node['field'] == field) return true;
    return node.values.any((value) => _hasProjField(value, field));
  }
  if (node is List) return node.any((value) => _hasProjField(value, field));
  return false;
}

Map<String, Object?> _resolvedCore(Map<String, Object?> artifact) {
  final core = artifact['core'] as Map<String, Object?>;
  final subterms = core['subterms'];
  if (subterms == null) return core;
  final resolver = CoreSubterms(subterms);
  return {
    ...core,
    'declarations': [
      for (final value in core['declarations'] as List<dynamic>)
        resolveCoreDeclaration(
          (value as Map).cast<String, Object?>(),
          resolver,
        ),
    ],
  };
}

Map<String, Object?> _decl(Map<String, Object?> artifact, String id) {
  final decls = _resolvedCore(artifact)['declarations'] as List<dynamic>;
  return decls.cast<Map<String, Object?>>().firstWhere((d) => d['id'] == id);
}

Map<String, Object?> _semantic(Map<String, Object?> artifact, String id) {
  final decls =
      (artifact['semantic'] as Map<String, Object?>)['declarations']
          as List<dynamic>;
  return decls.cast<Map<String, Object?>>().firstWhere((d) => d['id'] == id);
}

const _termFields = {
  'type',
  'body',
  'domain',
  'codomain',
  'fn',
  'arg',
  'motive',
  'scrutinee',
  'expr',
  'args',
  'resultParams',
  'params',
  'indices',
  'sort',
};

int _decodeTerms(Object? node) {
  if (node is Map) {
    var count = 0;
    if (node.containsKey('tag')) {
      expect(node['tag'], isA<String>(), reason: 'term tag must be a string');
      count++;
    }
    for (final entry in node.entries) {
      final key = entry.key;
      final value = entry.value;
      if (key is String && _termFields.contains(key)) {
        if (value is String) {
          fail('term field "$key" is a pretty string: $value');
        }
        if (value == null && key != 'motive') {
          fail('term field "$key" is null');
        }
        count += _decodeTerms(value);
      } else {
        count += _decodeTerms(value);
      }
    }
    return count;
  }
  if (node is List) {
    var count = 0;
    for (final value in node) {
      count += _decodeTerms(value);
    }
    return count;
  }
  return 0;
}

/// The subterm lengths that would carry an optional levels list after
/// [tag] for each compact node tag.
List<int> hasLevelsFor(int tag) => switch (tag) {
  7 => [4],
  8 || 9 => [5],
  16 => [3],
  17 => [6],
  _ => const <int>[],
};

void main() {
  late Directory temp;
  late ExportResult result;
  late Map<String, Object?> artifact;
  late Map<String, Object?> manifest;

  setUpAll(() {
    temp = Directory.systemTemp.createTempSync('doxa-export-');
    result = _exportToy(temp);
    artifact = _json(result);
    manifest = artifact['manifest'] as Map<String, Object?>;
  });

  tearDownAll(() {
    if (temp.existsSync()) temp.deleteSync(recursive: true);
  });

  test('the toy export matches the golden', () {
    final golden =
        File('test/fixtures/export/toy.export.json').readAsStringSync();
    expect(result.text, golden);
  });

  test('manifest fields, modules, hashes, and graph', () {
    expect(manifest['formatVersion'], 3);
    expect(manifest['compiler'], {
      'name': 'doxa',
      'version': File('../VERSION').readAsStringSync().trim(),
    });
    expect(manifest['fragment'], 'toy-v1');
    expect(manifest['capabilities'], [
      'inductives',
      'match-sugar',
      'prelude',
      'projections',
      'proof-irrelevance',
      'universe-polymorphism',
      'universes',
    ]);
    // The prelude Eq is the only level-polymorphic declaration in the toy
    // export; every other declaration omits levelParamCount.
    final toyCore = artifact['core'] as Map<String, Object?>;
    for (final declaration
        in (toyCore['declarations'] as List<dynamic>)
            .cast<Map<String, Object?>>()) {
      if (declaration['id'] == 'doxa_stdlib/stdlib/prelude/Eq') {
        expect(declaration['levelParamCount'], 1);
      } else {
        expect(declaration.containsKey('levelParamCount'), isFalse);
      }
    }
    for (final node
        in (toyCore['subterms'] as List<dynamic>).cast<List<Object?>>()) {
      if (node.isEmpty) continue;
      final tag = node.first;
      if (tag is int && {7, 8, 9, 16, 17}.contains(tag)) {
        final carriesLevels = hasLevelsFor(tag).contains(node.length);
        if (carriesLevels) {
          // Only prelude Eq references carry a level list in this export.
          expect(
            node.contains('doxa_stdlib/stdlib/prelude/Eq'),
            isTrue,
            reason: 'unexpected level list on $node',
          );
        }
      }
    }

    final modules =
        (manifest['modules'] as List<dynamic>).cast<Map<String, Object?>>();
    expect(modules.map((m) => m['id']).toList(), [
      'doxa_stdlib/stdlib/prelude',
      'toy',
    ]);
    String hash(String text) => sha256.convert(utf8.encode(text)).toString();
    for (final module in modules) {
      final id = module['id'] as String;
      final text = switch (id) {
        preludeModuleId => preludeSource,
        'toy' => File('test/fixtures/export/toy.doxa').readAsStringSync(),
        _ => fail('unexpected module $id'),
      };
      expect(module['sha256'], hash(text), reason: id);
    }

    expect((manifest['graph'] as Map<String, Object?>)['modules'], {
      preludeModuleId: <String>[],
      'toy': [preludeModuleId, 'outside'],
    });

    final core = artifact['core'] as Map<String, Object?>;
    expect(
      manifest['coreSha256'],
      sha256.convert(utf8.encode(canonicalJson(core))).toString(),
    );
  });

  test('inductive records carry params, variance, and constructor types', () {
    final toy = _decl(artifact, 'toy/Toy');
    expect(toy['kind'], 'inductive');
    expect(toy['params'], isEmpty);
    expect(toy['paramsCovariant'], isEmpty);
    expect(toy['indices'], isEmpty);
    final ctors =
        (toy['constructors'] as List<dynamic>).cast<Map<String, Object?>>();
    expect(ctors.map((c) => c['name']).toList(), ['zero', 'succ']);
    expect(ctors[0]['resultParams'], isEmpty);
    expect(ctors[0]['type'], {
      'tag': 'data',
      'id': 'toy/Toy',
      'args': <Object?>[],
    });
    expect(ctors[1]['type'], {
      'tag': 'pi',
      'icit': 'explicit',
      'domain': {'tag': 'data', 'id': 'toy/Toy', 'args': <Object?>[]},
      'codomain': {'tag': 'data', 'id': 'toy/Toy', 'args': <Object?>[]},
    });

    final show = _decl(artifact, 'toy/Show');
    expect(show['params'], [
      {
        'name': 'A',
        'type': {
          'tag': 'type',
          'level': {'tag': 'const', 'value': 0},
        },
      },
    ]);
    expect(show['paramsCovariant'], [false]);
    final mkShow =
        (show['constructors'] as List<dynamic>)
            .cast<Map<String, Object?>>()
            .single;
    expect(mkShow['name'], 'mkShow');
    expect(mkShow['resultParams'], [
      {'tag': 'bound', 'index': 1},
    ]);
  });

  test('definitions carry type, body, recursion, and TLet beta', () {
    final answer = _decl(artifact, 'toy/answer');
    expect(answer['kind'], 'definition');
    expect(answer['opaque'], false);
    expect(answer['recursion'], isNull);
    final body = answer['body'] as Map<String, Object?>;
    expect(body['tag'], 'app');
    expect((body['fn'] as Map<String, Object?>)['tag'], 'lam');

    final double = _decl(artifact, 'toy/double');
    expect(double['recursion'], {
      'group': 'toy/group/double',
      'decreasingArg': 0,
      'arity': 1,
    });
    expect(_containsTag(double['body'], 'match'), isTrue);

    final proof = _decl(artifact, 'toy/proof');
    final proofBody = proof['body'] as Map<String, Object?>;
    expect(proofBody['tag'], 'ctor');
    expect(proofBody['data'], 'doxa_stdlib/stdlib/prelude/Eq');
    expect(proofBody['name'], 'refl');
  });

  test('class projections and impls are core declarations', () {
    final projection = _decl(artifact, 'toy/Show.show');
    expect(projection['kind'], 'definition');
    expect(_containsTag(projection['body'], 'proj'), isTrue);
    final impl = _decl(artifact, 'toy/_impl_Show_Toy');
    final body = impl['body'] as Map<String, Object?>;
    expect(body['tag'], 'ctor');
    expect(body['data'], 'toy/Show');
  });

  test('derived recursors and outside modules are skipped', () {
    final skipped =
        (manifest['skipped'] as List<dynamic>).cast<Map<String, Object?>>();
    expect(
      skipped,
      contains(
        equals({
          'module': 'toy',
          'declaration': 'toy/Toy.rec',
          'reason': 'derived-recursor',
        }),
      ),
    );
    expect(
      skipped,
      contains(
        equals({
          'module': 'toy',
          'declaration': 'toy/Show.ind',
          'reason': 'derived-recursor',
        }),
      ),
    );
    expect(
      skipped,
      contains(
        equals({
          'module': 'outside',
          'declaration': null,
          'reason': 'module-outside-fragment',
        }),
      ),
    );
  });

  test('canonical encoding and determinism', () {
    expect(result.text, canonicalJson(jsonDecode(result.text)));
    expect(result.text.contains('\n'), isFalse);

    final second = Directory.systemTemp.createTempSync('doxa-export-2-');
    addTearDown(() => second.deleteSync(recursive: true));
    expect(_exportToy(second).text, result.text);
  });

  test('declaration edges include recursive and constructor references', () {
    final graph = manifest['graph'] as Map<String, Object?>;
    final edges = (graph['edges'] as Map<String, Object?>).map(
      (k, v) => MapEntry(k, (v as List<dynamic>).cast<String>()),
    );
    final decls =
        (artifact['core'] as Map<String, Object?>)['declarations']
            as List<dynamic>;
    expect(edges, hasLength(decls.length));
    expect(edges['toy/double'], contains('toy/Toy'));
    expect(edges['toy/double'], contains('toy/double'));
    expect(edges['toy/Toy'], contains('toy/Toy'));
    expect(edges['toy/Show'], contains('toy/Toy'));
    expect(edges['toy/proof'], contains('toy/answer'));
    expect(edges['toy/proof'], contains('$preludeModuleId/Eq'));
  });

  test('mutual groups carry members and the member recursion group', () {
    expect(manifest['groups'], [
      {
        'id': 'toy/group/double',
        'members': ['double'],
      },
    ]);
    expect(_decl(artifact, 'toy/double')['recursion'], {
      'group': 'toy/group/double',
      'decreasingArg': 0,
      'arity': 1,
    });
  });

  test('semantic layer records kinds, class membership, and hashes', () {
    expect(_semantic(artifact, 'toy/answer')['kind'], 'val');
    expect(_semantic(artifact, 'toy/double')['kind'], 'fun');
    expect(_semantic(artifact, 'toy/Toy')['kind'], 'data');

    final show = _semantic(artifact, 'toy/Show');
    expect(show['kind'], 'typeclass');
    expect(show['class'], {
      'id': 'toy/Show',
      'params': ['A'],
      'superclass': null,
      'methods': ['show'],
    });
    expect(_semantic(artifact, 'toy/Show.show')['class'], {'id': 'toy/Show'});

    final impl = _semantic(artifact, 'toy/_impl_Show_Toy');
    expect(impl['kind'], 'impl');
    expect(impl['class'], {
      'id': 'toy/Show',
      'target': [
        {'tag': 'data', 'id': 'toy/Toy', 'args': <Object?>[]},
      ],
    });
    expect(impl['statementHash'], hasLength(64));
    expect(_semantic(artifact, 'toy/double')['recursion'], {
      'form': 'struct',
      'argument': 't',
      'explicit': false,
      'measure': null,
      'decreasingBy': null,
      'encoding': null,
      'group': 'toy/group/double',
      'decreasingArg': 0,
      'arity': 1,
    });
    expect(_semantic(artifact, 'toy/answer').containsKey('recursion'), isFalse);

    final second = Directory.systemTemp.createTempSync('doxa-export-hash-');
    addTearDown(() => second.deleteSync(recursive: true));
    final secondArtifact = _json(_exportToy(second));
    for (final record
        in (artifact['semantic'] as Map<String, Object?>)['declarations']
            as List<dynamic>) {
      final id = (record as Map<String, Object?>)['id'] as String;
      expect(
        _semantic(secondArtifact, id)['statementHash'],
        record['statementHash'],
        reason: id,
      );
    }
  });

  test(
    'semantic class records emit ordered superclasses for multiple parents',
    () {
      final temp = Directory.systemTemp.createTempSync('doxa-export-multi-');
      addTearDown(() => temp.deleteSync(recursive: true));
      final file = File('${temp.path}/multi.doxa')..writeAsStringSync('''
data Nat : Type { zero : Nat; }
typeclass P[A: Type] { fun p(x: A): Nat; }
typeclass Q[A: Type] { fun q(x: A): Nat; }
typeclass One[A: Type]: P[A] { fun one(x: A): Nat; }
typeclass Both[A: Type]: P[A] & Q[A] { fun both(x: A): Nat; }
''');
      final result = exportFragment(
        root: SourceFile(filename: file.path, text: file.readAsStringSync()),
        allowedModules: {'multi', preludeModuleId},
        fragmentName: 'multi-v1',
        outDir: Directory('${temp.path}/out')..createSync(),
        write: false,
      );
      final artifact = _json(result);
      expect(_semantic(artifact, 'multi/P')['class'], {
        'id': 'multi/P',
        'params': ['A'],
        'superclass': null,
        'methods': ['p'],
      });
      expect(
        (_semantic(artifact, 'multi/P')['class'] as Map).containsKey(
          'superclasses',
        ),
        isFalse,
      );
      expect(_semantic(artifact, 'multi/One')['class'], {
        'id': 'multi/One',
        'params': ['A'],
        'superclass': 'multi/P',
        'methods': ['one'],
      });
      expect(
        (_semantic(artifact, 'multi/One')['class'] as Map).containsKey(
          'superclasses',
        ),
        isFalse,
      );
      expect(_semantic(artifact, 'multi/Both')['class'], {
        'id': 'multi/Both',
        'params': ['A'],
        'superclass': null,
        'methods': ['both'],
        'superclasses': ['multi/P', 'multi/Q'],
      });
    },
  );

  test('the artifact decoder sees objects, never term strings', () {
    expect(_decodeTerms(_resolvedCore(artifact)), greaterThan(0));
  });

  test('repeated subterms are serialized once and referenced', () {
    final temp = Directory.systemTemp.createTempSync('doxa-export-share-');
    addTearDown(() => temp.deleteSync(recursive: true));
    final file = File('${temp.path}/share.doxa')..writeAsStringSync(
      'data T : Type {\n'
      '  c : T;\n'
      '}\n'
      '\n'
      'val first : T := c\n'
      '\n'
      'val second : T := c\n',
    );
    final result = exportFragment(
      root: SourceFile(filename: file.path, text: file.readAsStringSync()),
      allowedModules: {'share', preludeModuleId},
      fragmentName: 'share-v1',
      outDir: Directory('${temp.path}/out')..createSync(),
      write: false,
    );
    final artifact = _json(result);
    final core = artifact['core'] as Map<String, Object?>;
    final table =
        (core['subterms'] as List<dynamic>).cast<List<dynamic>>().toList();
    final ctorRefs = <int>[
      for (var i = 0; i < table.length; i++)
        if (table[i].length == 4 &&
            table[i][0] == 8 &&
            table[i][1] == 'share/T' &&
            table[i][2] == 'c')
          i,
    ];
    expect(ctorRefs, hasLength(1), reason: 'the ctor node is shared');

    Map<String, Object?> raw(String id) =>
        ((core['declarations'] as List<dynamic>)
            .cast<Map<String, Object?>>()
            .firstWhere((d) => d['id'] == id));
    final first = raw('share/first');
    final second = raw('share/second');
    expect(first['body'], ctorRefs.single);
    expect(second['body'], ctorRefs.single);
    expect(first['type'], isA<int>());
    expect(first['type'], second['type']);
  });

  test('a package-facade graph exports without a package config', () {
    final temp = Directory.systemTemp.createTempSync('doxa-export-noconfig-');
    addTearDown(() => temp.deleteSync(recursive: true));
    final stdlib = Directory('${temp.path}/lib/stdlib')
      ..createSync(recursive: true);
    const facades = [
      'Bool',
      'Eq',
      'Eqb',
      'Int',
      'List',
      'Nat',
      'Option',
      'Proofs',
      'Prop',
      'Sigma',
    ];
    for (final name in facades) {
      final facadeDir = Directory('${stdlib.path}/$name')..createSync();
      File('${stdlib.path}/$name.doxa').writeAsStringSync('// $name module\n');
      File(
        '${facadeDir.path}/package.doxa',
      ).writeAsStringSync('import "../$name.doxa"\n');
    }
    final rootFile =
        File('${stdlib.path}/Root/package.doxa')
          ..createSync(recursive: true)
          ..writeAsStringSync(
            [
              for (final name in facades) 'import "../$name/package.doxa"',
              'val rootValue := Type',
            ].join('\n\n'),
          );
    final allowed = {
      for (final file
          in Directory(
            '${temp.path}/lib',
          ).listSync(recursive: true).whereType<File>())
        if (file.path.endsWith('.doxa')) moduleIdForPath(file.path),
    };
    final out = Directory('${temp.path}/out')..createSync();
    final source = SourceFile(
      filename: rootFile.path,
      text: rootFile.readAsStringSync(),
    );
    final result = exportFragment(
      root: source,
      allowedModules: allowed,
      fragmentName: 'noconfig-v1',
      outDir: out,
    );
    final packageIds =
        result.moduleHashes.keys
            .where((id) => id.endsWith('/package'))
            .toList();
    expect(packageIds, hasLength(facades.length + 1));
    expect(packageIds.toSet(), hasLength(facades.length + 1));
  });

  test('a duplicate declaration in an imported file cites the prior file', () {
    final temp = Directory.systemTemp.createTempSync('doxa-export-dupe-');
    addTearDown(() => temp.deleteSync(recursive: true));
    final stdlib = Directory('${temp.path}/lib/stdlib')
      ..createSync(recursive: true);
    String padding(int lines) => List.filled(lines, '// padding').join('\n');

    // `Shared` is on line 22 of left.doxa and line 8 of right.doxa.
    // The exporter processes left.doxa first, so the prior declaration
    // lives there and the diagnostic must cite left.doxa:22.
    File('${stdlib.path}/left.doxa').writeAsStringSync(
      '${padding(21)}\ndata Shared : Type {\n  make : Shared;\n}\n',
    );
    File('${stdlib.path}/right.doxa').writeAsStringSync(
      '${padding(7)}\ndata Shared : Type {\n  make : Shared;\n}\n',
    );
    final root =
        File('${stdlib.path}/Dupe/package.doxa')
          ..createSync(recursive: true)
          ..writeAsStringSync(
            'import "../left.doxa"\n\nimport "../right.doxa"\n\n'
            'val probe := Type\n',
          );
    final source = SourceFile(
      filename: root.path,
      text: root.readAsStringSync(),
    );
    final out = Directory('${temp.path}/out')..createSync();
    expect(
      () => exportFragment(
        root: source,
        allowedModules: const <String>{},
        fragmentName: 'dupe-v1',
        outDir: out,
      ),
      throwsA(
        isA<ExportError>()
            .having((e) => e.kind, 'kind', 'ExportElaborationError')
            .having((e) => e.message, 'message', contains('left.doxa:22:1')),
      ),
    );
  });

  test('the rational fragment exports selected counts and content', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-rational-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final second = Directory.systemTemp.createTempSync(
      'doxa-export-rational2-',
    );
    addTearDown(() => second.deleteSync(recursive: true));
    final source = _source('../doxa_stdlib/lib/stdlib/rational.doxa');
    final first = exportFragment(
      root: source,
      allowedModules: rationalModules,
      fragmentName: 'rational-v1',
      outDir: dir,
    );
    final again = exportFragment(
      root: source,
      allowedModules: rationalModules,
      fragmentName: 'rational-v1',
      outDir: second,
    );
    expect(first.declarationCount, 638);
    expect(first.text, again.text);
    expect(first.coreSha256, again.coreSha256);
    expect(
      sha256.convert(utf8.encode(first.text)).toString(),
      'a8b9528b53fb1a57146ee85f4f2d5765460b922ef8d642fd6235f2e904519a71',
    );
    expect(
      first.coreSha256,
      '34e4ce817b863b9f20feed09631223db92b5e1d648f2b0387415331555e91b4f',
    );
    final json = _json(first);
    final rationalCore = json['core'] as Map<String, Object?>;
    final inductiveRecords = (rationalCore['declarations'] as List<dynamic>)
        .cast<Map<String, Object?>>()
        .where((declaration) => declaration['kind'] == 'inductive');
    expect(
      inductiveRecords.any(
        (declaration) => declaration.containsKey('fieldNames'),
      ),
      isFalse,
    );
    final manifest = json['manifest'] as Map<String, Object?>;
    expect(manifest['modules'] as List<dynamic>, hasLength(24));
    expect(
      (manifest['skipped'] as List<dynamic>).where(
        (s) => (s as Map)['reason'] == 'derived-recursor',
      ),
      hasLength(51),
    );
    final edges =
        (manifest['graph'] as Map<String, Object?>)['edges']
            as Map<String, Object?>;
    expect(
      edges['doxa_stdlib/stdlib/rational/ratAdd'],
      contains('doxa_stdlib/stdlib/rational/ratNorm'),
    );
    final semantics =
        (json['semantic'] as Map<String, Object?>)['declarations']
            as List<dynamic>;
    expect(
      semantics.any(
        (s) => (s as Map)['id'] == 'doxa_stdlib/stdlib/rational/_impl_Eqb_Rat',
      ),
      isTrue,
    );
    expect(
      semantics.any(
        (s) =>
            (s as Map)['id'] ==
            'doxa_stdlib/stdlib/rational/_impl_AddMonoid_Rat',
      ),
      isTrue,
    );
    final natWfGroup =
        (manifest['groups'] as List<dynamic>).firstWhere(
              (g) =>
                  (g as Map)['id'] == 'doxa_stdlib/stdlib/proofs/group/natWf',
            )
            as Map;
    expect(natWfGroup['members'], ['natWf']);
    final natWfHelpGroup =
        (manifest['groups'] as List<dynamic>).firstWhere(
              (g) =>
                  (g as Map)['id'] ==
                  'doxa_stdlib/stdlib/proofs/group/natWfHelp',
            )
            as Map;
    expect(natWfHelpGroup['members'], ['natWfHelp']);
    expect((manifest['groups'] as List<dynamic>), hasLength(36));

    final core = json['core'] as Map<String, Object?>;
    final coreDecls =
        (core['declarations'] as List<dynamic>).cast<Map<String, Object?>>();
    Map<String, Object?> byId(String id) =>
        coreDecls.firstWhere((d) => d['id'] == id);
    const natWf = 'doxa_stdlib/stdlib/proofs/natWf';
    const natWfHelp = 'doxa_stdlib/stdlib/proofs/natWfHelp';
    expect(byId(natWf)['recursion'], {
      'group': 'doxa_stdlib/stdlib/proofs/group/natWf',
      'decreasingArg': 0,
      'arity': 1,
    });
    expect(byId(natWfHelp)['recursion'], {
      'group': 'doxa_stdlib/stdlib/proofs/group/natWfHelp',
      'decreasingArg': 3,
      'arity': 4,
    });
    expect(byId('doxa_stdlib/stdlib/algebra/sum')['recursion'], {
      'group': 'doxa_stdlib/stdlib/algebra/group/sum',
      'decreasingArg': 1,
      'arity': 3,
    });
    expect(edges[natWf], contains(natWfHelp));
    expect(edges[natWfHelp], contains(natWfHelp));
    expect(edges[natWfHelp], isNot(contains(natWf)));

    final even0 = _semantic(json, 'doxa_stdlib/stdlib/natTheory/even0');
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
    final modStepLt = _semantic(json, 'doxa_stdlib/stdlib/proofs/modStepLt');
    final modStepBlocks =
        (modStepLt['tacticBlocks']! as List).cast<Map<String, Object?>>();
    expect(modStepBlocks, hasLength(2));
    expect(modStepBlocks.map((block) => block['kind']), everyElement('nested'));

    final divBySub = _semantic(json, 'doxa_stdlib/stdlib/descent/divBySub');
    final divBySubRecursion = divBySub['recursion']! as Map<String, Object?>;
    expect(divBySubRecursion['form'], 'decreases');
    expect(divBySubRecursion['measure'], 'm');
    expect(divBySubRecursion['encoding'], 'acc-rect');
    expect(divBySubRecursion['group'], isNull);
    final divBySubBlock =
        (divBySub['tacticBlocks']! as List).cast<Map<String, Object?>>().single;
    expect(divBySubBlock['kind'], 'decreasing_by');
    expect(divBySubBlock['span'], divBySubRecursion['decreasingBy']);
    final descentSource =
        File('../doxa_stdlib/lib/stdlib/descent.doxa').readAsStringSync();
    final divSpan = divBySubBlock['span']! as Map<String, Object?>;
    expect(
      descentSource
          .substring(divSpan['start']! as int, divSpan['end']! as int)
          .trim(),
      startsWith('decreasing_by'),
    );

    for (final name in ['divGuard', 'modGuard']) {
      final record = _semantic(json, 'doxa_stdlib/stdlib/guardDescent/$name');
      final recursion = record['recursion']! as Map<String, Object?>;
      expect(recursion['form'], 'decreases');
      expect(recursion['measure'], 'm');
      expect(recursion['encoding'], 'acc-rect');
      final block =
          (record['tacticBlocks']! as List).cast<Map<String, Object?>>().single;
      expect(block['kind'], 'decreasing_by');
      expect(block['span'], recursion['decreasingBy']);
    }

    expect(_semantic(json, 'doxa_stdlib/stdlib/proofs/ltLeq')['recursion'], {
      'form': 'struct',
      'argument': 'h',
      'explicit': true,
      'measure': null,
      'decreasingBy': null,
      'encoding': null,
      'group': 'doxa_stdlib/stdlib/proofs/group/ltLeq',
      'decreasingArg': 2,
      'arity': 3,
    });
    expect(_semantic(json, 'doxa_stdlib/stdlib/proofs/natWf')['recursion'], {
      'form': 'struct',
      'argument': 'n',
      'explicit': false,
      'measure': null,
      'decreasingBy': null,
      'encoding': null,
      'group': 'doxa_stdlib/stdlib/proofs/group/natWf',
      'decreasingArg': 0,
      'arity': 1,
    });
    expect(
      _semantic(json, 'doxa_stdlib/stdlib/proofs/natWfHelp')['recursion'],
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
      _semantic(
        json,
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
    final ratAdd = _semantic(json, 'doxa_stdlib/stdlib/rational/ratAdd');
    expect(ratAdd.containsKey('tacticBlocks'), isFalse);
    expect(ratAdd.containsKey('recursion'), isFalse);
  });

  test('a parameterized impl records its target pattern with bound nodes', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-target-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final path = '${dir.path}/target_pattern.doxa';
    const text = '''
data Nat: Type {
  zero: Nat;
  succ: Nat -> Nat;
}

data Bool: Type {
  true_: Bool;
  false_: Bool;
}

data List[A: Type] : Type {
  nil: List A;
  cons: A -> List A -> List A;
}

typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}

impl[A: Eqb] Eqb[List A] {
  fun equals(x: List A, y: List A): Bool := true_;
}
''';
    File(path).writeAsStringSync(text);
    final rootModule = moduleIdForPath(path);
    final result = exportFragment(
      root: SourceFile(filename: path, text: text),
      allowedModules: {rootModule, preludeModuleId},
      fragmentName: 'toy-v1',
      outDir: dir,
    );
    final artifact = _json(result);
    final impl = _semantic(artifact, '$rootModule/_impl_Eqb_List');
    final classRecord = impl['class']! as Map<String, Object?>;
    final target = classRecord['target']! as List<Object?>;
    expect(target, hasLength(1));
    final entry = target.single as Map<String, Object?>;
    expect(entry['tag'], 'data');
    expect(entry['id'], '$rootModule/List');
    final args = entry['args']! as List<Object?>;
    expect(args, hasLength(1));
    final bound = args.single as Map<String, Object?>;
    expect(bound['tag'], 'bound');
    expect(bound['index'], isA<int>());
    expect(bound['index'], greaterThanOrEqualTo(0));
  });

  test('source trust fields attach to the owning declaration', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-trust-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final path = '${dir.path}/trust_semantic.doxa';
    const text = '''
data Nat: Type {
  zero: Nat;
  succ: Nat -> Nat;
}

typeclass Show[A: Type] {
  fun show(x: A): Nat;
}

impl Show[Nat] {
  fun show(x: Nat): Nat := by {
    exact x
    };
}

fun direct(x: Nat): Nat := by { exact x }

fun nested(x: Nat): Nat := match x {
  case zero => by { exact zero }
  case succ y => y
}

val plain: Nat := zero
''';
    File(path).writeAsStringSync(text);
    final rootModule = moduleIdForPath(path);
    final result = exportFragment(
      root: SourceFile(filename: path, text: text),
      allowedModules: {rootModule, preludeModuleId},
      fragmentName: 'toy-v1',
      outDir: dir,
    );
    final artifact = _json(result);
    final impl = _semantic(artifact, '$rootModule/_impl_Show_Nat');
    final implBlocks =
        (impl['tacticBlocks']! as List).cast<Map<String, Object?>>();
    expect(implBlocks, hasLength(1));
    expect(implBlocks.single['kind'], 'nested');
    final implSpan = implBlocks.single['span']! as Map<String, Object?>;
    expect(
      text.substring(implSpan['start']! as int, implSpan['end']! as int).trim(),
      startsWith('by {'),
    );
    expect(
      _semantic(artifact, '$rootModule/Show').containsKey('tacticBlocks'),
      isFalse,
    );
    expect(
      _semantic(artifact, '$rootModule/Show.show').containsKey('tacticBlocks'),
      isFalse,
    );
    final direct = _semantic(artifact, '$rootModule/direct');
    expect(
      ((direct['tacticBlocks']! as List).single as Map)['kind'],
      'headline',
    );
    final nested = _semantic(artifact, '$rootModule/nested');
    expect(((nested['tacticBlocks']! as List).single as Map)['kind'], 'nested');
    expect(
      _semantic(artifact, '$rootModule/plain').containsKey('tacticBlocks'),
      isFalse,
    );
    final semantic =
        (artifact['semantic']! as Map<String, Object?>)['declarations']!
            as List<Object?>;
    final withBlocks = [
      for (final value in semantic)
        if (value is Map && value.containsKey('tacticBlocks')) value['id'],
    ];
    expect(
      withBlocks,
      unorderedEquals([
        '$rootModule/_impl_Show_Nat',
        '$rootModule/direct',
        '$rootModule/nested',
      ]),
    );
  });

  test('auto-encoded functions name their encoding', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-encoded-');
    addTearDown(() => dir.deleteSync(recursive: true));
    const lexPath = 'test/programs/positive/wf_lex.doxa';
    final lexRoot = moduleIdForPath(lexPath);
    final lex = exportFragment(
      root: _source(lexPath),
      allowedModules: {...rationalModules, lexRoot},
      fragmentName: 'toy-v1',
      outDir: dir,
      write: false,
    );
    final lexArtifact = _json(lex);
    final ackRecursion =
        _semantic(lexArtifact, '$lexRoot/ack')['recursion']!
            as Map<String, Object?>;
    expect(ackRecursion['form'], 'decreases');
    expect(ackRecursion['measure'], 'm, n');
    expect(ackRecursion['encoding'], 'lexicographic-tuple');
    expect(ackRecursion['group'], isNull);
    expect(ackRecursion['decreasingArg'], isNull);
    expect(ackRecursion['arity'], isNull);
    final holdBRecursion =
        _semantic(lexArtifact, '$lexRoot/holdB')['recursion']!
            as Map<String, Object?>;
    expect(holdBRecursion['form'], 'decreases');
    expect(holdBRecursion['measure'], 'b, a');
    expect(holdBRecursion['encoding'], 'well-founded');
    expect(holdBRecursion['group'], isNull);
    expect(holdBRecursion['decreasingArg'], isNull);
    expect(holdBRecursion['arity'], isNull);

    const nestedPath = 'test/programs/positive/wf_nested_sub.doxa';
    final nestedRoot = moduleIdForPath(nestedPath);
    final nested = exportFragment(
      root: _source(nestedPath),
      allowedModules: {...rationalModules, nestedRoot},
      fragmentName: 'toy-v1',
      outDir: dir,
      write: false,
    );
    final nestedArtifact = _json(nested);
    final subMeasure = _semantic(nestedArtifact, '$nestedRoot/subMeasure');
    final recursion = subMeasure['recursion']! as Map<String, Object?>;
    expect(recursion['form'], 'decreases');
    expect(recursion['measure'], 'sub m (succ zero)');
    expect(recursion['encoding'], 'acc-rect');
    expect(recursion['nestedMeasuredMatch'], isTrue);
    expect(recursion['decreasingBy'], isNotNull);
    final block =
        (subMeasure['tacticBlocks']! as List)
            .cast<Map<String, Object?>>()
            .single;
    expect(block['kind'], 'decreasing_by');
    expect(block['span'], recursion['decreasingBy']);
  });

  test('exported general-relation and dependent-return artifacts check '
      'independently', () async {
    final dir = Directory.systemTemp.createTempSync('doxa-export-general-');
    addTearDown(() => dir.deleteSync(recursive: true));
    for (final fixture in const [
      (
        'test/fixtures/export/general_relation.doxa',
        'general_relation',
        'downColor',
      ),
      (
        'test/fixtures/export/dependent_return.doxa',
        'dependent_return',
        'grow',
      ),
    ]) {
      final (path, module, declaration) = fixture;
      final root = moduleIdForPath(path);
      expect(root, module);
      final result = exportFragment(
        root: _source(path),
        allowedModules: {root, preludeModuleId},
        fragmentName: 'toy-v1',
        outDir: dir,
        write: false,
      );
      final artifact = _json(result);
      final semantic = _semantic(artifact, '$root/$declaration');
      final recursion = semantic['recursion']! as Map<String, Object?>;
      expect(recursion['encoding'], 'well-founded', reason: declaration);
      expect(recursion['group'], isNull, reason: declaration);
      expect(recursion['decreasingArg'], isNull, reason: declaration);
      expect(recursion['arity'], isNull, reason: declaration);
      final core = _decl(artifact, '$root/$declaration');
      expect(core['recursion'], isNull, reason: declaration);
      final exportPath = '${dir.path}/$module.export.json';
      File(exportPath).writeAsStringSync(result.text);
      final checked = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa_checker.dart',
        '--export',
        exportPath,
      ], workingDirectory: '../doxa_checker');
      expect(checked.exitCode, 0, reason: '$declaration: ${checked.stderr}');
      expect(
        checked.stdout as String,
        contains('doxa_checker: OK'),
        reason: declaration,
      );
    }
  });

  test(
    'exported general match and recursor artifacts check independently',
    () async {
      final dir = Directory.systemTemp.createTempSync('doxa-export-match-');
      addTearDown(() => dir.deleteSync(recursive: true));
      const path = 'test/fixtures/export/general_match.doxa';
      final root = moduleIdForPath(path);
      expect(root, 'general_match');
      final result = exportFragment(
        root: _source(path),
        allowedModules: {root, preludeModuleId},
        fragmentName: 'toy-v1',
        outDir: dir,
        write: false,
      );
      final artifact = _json(result);
      for (final declaration in const ['wild', 'downTree']) {
        final semantic = _semantic(artifact, '$root/$declaration');
        final recursion = semantic['recursion']! as Map<String, Object?>;
        expect(recursion['encoding'], 'well-founded', reason: declaration);
        expect(recursion['group'], isNull, reason: declaration);
        expect(recursion['decreasingArg'], isNull, reason: declaration);
        expect(recursion['arity'], isNull, reason: declaration);
        final core = _decl(artifact, '$root/$declaration');
        expect(core['recursion'], isNull, reason: declaration);
      }
      final exportPath = '${dir.path}/general_match.export.json';
      File(exportPath).writeAsStringSync(result.text);
      final checked = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa_checker.dart',
        '--export',
        exportPath,
      ], workingDirectory: '../doxa_checker');
      expect(checked.exitCode, 0, reason: '${checked.stderr}');
      expect(checked.stdout as String, contains('doxa_checker: OK'));
    },
  );

  test('the exported holdB checks with the independent checker', () async {
    final dir = Directory.systemTemp.createTempSync('doxa-export-holdb-');
    addTearDown(() => dir.deleteSync(recursive: true));
    const lexPath = 'test/programs/positive/wf_lex.doxa';
    final lexRoot = moduleIdForPath(lexPath);
    final result = exportFragment(
      root: _source(lexPath),
      allowedModules: {...rationalModules, lexRoot},
      fragmentName: 'toy-v1',
      outDir: dir,
      write: false,
    );
    final artifact = _json(result);
    final holdB = _semantic(artifact, '$lexRoot/holdB');
    final recursion = holdB['recursion']! as Map<String, Object?>;
    expect(recursion['encoding'], 'well-founded');
    expect(recursion['group'], isNull);
    expect(recursion['decreasingArg'], isNull);
    expect(recursion['arity'], isNull);
    final coreHoldB = _decl(artifact, '$lexRoot/holdB');
    expect(coreHoldB['recursion'], isNull);
    final exportPath = '${dir.path}/export.json';
    File(exportPath).writeAsStringSync(result.text);
    final checked = await Process.run(Platform.resolvedExecutable, [
      'run',
      'bin/doxa_checker.dart',
      '--export',
      exportPath,
    ], workingDirectory: '../doxa_checker');
    expect(checked.exitCode, 0, reason: '${checked.stderr}');
    expect(checked.stdout as String, contains('doxa_checker: OK'));
  });

  test(
    'an unrelated match in a decreasing_by body does not change encoding',
    () {
      final dir = Directory.systemTemp.createTempSync('doxa-export-unrelated-');
      addTearDown(() => dir.deleteSync(recursive: true));
      final path = 'test/fixtures/export/trust_unrelated_match_$pid.doxa';
      final file = File(path);
      addTearDown(() {
        if (file.existsSync()) file.deleteSync();
      });
      const text = '''
import "../../../../doxa_stdlib/lib/stdlib/nat.doxa"

import "../../../../doxa_stdlib/lib/stdlib/proofs.doxa"

import "../../../../doxa_stdlib/lib/stdlib/measureLemmas.doxa"

fun withUnrelatedMatch(m: Nat): Nat decreases (m) decreasing_by {
  exact subStepLt m_
  } := match m {
  case zero => match plus zero zero {
    case zero => zero
    case succ k => k
  }
  case succ m_ => succ (withUnrelatedMatch (sub (succ m_) (succ zero)))
}
''';
      file.writeAsStringSync(text);
      final rootModule = moduleIdForPath(path);
      final result = exportFragment(
        root: SourceFile(filename: path, text: text),
        allowedModules: {...rationalModules, rootModule},
        fragmentName: 'toy-v1',
        outDir: dir,
        write: false,
      );
      final artifact = _json(result);
      final record = _semantic(artifact, '$rootModule/withUnrelatedMatch');
      final recursion = record['recursion']! as Map<String, Object?>;
      expect(recursion['form'], 'decreases');
      expect(recursion['measure'], 'm');
      expect(recursion['encoding'], 'acc-rect');
      expect(recursion.containsKey('nestedMeasuredMatch'), isFalse);
      expect(recursion['decreasingBy'], isNotNull);
      expect(
        ((record['tacticBlocks']! as List).single as Map)['kind'],
        'decreasing_by',
      );
    },
  );

  test('a skipped module drops its corecursive group', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-lex-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final source = _source('test/programs/positive/wf_lex.doxa');
    final result = exportFragment(
      root: source,
      allowedModules: rationalModules,
      fragmentName: 'rational-v1',
      outDir: dir,
    );
    expect(result.declarationCount, 204);
    final manifest = _json(result)['manifest'] as Map<String, Object?>;
    final groups =
        (manifest['groups'] as List<dynamic>).cast<Map<String, Object?>>();
    expect(
      groups.any((group) => (group['id'] as String).contains('wf_lex')),
      isFalse,
    );
    expect(
      (manifest['skipped'] as List<dynamic>).cast<Map<String, Object?>>(),
      contains(
        equals({
          'module': 'wf_lex',
          'declaration': null,
          'reason': 'module-outside-fragment',
        }),
      ),
    );
  });

  test('the Acc.rect fixture matches its export', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-acc-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final result = exportFragment(
      root: _source('test/fixtures/export/acc_rect.doxa'),
      allowedModules: {'acc_rect', preludeModuleId},
      fragmentName: 'toy-v1',
      outDir: dir,
    );
    expect(
      result.text,
      File('test/fixtures/export/acc_rect.export.json').readAsStringSync(),
    );
  });

  test('the mutual-block fixture matches its export', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-mutual-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final result = exportFragment(
      root: _source('test/fixtures/export/mutual_block.doxa'),
      allowedModules: {'mutual_block', preludeModuleId},
      fragmentName: 'toy-v1',
      outDir: dir,
    );
    expect(
      result.text,
      File('test/fixtures/export/mutual_block.export.json').readAsStringSync(),
    );
    final json = _json(result);
    final core = json['core']! as Map<String, Object?>;
    expect(core['blocks'], [
      {
        'members': ['mutual_block/A', 'mutual_block/B', 'mutual_block/C'],
      },
      {
        'members': ['mutual_block/EvenI', 'mutual_block/OddI'],
      },
      {
        'members': ['mutual_block/Even', 'mutual_block/Odd'],
      },
      {
        'members': ['mutual_block/P', 'mutual_block/Q'],
      },
      {
        'members': ['mutual_block/TreeP', 'mutual_block/ForestP'],
      },
      {
        'members': ['mutual_block/Tree', 'mutual_block/Forest'],
      },
    ]);
    final subterms = (core['subterms']! as List<Object?>).cast<List<Object?>>();
    final blockHeads = subterms.where((node) => node.first == 17).toList();
    expect(blockHeads, isNotEmpty);
    expect(
      blockHeads.any(
        (node) =>
            (node[1] as List<Object?>).contains('mutual_block/Even') &&
            node[2] == 'mutual_block/Even' &&
            (node[3] as List<Object?>).length == 2 &&
            (node[4] as List<Object?>).contains('esucc'),
      ),
      isTrue,
    );
    final manifest = json['manifest']! as Map<String, Object?>;
    final skipped =
        (manifest['skipped']! as List<Object?>).cast<Map<String, Object?>>();
    expect(
      skipped,
      contains(
        equals({
          'module': 'mutual_block',
          'declaration': 'mutual_block/Even.Odd.rec',
          'reason': 'derived-recursor',
        }),
      ),
    );
    expect(
      skipped,
      contains(
        equals({
          'module': 'mutual_block',
          'declaration': 'mutual_block/Tree.Forest.ind',
          'reason': 'derived-recursor',
        }),
      ),
    );
    expect(
      skipped,
      contains(
        equals({
          'module': 'mutual_block',
          'declaration': 'mutual_block/A.B.C.rec',
          'reason': 'derived-recursor',
        }),
      ),
    );
    expect(
      skipped,
      contains(
        equals({
          'module': 'mutual_block',
          'declaration': 'mutual_block/EvenI.OddI.rec',
          'reason': 'derived-recursor',
        }),
      ),
    );
    expect(
      skipped,
      contains(
        equals({
          'module': 'mutual_block',
          'declaration': 'mutual_block/P.Q.rect',
          'reason': 'derived-recursor',
        }),
      ),
    );
  });

  test('the differing-telescope mutual fixture exports and checks', () async {
    final dir = Directory.systemTemp.createTempSync(
      'doxa-export-mutual-per-member-',
    );
    addTearDown(() => dir.deleteSync(recursive: true));
    final result = exportFragment(
      root: _source('test/fixtures/export/mutual_per_member.doxa'),
      allowedModules: {'mutual_per_member', preludeModuleId},
      fragmentName: 'mutual-per-member-v1',
      outDir: dir,
    );
    expect(
      result.text,
      File(
        'test/fixtures/export/mutual_per_member.export.json',
      ).readAsStringSync(),
    );
    final json = _json(result);
    final core = json['core']! as Map<String, Object?>;
    expect(core['blocks'], [
      {
        'members': ['mutual_per_member/D', 'mutual_per_member/F'],
      },
    ]);
    final subterms = (core['subterms']! as List<Object?>).cast<List<Object?>>();
    final blockHeads = subterms.where((node) => node.first == 17).toList();
    expect(blockHeads, hasLength(2));
    expect(
      blockHeads.map((node) => node[2]),
      containsAll(['mutual_per_member/D', 'mutual_per_member/F']),
    );

    final exportPath = '${dir.path}/export.json';
    final checked = await Process.run(Platform.resolvedExecutable, [
      'run',
      'bin/doxa_checker.dart',
      '--export',
      exportPath,
    ], workingDirectory: '../doxa_checker');
    expect(checked.exitCode, 0, reason: '${checked.stderr}');
    expect(checked.stdout as String, contains('doxa_checker: OK'));
  });

  test('a polymorphic data declaration exports with concrete Eq levels', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-poly-data-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final path = '${dir.path}/poly_data.doxa';
    File(path).writeAsStringSync('''
data Box.{u}[A: Type (u)] : Type (u) {
  box : (x: A) -> Eq A x x -> Box A;
}
''');
    final root = moduleIdForPath(path);
    final result = exportFragment(
      root: _source(path),
      allowedModules: {root, preludeModuleId},
      fragmentName: 'poly-v1',
      outDir: Directory('${dir.path}/out'),
      write: false,
    );
    final json = _json(result);
    final box = _decl(json, '$root/Box');
    expect(box['levelParamCount'], 1);
    expect(box['params'], [
      {
        'name': 'A',
        'type': {
          'tag': 'type',
          'level': {'tag': 'var', 'index': 0},
        },
      },
    ]);
    final ctor =
        (box['constructors'] as List<dynamic>).single as Map<String, Object?>;
    bool hasEqAtVar0(Object? node) {
      if (node is Map) {
        if (node['tag'] == 'data' &&
            node['id'] == 'doxa_stdlib/stdlib/prelude/Eq') {
          final levels = node['levels'];
          if (levels is List &&
              levels.length == 1 &&
              levels.single is Map &&
              (levels.single as Map)['tag'] == 'var' &&
              (levels.single as Map)['index'] == 0) {
            return true;
          }
        }
        return node.values.any(hasEqAtVar0);
      }
      if (node is List) return node.any(hasEqAtVar0);
      return false;
    }

    expect(hasEqAtVar0(ctor['type']), isTrue);
    expect(result.text, isNot(contains('"tag":"meta"')));
  });

  test('quotient terms carry their quotient sort and export by default', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-quot-sort-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final path = '${dir.path}/quot_sort.doxa';
    File(path).writeAsStringSync('''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

fun rel(x: Nat, y: Nat): Prop := Eq Nat zero zero

val qType : Type := Quot(Nat, rel)
val inject : (p: Nat) -> Quot(Nat, rel) := (p: Nat) => mk p
''');
    final root = moduleIdForPath(path);
    final result = exportFragment(
      root: _source(path),
      allowedModules: {root, preludeModuleId},
      fragmentName: 'review-v1',
      outDir: Directory('${dir.path}/out'),
      write: false,
    );
    final json = _json(result);
    final manifest = json['manifest']! as Map<String, Object?>;
    expect(manifest['capabilities'], contains('quotients'));
    expect(manifest['capabilities'], isNot(contains('quotient-elim')));
    expect(manifest['capabilities'], isNot(contains('sprop')));
    final core = json['core']! as Map<String, Object?>;
    final nodes = (core['subterms']! as List<Object?>).cast<List<Object?>>();
    final quotNode = nodes.firstWhere((node) => node.first == 12);
    expect(quotNode, hasLength(4));
    expect(nodes[quotNode[3] as int].first, anyOf(0, 1, 2));
    final mkNode = nodes.firstWhere((node) => node.first == 13);
    expect(mkNode, hasLength(3));
    expect(nodes[mkNode[2] as int].first, anyOf(0, 1, 2));

    final qType = _resolvedCore(json)['declarations'] as List<dynamic>;
    final qRecord = qType.cast<Map<String, Object?>>().firstWhere(
      (d) => d['id'] == '$root/qType',
    );
    expect(
      decodeCoreTerm(qRecord['body']),
      const TQuot(TData('Nat', <Term>[]), TTop('rel'), TType(LLevel(0))),
    );
    final injectRecord = qType.cast<Map<String, Object?>>().firstWhere(
      (d) => d['id'] == '$root/inject',
    );
    final injectBody = decodeCoreTerm(injectRecord['body']);
    expect(injectBody, isA<TLam>());
    final mkBody = (injectBody as TLam).body;
    expect(mkBody, isA<TQuotMk>());
    expect((mkBody as TQuotMk).sort, const TType(LLevel(0)));
  });

  test(
    'SProp is a default export error and declares sprop only when present',
    () {
      final dir = Directory.systemTemp.createTempSync('doxa-export-sprop-');
      addTearDown(() => dir.deleteSync(recursive: true));

      final spropPath = '${dir.path}/sprop.doxa';
      File(spropPath).writeAsStringSync('''
data S : SProp {
  s : S;
}
''');
      final spropRoot = moduleIdForPath(spropPath);
      expect(
        () => exportFragment(
          root: _source(spropPath),
          allowedModules: {spropRoot, preludeModuleId},
          fragmentName: 'toy-v1',
          outDir: Directory('${dir.path}/out'),
          write: false,
        ),
        throwsA(
          isA<ExportError>().having(
            (e) => e.kind,
            'kind',
            'ExportSPropOutOfFragment',
          ),
        ),
      );
      final spropReview = exportFragment(
        root: _source(spropPath),
        allowedModules: {spropRoot, preludeModuleId},
        fragmentName: 'review-v1',
        outDir: Directory('${dir.path}/out-review'),
        write: false,
        allowReservedTerms: true,
      );
      final spropManifest =
          _json(spropReview)['manifest']! as Map<String, Object?>;
      expect(spropManifest['capabilities'], contains('sprop'));
      expect(spropManifest['capabilities'], isNot(contains('quotients')));
      expect(spropManifest['capabilities'], isNot(contains('quotient-elim')));

      final quotPath = '${dir.path}/quot_only.doxa';
      File(quotPath).writeAsStringSync('''
data Nat : Type {
  zero : Nat;
}

fun rel(x: Nat, y: Nat): Prop := Eq Nat zero zero

val q : Quot(Nat, rel) := mk zero
''');
      final quotRoot = moduleIdForPath(quotPath);
      final quotReview = exportFragment(
        root: _source(quotPath),
        allowedModules: {quotRoot, preludeModuleId},
        fragmentName: 'review-v1',
        outDir: Directory('${dir.path}/out-quot-review'),
        write: false,
        allowReservedTerms: true,
      );
      final quotManifest =
          _json(quotReview)['manifest']! as Map<String, Object?>;
      expect(quotManifest['capabilities'], contains('quotients'));
      expect(quotManifest['capabilities'], isNot(contains('sprop')));
    },
  );

  test('generic export inlines nested open tactic goal metas', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-tactic-meta-');
    addTearDown(() => dir.deleteSync(recursive: true));
    const path = 'test/fixtures/tactic_indexed_induction_meta.doxa';
    final result = exportRootPaths(
      paths: [path],
      fragmentName: 'tactic-meta-v1',
      outDir: Directory('${dir.path}/out'),
      write: false,
    );
    final json = _json(result);
    final id = '${moduleIdForPath(path)}/inIsCons';
    final core = _decl(json, id);
    expect(core['id'], id);
    final semantic = _semantic(json, id);
    expect(semantic['id'], id);
    expect(_containsTag(_resolvedCore(json), 'meta'), isFalse);
  });

  test('quotient_pair exports all five quotient forms by default', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-quot-pair-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final result = exportRootPaths(
      paths: ['test/fixtures/quotient_pair.doxa'],
      fragmentName: 'quotient-v1',
      outDir: Directory('${dir.path}/out'),
      write: false,
    );
    final json = _json(result);
    final manifest = json['manifest']! as Map<String, Object?>;
    expect(manifest['capabilities'], contains('quotients'));
    expect(manifest['capabilities'], contains('quotient-elim'));
    expect(manifest['capabilities'], isNot(contains('sprop')));
    final core = json['core']! as Map<String, Object?>;
    final nodes = (core['subterms']! as List<Object?>).cast<List<Object?>>();
    final tags = {for (final node in nodes) node.first};
    expect(tags, containsAll(<int>[12, 13, 14, 15, 18]));
    final indNode = nodes.firstWhere((node) => node.first == 18);
    expect(indNode, hasLength(3));
    final projNodes = nodes.where((node) => node.first == 11).toList();
    expect(projNodes.map((node) => node[2]), containsAll(<String>['a', 'b']));
    final resolved = _resolvedCore(json);
    for (final tag in const [
      'quot',
      'quotMk',
      'quotLift',
      'quotSound',
      'quotInd',
    ]) {
      expect(_containsTag(resolved, tag), isTrue, reason: tag);
    }
    final pair = _decl(json, 'quotient_pair/Pair');
    expect(pair['fieldNames'], ['a', 'b']);
    final sum = _decl(json, 'quotient_pair/sum');
    expect(_hasProjField(sum['body'], 'a'), isTrue);
    expect(_hasProjField(sum['body'], 'b'), isTrue);
    expect(result.declarationCount, 213);
  });

  test(
    'fieldNames is emitted only for projected single-constructor records',
    () {
      final dir = Directory.systemTemp.createTempSync(
        'doxa-export-fieldnames-',
      );
      addTearDown(() => dir.deleteSync(recursive: true));
      final path = '${dir.path}/records.doxa';
      File(path).writeAsStringSync('''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data Unprojected : Type {
  pairU : (u: Nat) -> (v: Nat) -> Unprojected;
}

data Projected : Type {
  pairP : (x: Nat) -> (y: Nat) -> Projected;
}

fun first(p: Projected): Nat := p.x
''');
      final root = moduleIdForPath(path);
      ExportResult run(Directory out) => exportFragment(
        root: _source(path),
        allowedModules: {root, preludeModuleId},
        fragmentName: 'fields-v1',
        outDir: out,
        write: false,
      );
      final first = run(Directory('${dir.path}/out1'));
      final second = run(Directory('${dir.path}/out2'));
      expect(first.text, second.text);
      final json = _json(first);
      final unprojected = _decl(json, '$root/Unprojected');
      final projected = _decl(json, '$root/Projected');
      expect(unprojected.containsKey('fieldNames'), isFalse);
      expect(projected['fieldNames'], ['x', 'y']);
      final firstBody = _decl(json, '$root/first')['body'];
      expect(_hasProjField(firstBody, 'x'), isTrue);
    },
  );

  test('quotient capabilities follow the forms actually used', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-quot-caps-');
    addTearDown(() => dir.deleteSync(recursive: true));
    const header = '''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

fun rel(x: Nat, y: Nat): Prop := Eq Nat zero zero
''';
    const bodies = <String, String>{
      'lift': '''
val liftNat : Quot(Nat, rel) -> Nat :=
  lift((p: Nat) => zero, (x: Nat) => (y: Nat) => (h: rel x y) => refl zero)
''',
      'sound': '''
val soundNat : (x: Nat) -> (y: Nat) -> rel x y ->
    Eq (Quot(Nat, rel)) (mk x) (mk y) :=
  (x: Nat) => (y: Nat) => (h: rel x y) => Quot.sound h
''',
      'ind': '''
val indNat : (q: Quot(Nat, rel)) -> Eq Nat zero zero :=
  Quot.ind ((p: Nat) => refl zero)
''',
    };
    for (final entry in bodies.entries) {
      final path = '${dir.path}/${entry.key}.doxa';
      File(path).writeAsStringSync('$header\n${entry.value}');
      final root = moduleIdForPath(path);
      final result = exportFragment(
        root: _source(path),
        allowedModules: {root, preludeModuleId},
        fragmentName: 'caps-v1',
        outDir: Directory('${dir.path}/out-${entry.key}'),
        write: false,
      );
      final manifest = _json(result)['manifest']! as Map<String, Object?>;
      expect(
        manifest['capabilities'],
        contains('quotient-elim'),
        reason: entry.key,
      );
      expect(manifest['capabilities'], contains('quotients'));
      expect(manifest['capabilities'], isNot(contains('sprop')));
    }
  });

  test('monomorphic declarations keep their v2 exported forms', () {
    final v2 =
        jsonDecode(
              File(
                '../doxa_checker/test/fixtures/toy.export.json',
              ).readAsStringSync(),
            )
            as Map<String, Object?>;
    expect((v2['manifest']! as Map<String, Object?>)['formatVersion'], 2);
    final v2Resolved = _resolvedCore(v2)['declarations'] as List<dynamic>;
    final v3Resolved = _resolvedCore(artifact)['declarations'] as List<dynamic>;
    Map<String, Map<String, Object?>> byId(Object? decls) => {
      for (final d in (decls as List).cast<Map<String, Object?>>())
        d['id'] as String: d,
    };
    final before = byId(v2Resolved);
    final after = byId(v3Resolved);
    for (final id in before.keys) {
      // Only the prelude Eq declaration and the proof that references it
      // changed, because prelude Eq is now level-polymorphic.
      if (id == 'doxa_stdlib/stdlib/prelude/Eq' || id == 'toy/proof') {
        continue;
      }
      expect(canonicalJson(after[id]), canonicalJson(before[id]), reason: id);
    }
    final eq = after['doxa_stdlib/stdlib/prelude/Eq']!;
    expect(eq['levelParamCount'], 1);
    expect((eq['params']! as List).single, {
      'name': 'A',
      'type': {
        'tag': 'type',
        'level': {'tag': 'var', 'index': 0},
      },
    });
    final proof = after['toy/proof']!;
    expect((proof['type']! as Map)['levels'], [
      {'tag': 'const', 'value': 0},
    ]);
    expect((proof['body']! as Map)['levels'], [
      {'tag': 'const', 'value': 0},
    ]);
    expect(manifest['formatVersion'], 3);
  });

  test('polymorphic export uses level tags and the v3 capability', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-poly-');
    addTearDown(() => dir.deleteSync(recursive: true));
    const path = 'test/fixtures/export/poly_levels.doxa';
    final result = exportFragment(
      root: _source(path),
      allowedModules: {'poly_levels', preludeModuleId},
      fragmentName: 'poly-v1',
      outDir: dir,
      write: false,
    );
    final poly = _json(result);
    final polyManifest = poly['manifest']! as Map<String, Object?>;
    expect(polyManifest['formatVersion'], 3);
    expect(polyManifest['capabilities'], contains('universe-polymorphism'));
    final polySummary = jsonDecode(result.text) as Map<String, Object?>;
    final core = polySummary['core']! as Map<String, Object?>;
    final listDecl = (core['declarations']! as List<dynamic>)
        .cast<Map<String, Object?>>()
        .firstWhere((d) => d['id'] == 'poly_levels/List');
    expect(listDecl['levelParamCount'], 1);
    expect(_decl(polySummary, 'poly_levels/List')['params'], [
      {
        'name': 'A',
        'type': {
          'tag': 'type',
          'level': {'tag': 'var', 'index': 0},
        },
      },
    ]);
    final subterms = (core['subterms']! as List<dynamic>).cast<List<Object?>>();
    expect(
      subterms.any(
        (node) =>
            node.first == 0 &&
            node.length == 2 &&
            node[1].toString() == '[1, 0]',
      ),
      isTrue,
    );
    expect(
      ((core['declarations']! as List<dynamic>)
          .cast<Map<String, Object?>>()
          .firstWhere((d) => d['id'] == 'poly_levels/id'))['levelParamCount'],
      1,
    );
    expect(
      _decl(polySummary, 'poly_levels/sample')['body'],
      isA<Map<String, Object?>>(),
    );
    expect(result.text, isNot(contains('"tag":"meta"')));
  });

  test('alpha-renaming level parameters leaves the core identical', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-alpha-');
    addTearDown(() => dir.deleteSync(recursive: true));
    String source(String levelName) => '''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

val id.{$levelName} : (A: Type $levelName) -> A -> A :=
  (A: Type $levelName) => (x: A) => x

val result : Nat := id Nat zero
''';
    final firstDir = Directory('${dir.path}/first')..createSync();
    final secondDir = Directory('${dir.path}/second')..createSync();
    final firstPath = '${firstDir.path}/renamed.doxa';
    final secondPath = '${secondDir.path}/renamed.doxa';
    File(firstPath).writeAsStringSync(source('u'));
    File(secondPath).writeAsStringSync(source('v'));
    final first = exportFragment(
      root: _source(firstPath),
      allowedModules: {'renamed', preludeModuleId},
      fragmentName: 'alpha-v1',
      outDir: Directory('${dir.path}/out1'),
      write: false,
    );
    final second = exportFragment(
      root: _source(secondPath),
      allowedModules: {'renamed', preludeModuleId},
      fragmentName: 'alpha-v1',
      outDir: Directory('${dir.path}/out2'),
      write: false,
    );
    final a = _json(first);
    final b = _json(second);
    expect(canonicalJson(a['core']), canonicalJson(b['core']));
    expect(
      (a['manifest']! as Map<String, Object?>)['coreSha256'],
      (b['manifest']! as Map<String, Object?>)['coreSha256'],
    );
  });

  test('a parse error in the root file is refused', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-parse-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final source = SourceFile(
      filename: '${dir.path}/broken.doxa',
      text: 'data D : Type { d : D; }\nval bad : D :=\n',
    );

    expect(
      () => exportFragment(
        root: source,
        allowedModules: const <String>{},
        fragmentName: 'broken-v1',
        outDir: Directory('${dir.path}/out'),
        write: false,
      ),
      throwsA(
        isA<ExportError>()
            .having((e) => e.kind, 'kind', 'ExportParseError')
            .having((e) => e.message, 'message', contains('parse error')),
      ),
    );
  });

  test('a parse error in an imported file is refused', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-parse-');
    addTearDown(() => dir.deleteSync(recursive: true));
    File(
      '${dir.path}/broken.doxa',
    ).writeAsStringSync('data D : Type { d : D; }\nval bad : D :=\n');
    final rootPath = '${dir.path}/root.doxa';
    File(rootPath).writeAsStringSync('import "broken.doxa"\nval ok := Type\n');

    expect(
      () => exportFragment(
        root: _source(rootPath),
        allowedModules: const <String>{},
        fragmentName: 'broken-v1',
        outDir: Directory('${dir.path}/out'),
        write: false,
      ),
      throwsA(
        isA<ExportError>()
            .having((e) => e.kind, 'kind', 'ExportParseError')
            .having((e) => e.message, 'message', contains('parse error')),
      ),
    );
  });

  test('a forward-ordered typeclass program exports in source order', () {
    final dir = Directory.systemTemp.createTempSync('doxa-export-forward-');
    addTearDown(() => dir.deleteSync(recursive: true));
    const src = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Child[A: Type]: Parent[A] {
  fun child(x: A): Bool;
}
typeclass Parent[A: Type] {
  fun parent(x: A): Bool;
}
impl Child[Nat] {
  fun child(x: Nat): Bool := true_;
}
impl Parent[Nat] {
  fun parent(x: Nat): Bool := true_;
}
fun parentViaChild[A: Child](x: A): Bool := parent x
val result : Bool := parentViaChild Nat zero
''';
    final filename = '${dir.path}/forward_export.doxa';
    final result = exportFragment(
      root: SourceFile(filename: filename, text: src),
      allowedModules: {moduleIdForPath(filename)},
      fragmentName: 'toy-v1',
      outDir: dir,
    );
    expect(result.declarationCount, greaterThan(0));
    final artifact = jsonDecode(result.text) as Map<String, Object?>;
    final core = artifact['core'] as Map<String, Object?>;
    final ids = [
      for (final entry in core['declarations'] as List<dynamic>)
        (entry as Map<String, Object?>)['id'] as String,
    ];
    final child = ids.indexWhere((id) => id.endsWith('/Child'));
    final parent = ids.indexWhere((id) => id.endsWith('/Parent'));
    final childImpl = ids.indexWhere((id) => id.endsWith('/_impl_Child_Nat'));
    final parentImpl = ids.indexWhere((id) => id.endsWith('/_impl_Parent_Nat'));
    final resultIndex = ids.indexWhere((id) => id.endsWith('/result'));
    expect(child, greaterThanOrEqualTo(0));
    expect(parent, greaterThan(child));
    expect(childImpl, greaterThan(parent));
    expect(parentImpl, greaterThan(childImpl));
    expect(resultIndex, greaterThan(parentImpl));
  });
}
