/// Checker smoke tests and the independence guard.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';

import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/artifact.dart' show canonicalJson, decodeTerm;
import 'package:doxa_checker/src/checker.dart' show Ctx, checkType, inferType;
import 'package:doxa_checker/src/env.dart';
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

Map<String, Object?> _inductiveRecord({
  Object? fieldNames,
  bool indexed = false,
  int ctorCount = 1,
  int argCount = 1,
}) {
  const result = {'tag': 'data', 'id': 'test/R', 'args': <Object?>[]};
  var ctorType = result;
  for (var i = 0; i < argCount; i++) {
    ctorType = {
      'tag': 'pi',
      'icit': 'explicit',
      'domain': result,
      'codomain': ctorType,
    };
  }
  return {
    'id': 'test/R',
    'kind': 'inductive',
    'params': <Object?>[],
    'paramsCovariant': <Object?>[],
    'indices':
        indexed
            ? [
              {'name': 'i', 'type': result},
            ]
            : <Object?>[],
    'sort': {
      'tag': 'type',
      'level': {'tag': 'const', 'value': 0},
    },
    'constructors': [
      for (var i = 0; i < ctorCount; i++)
        {'name': 'mk$i', 'type': ctorType, 'resultParams': <Object?>[]},
    ],
    if (fieldNames != null) 'fieldNames': fieldNames,
  };
}

Map<String, Object?> _artifactWithInductive(Map<String, Object?> record) {
  final core = {
    'declarations': [record],
  };
  final hash = sha256.convert(utf8.encode(canonicalJson(core))).toString();
  return {
    'manifest': {
      'formatVersion': 1,
      'fragment': 'test-v1',
      'capabilities': <Object?>['inductives'],
      'coreSha256': hash,
      'modules': <Object?>[],
      'skipped': <Object?>[],
      'groups': <Object?>[],
      'graph': {'modules': <String, Object?>{}, 'edges': <String, Object?>{}},
    },
    'core': core,
    'semantic': {'declarations': <Object?>[]},
  };
}

Term _ctorType(List<TelescopeEntry> args, Term result) {
  var type = result;
  for (var i = args.length - 1; i >= 0; i--) {
    type = TPi(args[i].type, type, implicit: args[i].implicit);
  }
  return type;
}

DataDecl _dataDecl(
  String name,
  Term sort, {
  List<TelescopeEntry> args = const <TelescopeEntry>[],
}) {
  final id = 'test/$name';
  final ctor = CtorDecl(
    dataName: id,
    name: 'mk',
    args: args,
    resultIndices: const <Term>[],
    resultParams: const <Term>[],
    type: _ctorType(args, TData(id, const <Term>[])),
  );
  return DataDecl(
    id: id,
    module: 'test',
    params: const <TelescopeEntry>[],
    indices: const <TelescopeEntry>[],
    sort: sort,
    ctors: [ctor],
    paramsCovariant: const <bool>[],
    fieldNames: [for (final arg in args) arg.name ?? ''],
  );
}

Artifact _artifactFor(List<DataDecl> data) {
  final globals = Globals(
    defs: const <String, TopDef>{},
    data: {for (final d in data) d.id: d},
    ctors: {
      for (final d in data) d.id: {for (final c in d.ctors) c.name: c},
    },
    groups: const <String, Group>{},
  );
  return Artifact(
    fragment: 'test-v1',
    formatVersion: 3,
    capabilities: const <String>['inductives'],
    coreSha256: '0' * 64,
    globals: globals,
    declarationCount: data.length,
    groupCount: 0,
  );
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

  group('constructor sort and SProp field checks', () {
    const nat = DataDecl(
      id: 'test/Nat',
      module: 'test',
      params: <TelescopeEntry>[],
      indices: <TelescopeEntry>[],
      sort: TType(LConst(0)),
      ctors: [
        CtorDecl(
          dataName: 'test/Nat',
          name: 'zero',
          args: <TelescopeEntry>[],
          resultIndices: <Term>[],
          resultParams: <Term>[],
          type: TData('test/Nat', <Term>[]),
        ),
      ],
      paramsCovariant: <bool>[],
      fieldNames: <String>[],
    );
    final p = _dataDecl('P', const TProp());
    final sp = _dataDecl('SP', const TSProp());

    test('an SProp inductive with an SProp-sorted field checks', () {
      final sbox = _dataDecl(
        'SBox',
        const TSProp(),
        args: const <TelescopeEntry>[
          TelescopeEntry('q', TData('test/SP', <Term>[])),
        ],
      );
      final summary = checkArtifact(_artifactFor([nat, p, sp, sbox]));
      expect(summary.inductives, 4);
    });

    test('an SProp inductive rejects a Type-sorted field', () {
      final sbad = _dataDecl(
        'SBadType',
        const TSProp(),
        args: const <TelescopeEntry>[
          TelescopeEntry('n', TData('test/Nat', <Term>[])),
        ],
      );
      expect(
        () => checkArtifact(_artifactFor([nat, p, sp, sbad])),
        throwsA(
          isA<CheckerError>()
              .having((e) => e.kind, 'kind', 'SPropFieldNotProofIrrelevant')
              .having((e) => e.declaration, 'declaration', 'test/SBadType')
              .having((e) => e.left, 'left', const TData('test/Nat', <Term>[])),
        ),
      );
    });

    test('an SProp inductive rejects a Prop-sorted field', () {
      final sbad = _dataDecl(
        'SBadProp',
        const TSProp(),
        args: const <TelescopeEntry>[
          TelescopeEntry('p', TData('test/P', <Term>[])),
        ],
      );
      expect(
        () => checkArtifact(_artifactFor([nat, p, sp, sbad])),
        throwsA(
          isA<CheckerError>()
              .having((e) => e.kind, 'kind', 'SPropFieldNotProofIrrelevant')
              .having((e) => e.declaration, 'declaration', 'test/SBadProp')
              .having((e) => e.left, 'left', const TData('test/P', <Term>[])),
        ),
      );
    });

    test('a Type 0 inductive rejects a Type 1 field with CtorArgSort', () {
      final bad = _dataDecl(
        'BadType',
        const TType(LConst(0)),
        args: const <TelescopeEntry>[TelescopeEntry('x', TType(LConst(1)))],
      );
      expect(
        () => checkArtifact(_artifactFor([nat, p, sp, bad])),
        throwsA(
          isA<CheckerError>()
              .having((e) => e.kind, 'kind', 'CtorArgSort')
              .having((e) => e.declaration, 'declaration', 'test/BadType'),
        ),
      );
    });

    test('a Type 0 inductive accepts Prop- and SProp-sorted fields', () {
      final good = _dataDecl(
        'Good',
        const TType(LConst(0)),
        args: const <TelescopeEntry>[
          TelescopeEntry('p', TData('test/P', <Term>[])),
          TelescopeEntry('s', TData('test/SP', <Term>[])),
          TelescopeEntry('n', TData('test/Nat', <Term>[])),
        ],
      );
      final summary = checkArtifact(_artifactFor([nat, p, sp, good]));
      expect(summary.inductives, 4);
    });

    test('a Prop inductive accepts a field of any sort', () {
      final propBox = _dataDecl(
        'PropBox',
        const TProp(),
        args: const <TelescopeEntry>[
          TelescopeEntry('n', TData('test/Nat', <Term>[])),
          TelescopeEntry('t', TType(LConst(1))),
          TelescopeEntry('p', TData('test/P', <Term>[])),
          TelescopeEntry('s', TData('test/SP', <Term>[])),
        ],
      );
      final summary = checkArtifact(_artifactFor([nat, p, sp, propBox]));
      expect(summary.inductives, 4);
    });
  });

  test('the quotient_pair fixture checks', () {
    final artifact = loadArtifact('test/fixtures/quotient_pair.export.json');
    final summary = checkArtifact(artifact);
    expect(summary.fragment, 'quotient-v1');
    expect(summary.declarations, 213);
    expect(summary.inductives, 9);
    expect(summary.definitions, 204);
    expect(
      summary.capabilities,
      containsAll(<String>['quotients', 'quotient-elim']),
    );
    expect(summary.capabilities, isNot(contains('sprop')));
  });

  test('a wrong stored quotient sort is rejected', () {
    final artifact = loadArtifact(
      'test/fixtures/quotient_bad_sort.export.json',
    );
    expect(
      () => checkArtifact(artifact),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'TypeMismatch',
        ),
      ),
    );
  });

  group('inductive fieldNames metadata', () {
    test('a valid fieldNames array is parsed with null for unnamed fields', () {
      final loaded = loadArtifact(
        _write(
          _artifactWithInductive(
            _inductiveRecord(fieldNames: ['f', null], argCount: 2),
          ),
        ).path,
      );
      expect(loaded.globals.data['test/R']!.fieldNames, ['f', null]);
    });

    test('core fieldNames takes precedence over the semantic class record', () {
      final withCore = _artifactWithInductive(
        _inductiveRecord(fieldNames: ['f']),
      );
      (withCore['semantic']! as Map<String, Object?>)['declarations'] = [
        {
          'id': 'test/R',
          'kind': 'typeclass',
          'class': {
            'id': 'test/R',
            'methods': ['other'],
            'params': <Object?>[],
            'superclass': null,
          },
        },
      ];
      expect(
        loadArtifact(_write(withCore).path).globals.data['test/R']!.fieldNames,
        ['f'],
      );
      final semanticOnly = _artifactWithInductive(_inductiveRecord());
      (semanticOnly['semantic']! as Map<String, Object?>)['declarations'] = [
        {
          'id': 'test/R',
          'kind': 'typeclass',
          'class': {
            'id': 'test/R',
            'methods': ['f'],
            'params': <Object?>[],
            'superclass': null,
          },
        },
      ];
      expect(
        loadArtifact(
          _write(semanticOnly).path,
        ).globals.data['test/R']!.fieldNames,
        ['f'],
      );
    });

    test('semantic class superclasses build ordered parent field names', () {
      final multi = _artifactWithInductive(_inductiveRecord(argCount: 4));
      (multi['semantic']! as Map<String, Object?>)['declarations'] = [
        {
          'id': 'test/R',
          'kind': 'typeclass',
          'class': {
            'id': 'test/R',
            'methods': ['m1', 'm2'],
            'params': <Object?>[],
            'superclass': null,
            'superclasses': ['test/P', 'test/Q'],
          },
        },
      ];
      expect(
        loadArtifact(_write(multi).path).globals.data['test/R']!.fieldNames,
        ['_super', '_super2', 'm1', 'm2'],
      );

      final single = _artifactWithInductive(_inductiveRecord(argCount: 2));
      (single['semantic']! as Map<String, Object?>)['declarations'] = [
        {
          'id': 'test/R',
          'kind': 'typeclass',
          'class': {
            'id': 'test/R',
            'methods': ['m'],
            'params': <Object?>[],
            'superclass': 'test/P',
          },
        },
      ];
      expect(
        loadArtifact(_write(single).path).globals.data['test/R']!.fieldNames,
        ['_super', 'm'],
      );

      final malformed = _artifactWithInductive(_inductiveRecord(argCount: 2));
      (malformed['semantic']! as Map<String, Object?>)['declarations'] = [
        {
          'id': 'test/R',
          'kind': 'typeclass',
          'class': {
            'id': 'test/R',
            'methods': ['m'],
            'params': <Object?>[],
            'superclass': null,
            'superclasses': ['test/P', 2],
          },
        },
      ];
      expect(
        () => loadArtifact(_write(malformed).path),
        throwsA(
          isA<CheckerError>().having(
            (error) => error.kind,
            'kind',
            'MalformedArtifact',
          ),
        ),
      );
    });

    test('fieldNames rejects wrong length and wrong entry shapes', () {
      final bad = <Map<String, Object?>>[
        _inductiveRecord(fieldNames: ['a', 'b']),
        _inductiveRecord(fieldNames: 'a'),
        _inductiveRecord(fieldNames: [1]),
        _inductiveRecord(fieldNames: ['f', 2], argCount: 2),
      ];
      for (final record in bad) {
        expect(
          () => loadArtifact(_write(_artifactWithInductive(record)).path),
          throwsA(
            isA<CheckerError>().having(
              (error) => error.kind,
              'kind',
              'MalformedInductive',
            ),
          ),
          reason: '$record',
        );
      }
    });

    test('fieldNames rejects indexed and multi-constructor inductives', () {
      final bad = <Map<String, Object?>>[
        _inductiveRecord(fieldNames: ['a'], indexed: true),
        _inductiveRecord(fieldNames: ['a'], ctorCount: 2),
      ];
      for (final record in bad) {
        expect(
          () => loadArtifact(_write(_artifactWithInductive(record)).path),
          throwsA(
            isA<CheckerError>().having(
              (error) => error.kind,
              'kind',
              'MalformedInductive',
            ),
          ),
          reason: '$record',
        );
      }
    });
  });

  test('a multi-argument lambda-headed application checks each argument', () {
    final artifact = loadArtifact('test/fixtures/toy.export.json');
    final ctx = Ctx(const <Value>[], const <Value>[], artifact.globals);
    const toy = TData('toy/Toy', <Term>[]);
    const zero = TConstr('toy/Toy', 'zero', <Term>[]);
    const head = TLam(toy, TLam(toy, TBound(1)));
    const good = TApp(TApp(head, zero), zero);
    checkType(ctx, good, const VData('toy/Toy', <Value>[]));
    const bad = TApp(TApp(head, zero), TType(LConst(0)));
    expect(
      () => checkType(ctx, bad, const VData('toy/Toy', <Value>[])),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'TypeMismatch',
        ),
      ),
    );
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
    expect(summary.declarations, 44);
    expect(summary.inductives, 16);
    expect(summary.definitions, 28);
    expect(summary.groups, 0);
    expect(artifact.globals.blocks, [
      ['mutual_block/A', 'mutual_block/B', 'mutual_block/C'],
      ['mutual_block/EvenI', 'mutual_block/OddI'],
      ['mutual_block/Even', 'mutual_block/Odd'],
      ['mutual_block/P', 'mutual_block/Q'],
      ['mutual_block/TreeP', 'mutual_block/ForestP'],
      ['mutual_block/Tree', 'mutual_block/Forest'],
    ]);
    for (final id in [
      'evenToNat',
      'oddToNat',
      'evenSelf',
      'treeSize',
      'forestSize',
      'treePSize',
      'evenICount',
      'aSize',
      'bSize',
      'cSize',
      'pToNat',
      'qToNat',
    ]) {
      expect(
        artifact.globals.defs.containsKey('mutual_block/$id'),
        isTrue,
        reason: 'missing mutual_block/$id',
      );
    }
  });

  test('the differing-telescope mutual fixture checks and reduces', () {
    final artifact = loadArtifact(
      'test/fixtures/mutual_per_member.export.json',
    );
    final summary = checkArtifact(artifact);
    expect(summary.fragment, 'mutual-per-member-v1');
    expect(summary.declarations, 15);
    expect(summary.inductives, 5);
    expect(summary.definitions, 10);
    expect(summary.groups, 0);
    expect(artifact.globals.blocks, [
      ['mutual_per_member/D', 'mutual_per_member/F'],
    ]);

    final globals = artifact.globals;
    const nat = 'mutual_per_member/Nat';
    Term natValue(int n) {
      var value = const TConstr(nat, 'zero', <Term>[]);
      for (var i = 0; i < n; i++) {
        value = TConstr(nat, 'succ', <Term>[value]);
      }
      return value;
    }

    Term normalForm(String id, List<Term> arguments) {
      final body = globals.defs['mutual_per_member/$id']!.body;
      var value = eval(body, Env(const <Value>[], globals));
      for (final argument in arguments) {
        value = apply(value, eval(argument, Env(const <Value>[], globals)));
      }
      return quote(value, 0);
    }

    expect(
      normalForm('dCount', [
        natValue(0),
        const TTop('mutual_per_member/dDirect'),
      ]),
      natValue(1),
    );
    expect(
      normalForm('fCount', [
        natValue(0),
        const TTop('mutual_per_member/fDirect'),
      ]),
      natValue(1),
    );
    expect(
      normalForm('dCount', [natValue(0), const TTop('mutual_per_member/dPi')]),
      natValue(1),
    );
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
    expect((sort as VType).level, const LConst(0));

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

    // Shared-parameter block: the head takes the parameter first.
    expect(
      normalForm('treePSize', const TTop('mutual_block/pTree1')),
      natValue(2),
    );

    // Indexed two-member block: evenICount 2 evenI2 = 2.
    Term evenI2() => TConstr('mutual_block/EvenI', 'esuccI', <Term>[
      natValue(1),
      TConstr('mutual_block/OddI', 'osuccI', <Term>[
        natValue(0),
        const TConstr('mutual_block/EvenI', 'ezeroI', <Term>[]),
      ]),
    ]);
    final evenICount = globals.defs['mutual_block/evenICount']!.body;
    var indexedValue = eval(evenICount, Env(const <Value>[], globals));
    indexedValue = apply(
      indexedValue,
      eval(natValue(2), Env(const [], globals)),
    );
    indexedValue = apply(indexedValue, eval(evenI2(), Env(const [], globals)));
    expect(quote(indexedValue, 0), natValue(2));

    // Three-member block: each head eliminates a different member.
    Term a0() => const TConstr('mutual_block/A', 'a0', <Term>[]);
    Term b0() => const TConstr('mutual_block/B', 'b0', <Term>[]);
    Term c0() => const TConstr('mutual_block/C', 'c0', <Term>[]);
    Term ca(Term b) => TConstr('mutual_block/A', 'ca', <Term>[b]);
    Term cb(Term c) => TConstr('mutual_block/B', 'cb', <Term>[c]);
    Term cc(Term a) => TConstr('mutual_block/C', 'cc', <Term>[a]);
    expect(normalForm('aSize', ca(cb(cc(a0())))), natValue(3));
    expect(normalForm('bSize', cb(cc(ca(b0())))), natValue(3));
    expect(normalForm('cSize', cc(ca(cb(c0())))), natValue(3));

    // The indexed head applied to its index and a canonical Even has type
    // Nat.
    final indexedApplication = TApp(TApp(evenICount, natValue(2)), evenI2());
    final indexedType = whnf(inferType(ctx, indexedApplication));
    expect(indexedType, isA<VData>());
    expect((indexedType as VData).name, nat);

    // The block head applied to the evenToNat prefix and a canonical Even
    // has type Nat.
    final body = globals.defs['mutual_block/evenToNat']!.body;
    final application = TApp(body, esucc(osucc(ezero())));
    final inferred = whnf(inferType(ctx, application));
    expect(inferred, isA<VData>());
    expect((inferred as VData).name, nat);

    // The sibling-typed Prop block's combined .rect head takes Type 0
    // motives: the inferred motive codomain is Type 0, not Prop.
    const p = 'mutual_block/P';
    const q = 'mutual_block/Q';
    const rectHead = TMutualRec(
      [p, q],
      p,
      [TType(LConst(0)), TType(LConst(0))],
      ['cp', 'cq'],
    );
    final rectType = whnf(inferType(ctx, rectHead));
    expect(rectType, isA<VPi>());
    final rectMotive = (rectType as VPi).domain;
    expect(rectMotive, isA<VPi>());
    final rectMotiveDomain = whnf((rectMotive as VPi).domain);
    expect(rectMotiveDomain, isA<VData>());
    expect((rectMotiveDomain as VData).name, p);
    final rectSort = whnf(
      rectMotive.codomain.apply(const VNeutral(NVar(0), <Value>[])),
    );
    expect(rectSort, isA<VType>());
    expect((rectSort as VType).level, const LConst(0));
  });

  test('a monomorphic v3 artifact checks without level fields', () {
    const path = 'test/fixtures/toy_v3.export.json';
    final artifact = loadArtifact(path);
    final summary = checkArtifact(artifact);
    expect(artifact.formatVersion, 3);
    expect(artifact.capabilities, isNot(contains('universe-polymorphism')));
    expect(summary.fragment, 'toy-v1');
    expect(summary.declarations, 9);
    expect(summary.inductives, 4);
    expect(summary.definitions, 5);
    expect(summary.groups, 1);
    final raw =
        jsonDecode(File(path).readAsStringSync()) as Map<String, Object?>;
    final core = raw['core']! as Map<String, Object?>;
    for (final declaration
        in (core['declarations']! as List<Object?>)
            .cast<Map<String, Object?>>()) {
      expect(declaration.containsKey('levelParamCount'), isFalse);
    }
    for (final node
        in (core['subterms']! as List<Object?>).cast<List<Object?>>()) {
      if (node.isEmpty) continue;
      final tag = node.first;
      if (tag is int && {7, 8, 9, 16, 17}.contains(tag)) {
        expect(node.length, switch (tag) {
          7 => 3,
          8 || 9 => 4,
          16 => 2,
          17 => 5,
          _ => node.length,
        });
      }
    }
  });

  test('a fresh v3 artifact with polymorphic prelude Eq checks', () {
    const path = 'test/fixtures/toy_poly_eq_v3.export.json';
    final artifact = loadArtifact(path);
    final summary = checkArtifact(artifact);
    expect(artifact.formatVersion, 3);
    expect(artifact.capabilities, contains('universe-polymorphism'));
    expect(summary.fragment, 'toy-v1');
    expect(summary.declarations, 9);
    expect(summary.inductives, 4);
    expect(summary.definitions, 5);
    expect(summary.groups, 1);
    final eq = artifact.globals.data['doxa_stdlib/stdlib/prelude/Eq']!;
    expect(eq.levelParamCount, 1);
    expect(eq.params.single.type, const TType(LVar(0)));
    final reflType = eq.ctors.single.type as TPi;
    expect(reflType.domain, const TType(LVar(0)));
    final argPi = reflType.codomain as TPi;
    final result = argPi.codomain as TData;
    expect(result.name, 'doxa_stdlib/stdlib/prelude/Eq');
    expect(result.levels, const [LVar(0)]);
  });

  test('a polymorphic v3 artifact checks with level substitution', () {
    final artifact = loadArtifact('test/fixtures/poly_levels.export.json');
    final summary = checkArtifact(artifact);
    expect(artifact.formatVersion, 3);
    expect(artifact.capabilities, contains('universe-polymorphism'));
    expect(summary.fragment, 'poly-v1');
    expect(summary.declarations, 11);
    expect(summary.inductives, 4);
    expect(summary.definitions, 7);
    expect(summary.groups, 1);
    final globals = artifact.globals;
    final idOne = globals.evalTop('poly_levels/id', const [LConst(1)]);
    expect(idOne, isA<VLam>());
    final domain = (idOne as VLam).domain;
    expect(domain, isA<VType>());
    expect((domain as VType).level, const LConst(1));

    Term natZero() => const TConstr('poly_levels/Nat', 'zero', <Term>[]);
    Term natSucc(Term t) => TConstr('poly_levels/Nat', 'succ', <Term>[t]);
    for (final id in ['sample', 'sampleLevel']) {
      final body = globals.defs['poly_levels/$id']!.body;
      final value = eval(body, Env(const <Value>[], globals));
      expect(quote(value, 0), natSucc(natZero()), reason: id);
    }
  });

  test('alpha-renamed level parameters leave the core identical', () {
    const firstPath = 'test/fixtures/poly_levels.export.json';
    const secondPath = 'test/fixtures/poly_levels_alpha.export.json';
    final first = loadArtifact(firstPath);
    final second = loadArtifact(secondPath);
    final firstSummary = checkArtifact(first);
    final secondSummary = checkArtifact(second);
    expect(first.formatVersion, 3);
    expect(second.formatVersion, 3);
    expect(first.capabilities, second.capabilities);
    expect(first.coreSha256, second.coreSha256);
    expect(firstSummary.declarations, secondSummary.declarations);
    expect(firstSummary.inductives, secondSummary.inductives);
    expect(firstSummary.definitions, secondSummary.definitions);
    expect(firstSummary.groups, secondSummary.groups);
    final firstRaw =
        jsonDecode(File(firstPath).readAsStringSync()) as Map<String, Object?>;
    final secondRaw =
        jsonDecode(File(secondPath).readAsStringSync()) as Map<String, Object?>;
    expect(canonicalJson(firstRaw['core']), canonicalJson(secondRaw['core']));
  });

  test('checker level algebra handles nested imax and guard variables', () {
    const nested = LMax(LMax(LImax(LVar(0), LVar(1)), LVar(2)), LVar(3));
    expect(
      levelEq(
        nested,
        const LMax(LMax(LImax(LVar(0), LVar(1)), LVar(2)), LVar(3)),
      ),
      isTrue,
    );
    expect(
      levelLeq(
        const LImax(LVar(0), LMax(LVar(1), LVar(2))),
        const LMax(LVar(0), LMax(LVar(1), LVar(2))),
      ),
      isTrue,
    );
    expect(
      levelEq(
        const LImax(LVar(0), LMax(LVar(1), LVar(2))),
        const LMax(LVar(0), LMax(LVar(1), LVar(2))),
      ),
      isFalse,
    );
    Level wide = const LVar(0);
    for (var i = 1; i < 20; i++) {
      wide = LMax(wide, LVar(i));
    }
    expect(levelLeq(wide, wide), isTrue);
    expect(
      levelLeq(const LImax(LVar(20), LVar(21)), const LMax(LVar(20), LVar(21))),
      isTrue,
    );
    // The fresh variable for guard u0 must not capture the non-guard u1.
    expect(levelLeq(const LImax(LVar(1), LVar(0)), const LVar(0)), isFalse);
  });

  test('a format version newer than the checker rejects', () {
    final artifact = _toy();
    final manifest = artifact['manifest']! as Map<String, Object?>;
    manifest['formatVersion'] = 4;
    expect(
      () => loadArtifact(_write(artifact).path),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'UnsupportedFormatVersion',
        ),
      ),
    );
  });

  test('a v3 artifact with an unsupported capability is rejected', () {
    final artifact = _toy();
    final manifest = artifact['manifest']! as Map<String, Object?>;
    manifest['capabilities'] = [
      ...(manifest['capabilities']! as List<Object?>),
      'cubical',
    ];
    manifest['formatVersion'] = 3;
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

  test('a malformed or out-of-range level is rejected', () {
    Map<String, Object?> rehashed(
      Map<String, Object?> artifact,
      void Function(Map<String, Object?> core) edit,
    ) {
      final core = artifact['core']! as Map<String, Object?>;
      edit(core);
      final manifest = artifact['manifest']! as Map<String, Object?>;
      manifest['coreSha256'] =
          sha256.convert(utf8.encode(canonicalJson(core))).toString();
      return artifact;
    }

    Object? errorKind(Map<String, Object?> artifact) {
      try {
        loadArtifact(_write(artifact).path);
      } on CheckerError catch (error) {
        return error.kind;
      }
      return null;
    }

    final outOfRange = rehashed(
      jsonDecode(
            File('test/fixtures/poly_levels.export.json').readAsStringSync(),
          )
          as Map<String, Object?>,
      (core) {
        final subterms =
            (core['subterms']! as List<Object?>).cast<List<Object?>>();
        final index = subterms.indexWhere(
          (node) =>
              node.length == 2 &&
              node.first == 0 &&
              node[1] is List &&
              (node[1] as List).first == 1 &&
              (node[1] as List)[1] == 0,
        );
        expect(index >= 0, isTrue);
        subterms[index] = [
          0,
          [1, 1],
        ];
      },
    );
    expect(errorKind(outOfRange), 'MalformedLevel');

    final negative = rehashed(_toy(), (core) {
      final nodes = (core['subterms']! as List<Object?>).cast<List<Object?>>();
      nodes[0] = [
        0,
        [0, -1],
      ];
    });
    expect(errorKind(negative), 'MalformedLevel');
  });

  test('a reference with the wrong level arity is rejected', () {
    final artifact =
        jsonDecode(
              File('test/fixtures/poly_levels.export.json').readAsStringSync(),
            )
            as Map<String, Object?>;
    final core = artifact['core']! as Map<String, Object?>;
    final subterms = (core['subterms']! as List<Object?>).cast<List<Object?>>();
    final nodeIndex = subterms.indexWhere(
      (node) =>
          node.length == 4 && node.first == 7 && node[1] == 'poly_levels/List',
    );
    expect(nodeIndex >= 0, isTrue);
    subterms[nodeIndex] = [7, 'poly_levels/List', subterms[nodeIndex][2]];
    final manifest = artifact['manifest']! as Map<String, Object?>;
    manifest['coreSha256'] =
        sha256.convert(utf8.encode(canonicalJson(core))).toString();
    expect(
      () => loadArtifact(_write(artifact).path),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'LevelInstantiationArity',
        ),
      ),
    );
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
      'cubical',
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

  test('the quotients and quotient-elim capabilities are accepted', () {
    final artifact = _toy();
    final manifest = artifact['manifest']! as Map<String, Object?>;
    manifest['capabilities'] = [
      ...(manifest['capabilities']! as List<Object?>),
      'quotient-elim',
      'quotients',
    ];
    final loaded = loadArtifact(_write(artifact).path);
    expect(loaded.capabilities, contains('quotients'));
    expect(loaded.capabilities, contains('quotient-elim'));
  });

  test('the sprop capability remains unsupported', () {
    final artifact = _toy();
    final manifest = artifact['manifest']! as Map<String, Object?>;
    manifest['capabilities'] = [
      ...(manifest['capabilities']! as List<Object?>),
      'sprop',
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

  test('an arbitrary non-empty fragment name is accepted', () {
    final artifact = _toy();
    final manifest = artifact['manifest']! as Map<String, Object?>;
    manifest['fragment'] = 'stdlib';
    final loaded = loadArtifact(_write(artifact).path);
    expect(loaded.fragment, 'stdlib');
  });

  test('an empty fragment name is rejected', () {
    final artifact = _toy();
    final manifest = artifact['manifest']! as Map<String, Object?>;
    manifest['fragment'] = '';
    expect(
      () => loadArtifact(_write(artifact).path),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'MalformedFragment',
        ),
      ),
    );
  });

  test('a missing fragment name is rejected', () {
    final artifact = _toy();
    final manifest = artifact['manifest']! as Map<String, Object?>;
    manifest.remove('fragment');
    expect(
      () => loadArtifact(_write(artifact).path),
      throwsA(
        isA<CheckerError>().having(
          (error) => error.kind,
          'kind',
          'MalformedFragment',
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
