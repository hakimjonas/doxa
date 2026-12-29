/// Independent structural-recursion guard tests.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/artifact.dart' show canonicalJson;
import 'package:doxa_checker/src/term.dart';
import 'package:test/test.dart';

Map<String, Object?> _levelJson(Level level) => switch (level) {
  LConst(:final value) => {'tag': 'const', 'value': value},
  LVar(:final index) => {'tag': 'var', 'index': index},
  LSucc(:final of) => {'tag': 'succ', 'of': _levelJson(of)},
  LMax(:final lhs, :final rhs) => {
    'tag': 'max',
    'lhs': _levelJson(lhs),
    'rhs': _levelJson(rhs),
  },
  LImax(:final lhs, :final rhs) => {
    'tag': 'imax',
    'lhs': _levelJson(lhs),
    'rhs': _levelJson(rhs),
  },
};

Map<String, Object?> _term(Term term) => switch (term) {
  TType(:final level) => {'tag': 'type', 'level': _levelJson(level)},
  TProp() => {'tag': 'prop'},
  TSProp() => {'tag': 'sprop'},
  TBound(:final index) => {'tag': 'bound', 'index': index},
  TTop(:final name) => {'tag': 'name', 'id': name},
  TApp(:final fn, :final arg) => {
    'tag': 'app',
    'fn': _term(fn),
    'arg': _term(arg),
  },
  TLam(:final domain, :final body, :final implicit) => {
    'tag': 'lam',
    'icit': implicit ? 'implicit' : 'explicit',
    'domain': _term(domain),
    'body': _term(body),
  },
  TPi(:final domain, :final codomain, :final implicit) => {
    'tag': 'pi',
    'icit': implicit ? 'implicit' : 'explicit',
    'domain': _term(domain),
    'codomain': _term(codomain),
  },
  TData(:final name, :final args) => {
    'tag': 'data',
    'id': name,
    'args': [for (final arg in args) _term(arg)],
  },
  TConstr(:final dataName, :final ctorName, :final args) => {
    'tag': 'ctor',
    'data': dataName,
    'name': ctorName,
    'args': [for (final arg in args) _term(arg)],
  },
  TRec(:final dataName, :final motiveSort, :final branches) => {
    'tag': 'recursor',
    'inductive': dataName,
    'motiveSort': motiveSort == null ? null : _term(motiveSort),
    'branches': branches,
  },
  TMutualRec(
    :final members,
    :final member,
    :final motiveSorts,
    :final branches,
  ) =>
    {
      'tag': 'mutualRecursor',
      'members': members,
      'member': member,
      'motiveSorts': [
        for (final sort in motiveSorts) sort == null ? null : _term(sort),
      ],
      'branches': branches,
    },
  TMatch(:final scrutinee, :final motive, :final cases) => {
    'tag': 'match',
    'scrutinee': _term(scrutinee),
    'motive': motive == null ? null : _term(motive),
    'cases': [
      for (final arm in cases)
        {
          'ctor': arm.ctorName,
          'nBinders': arm.nBinders,
          'body': _term(arm.body),
        },
    ],
  },
  TProj(:final expr, :final field) => {
    'tag': 'proj',
    'expr': _term(expr),
    'field': field,
  },
  TQuot(:final carrier, :final relation, :final sort) => {
    'tag': 'quot',
    'carrier': _term(carrier),
    'relation': _term(relation),
    'sort': _term(sort),
  },
  TQuotMk(:final arg, :final sort) => {
    'tag': 'quotMk',
    'arg': _term(arg),
    'sort': _term(sort),
  },
  TQuotLift(:final fn, :final proof) => {
    'tag': 'quotLift',
    'fn': _term(fn),
    'proof': _term(proof),
  },
  TQuotSound(:final lhs, :final rhs, :final proof) => {
    'tag': 'quotSound',
    'lhs': _term(lhs),
    'rhs': _term(rhs),
    'proof': _term(proof),
  },
  TQuotInd(:final motive, :final proof) => {
    'tag': 'quotInd',
    'motive': _term(motive),
    'proof': _term(proof),
  },
};

Map<String, Object?> _natDecl() => {
  'id': 'test/Nat',
  'kind': 'inductive',
  'params': <Object?>[],
  'indices': <Object?>[],
  'sort': _term(const TType(LConst(0))),
  'paramsCovariant': <Object?>[],
  'constructors': [
    {
      'name': 'zero',
      'type': _term(const TData('test/Nat', <Term>[])),
      'resultParams': <Object?>[],
    },
    {
      'name': 'succ',
      'type': _term(
        const TPi(TData('test/Nat', <Term>[]), TData('test/Nat', <Term>[])),
      ),
      'resultParams': <Object?>[],
    },
  ],
};

Map<String, Object?> _defDecl(
  String bare, {
  required Term type,
  required Term body,
  String? group,
  int? decreasingArg,
  int? arity,
}) => {
  'id': 'test/$bare',
  'kind': 'definition',
  'type': _term(type),
  'body': _term(body),
  'opaque': false,
  'recursion':
      group == null
          ? null
          : {'group': group, 'decreasingArg': decreasingArg, 'arity': arity},
};

Map<String, Object?> _artifact(
  List<Map<String, Object?>> declarations,
  List<Map<String, Object?>> groups, {
  List<Map<String, Object?>>? blocks,
}) {
  final core = <String, Object?>{
    'declarations': declarations,
    if (blocks != null) 'blocks': blocks,
  };
  final hash = sha256.convert(utf8.encode(canonicalJson(core))).toString();
  return {
    'manifest': {
      'formatVersion': 1,
      'fragment': 'toy-v1',
      'capabilities': <Object?>['inductives', 'match-sugar'],
      'coreSha256': hash,
      'modules': <Object?>[],
      'skipped': <Object?>[],
      'graph': {'modules': <String, Object?>{}, 'edges': <String, Object?>{}},
      'groups': groups,
    },
    'core': core,
    'semantic': {'declarations': <Object?>[]},
  };
}

Term _nat() => const TData('test/Nat', <Term>[]);
Term _zero() => const TConstr('test/Nat', 'zero', <Term>[]);
Term _succ(Term arg) => TConstr('test/Nat', 'succ', <Term>[arg]);
Term _top(String bare) => TTop('test/$bare');
Term _natFun() => TPi(_nat(), _nat());
Term _lamNat(Term body) => TLam(_nat(), body);
TApp _app(Term fn, Term arg) => TApp(fn, arg);
TApp _apply(Term fn, List<Term> args) {
  var result = fn;
  for (final arg in args) {
    result = TApp(result, arg);
  }
  return result as TApp;
}

Map<String, Object?> _singleGroup(String bare) => {
  'id': 'test/group/$bare',
  'members': <String>[bare],
};

void _run(Map<String, Object?> artifact) {
  final dir = Directory.systemTemp.createTempSync('doxa_recursion-');
  addTearDown(() {
    if (dir.existsSync()) dir.deleteSync(recursive: true);
  });
  final file = File('${dir.path}/artifact.json')
    ..writeAsStringSync(jsonEncode(artifact));
  checkArtifact(loadArtifact(file.path));
}

void _expectUnverified(
  Map<String, Object?> artifact, {
  required String declaration,
  String? messageContains,
}) {
  final dir = Directory.systemTemp.createTempSync('doxa_recursion-');
  addTearDown(() {
    if (dir.existsSync()) dir.deleteSync(recursive: true);
  });
  final file = File('${dir.path}/artifact.json')
    ..writeAsStringSync(jsonEncode(artifact));
  expect(
    () => checkArtifact(loadArtifact(file.path)),
    throwsA(
      isA<CheckerError>()
          .having((error) => error.kind, 'kind', 'RecursionUnverified')
          .having((error) => error.rule, 'rule', 'CORE 8.4')
          .having((error) => error.declaration, 'declaration', declaration)
          .having(
            (error) => error.message,
            'message',
            messageContains == null ? anything : contains(messageContains),
          ),
    ),
  );
}

Map<String, Object?> _recursiveDouble() {
  final body = _lamNat(
    TMatch(const TBound(0), null, [
      const MatchCase('zero', 0, TConstr('test/Nat', 'zero', <Term>[])),
      MatchCase('succ', 1, _succ(_succ(_app(_top('double'), const TBound(0))))),
    ]),
  );
  return _artifact(
    [
      _natDecl(),
      _defDecl(
        'double',
        type: _natFun(),
        body: body,
        group: 'test/group/double',
        decreasingArg: 0,
        arity: 1,
      ),
    ],
    [_singleGroup('double')],
  );
}

Map<String, Object?> _mutualAcyclic() {
  final f = _lamNat(
    TMatch(const TBound(0), null, [
      const MatchCase('zero', 0, TConstr('test/Nat', 'zero', <Term>[])),
      MatchCase('succ', 1, _app(_top('g'), const TBound(1))),
    ]),
  );
  final g = _lamNat(
    TMatch(const TBound(0), null, [
      const MatchCase('zero', 0, TConstr('test/Nat', 'zero', <Term>[])),
      MatchCase('succ', 1, _app(_top('f'), const TBound(0))),
    ]),
  );
  const group = {
    'id': 'test/group/mutual',
    'members': <String>['f', 'g'],
  };
  return _artifact(
    [
      _natDecl(),
      _defDecl(
        'f',
        type: _natFun(),
        body: f,
        group: 'test/group/mutual',
        decreasingArg: 0,
        arity: 1,
      ),
      _defDecl(
        'g',
        type: _natFun(),
        body: g,
        group: 'test/group/mutual',
        decreasingArg: 0,
        arity: 1,
      ),
    ],
    [group],
  );
}

Map<String, Object?> _mutualCycle() {
  final f = _lamNat(_app(_top('g'), const TBound(0)));
  final g = _lamNat(_app(_top('f'), const TBound(0)));
  const group = {
    'id': 'test/group/mutual',
    'members': <String>['f', 'g'],
  };
  return _artifact(
    [
      _natDecl(),
      _defDecl(
        'f',
        type: _natFun(),
        body: f,
        group: 'test/group/mutual',
        decreasingArg: 0,
        arity: 1,
      ),
      _defDecl(
        'g',
        type: _natFun(),
        body: g,
        group: 'test/group/mutual',
        decreasingArg: 0,
        arity: 1,
      ),
    ],
    [group],
  );
}

Map<String, Object?> _fallbackFailure() {
  final f = TLam(
    _nat(),
    TLam(
      _nat(),
      TMatch(const TBound(1), null, [
        const MatchCase('zero', 0, TConstr('test/Nat', 'zero', <Term>[])),
        MatchCase(
          'succ',
          1,
          _apply(_top('g'), [const TBound(0), _succ(const TBound(0))]),
        ),
      ]),
    ),
  );
  final g = TLam(_nat(), TLam(_nat(), const TBound(0)));
  const group = {
    'id': 'test/group/fallback',
    'members': <String>['f', 'g'],
  };
  return _artifact(
    [
      _natDecl(),
      _defDecl(
        'f',
        type: TPi(_nat(), TPi(_nat(), _nat())),
        body: f,
        group: 'test/group/fallback',
        decreasingArg: 0,
        arity: 2,
      ),
      _defDecl(
        'g',
        type: TPi(_nat(), TPi(_nat(), _nat())),
        body: g,
        group: 'test/group/fallback',
        decreasingArg: 1,
        arity: 2,
      ),
    ],
    [group],
  );
}

Map<String, Object?> _reportedMutualLoop() {
  final fLoop = TLam(
    _nat(),
    TMatch(const TBound(0), null, [
      MatchCase('zero', 0, _app(_top('g'), _succ(const TBound(0)))),
      MatchCase('succ', 1, _zero()),
    ]),
  );
  final g = TLam(
    _nat(),
    TMatch(const TBound(0), null, [
      const MatchCase('zero', 0, TConstr('test/Nat', 'zero', <Term>[])),
      MatchCase('succ', 1, _app(_top('f'), const TBound(0))),
    ]),
  );
  const group = {
    'id': 'test/group/loop',
    'members': <String>['f', 'g'],
  };
  return _artifact(
    [
      _natDecl(),
      _defDecl(
        'f',
        type: _natFun(),
        body: fLoop,
        group: 'test/group/loop',
        decreasingArg: 0,
        arity: 1,
      ),
      _defDecl(
        'g',
        type: _natFun(),
        body: g,
        group: 'test/group/loop',
        decreasingArg: 0,
        arity: 1,
      ),
    ],
    [group],
  );
}

Map<String, Object?> _shadowedParameter() {
  final body = TLam(
    _nat(),
    TMatch(const TBound(0), null, [
      const MatchCase('zero', 0, TConstr('test/Nat', 'zero', <Term>[])),
      MatchCase(
        'succ',
        1,
        TApp(TLam(_nat(), _app(_top('f'), const TBound(0))), const TBound(0)),
      ),
    ]),
  );
  return _artifact(
    [
      _natDecl(),
      _defDecl(
        'f',
        type: _natFun(),
        body: body,
        group: 'test/group/shadow',
        decreasingArg: 0,
        arity: 1,
      ),
    ],
    [
      {
        'id': 'test/group/shadow',
        'members': <String>['f'],
      },
    ],
  );
}

Map<String, Object?> _shadowedSubterm() {
  final body = TLam(
    _nat(),
    TMatch(const TBound(0), null, [
      const MatchCase('zero', 0, TConstr('test/Nat', 'zero', <Term>[])),
      MatchCase(
        'succ',
        1,
        TApp(
          TLam(_nat(), _app(_top('f'), const TBound(0))),
          _succ(const TBound(0)),
        ),
      ),
    ]),
  );
  return _artifact(
    [
      _natDecl(),
      _defDecl(
        'f',
        type: _natFun(),
        body: body,
        group: 'test/group/shadow-subterm',
        decreasingArg: 0,
        arity: 1,
      ),
    ],
    [
      {
        'id': 'test/group/shadow-subterm',
        'members': <String>['f'],
      },
    ],
  );
}

Map<String, Object?> _dataDeclWithThreeConstructors() => {
  'id': 'test/D',
  'kind': 'inductive',
  'params': <Object?>[],
  'indices': <Object?>[],
  'sort': _term(const TType(LConst(0))),
  'paramsCovariant': <Object?>[],
  'constructors': [
    {
      'name': 'd0',
      'type': _term(const TData('test/D', <Term>[])),
      'resultParams': <Object?>[],
    },
    {
      'name': 'd1',
      'type': _term(
        const TPi(TData('test/D', <Term>[]), TData('test/D', <Term>[])),
      ),
      'resultParams': <Object?>[],
    },
    {
      'name': 'd2',
      'type': _term(const TData('test/D', <Term>[])),
      'resultParams': <Object?>[],
    },
  ],
};

Map<String, Object?> _recursorLayout() {
  const dataTerm = TData('test/D', <Term>[]);
  const motive = TLam(TData('test/D', <Term>[]), TData('test/D', <Term>[]));
  const m0 = TConstr('test/D', 'd0', <Term>[]);
  final m1 = TLam(dataTerm, _app(_top('f'), const TBound(0)));
  const scrutinee = TConstr('test/D', 'd0', <Term>[]);
  // Three-constructor recursor layout: [motive, d0 method, d1 method,
  // d2 method, scrutinee]. A later method argument is the simple bound
  // variable `n` (TBound(0)), while the actual scrutinee is not derived
  // from `n`; the earlier d1 method binder is therefore not a subterm.
  final recursor = _apply(
    const TRec('test/D', branches: <String>['d0', 'd1', 'd2']),
    [motive, m0, m1, const TBound(0), scrutinee],
  );
  return _artifact(
    [
      _dataDeclWithThreeConstructors(),
      _defDecl(
        'f',
        type: const TPi(TData('test/D', <Term>[]), TData('test/D', <Term>[])),
        body: TLam(dataTerm, recursor),
        group: 'test/group/layout',
        decreasingArg: 0,
        arity: 1,
      ),
    ],
    [
      {
        'id': 'test/group/layout',
        'members': <String>['f'],
      },
    ],
  );
}

Map<String, Object?> _recursorDefinition({required bool passConstructor}) {
  final motive = _lamNat(_nat());
  final base = _zero();
  final stepBody = _succ(_app(_top('rec'), TBound(passConstructor ? 1 : 0)));
  final step = TLam(_nat(), TLam(_nat(), stepBody));
  final recursor = _apply(
    const TRec('test/Nat', branches: <String>['zero', 'succ']),
    [motive, base, step, const TBound(0)],
  );
  return _artifact(
    [
      _natDecl(),
      _defDecl(
        'rec',
        type: _natFun(),
        body: _lamNat(recursor),
        group: 'test/group/rec',
        decreasingArg: 0,
        arity: 1,
      ),
    ],
    [_singleGroup('rec')],
  );
}

Map<String, Object?> _perMemberDDecl() => {
  'id': 'test/D',
  'kind': 'inductive',
  'params': [
    {'name': 'A', 'type': _term(const TType(LConst(0)))},
  ],
  'indices': <Object?>[],
  'sort': _term(const TType(LConst(0))),
  'paramsCovariant': <Object?>[true],
  'constructors': [
    {
      'name': 'dwrap',
      'type': _term(
        TPi(
          const TType(LConst(0)),
          TPi(_nat(), const TData('test/D', <Term>[TBound(1)])),
        ),
      ),
      'resultParams': [_term(const TBound(1))],
    },
  ],
};

Map<String, Object?> _perMemberFDecl() => {
  'id': 'test/F',
  'kind': 'inductive',
  'params': [
    {'name': 'B', 'type': _term(_nat())},
  ],
  'indices': <Object?>[],
  'sort': _term(const TType(LConst(0))),
  'paramsCovariant': <Object?>[false],
  'constructors': [
    {
      'name': 'fbase',
      'type': _term(TPi(_nat(), const TData('test/F', <Term>[TBound(0)]))),
      'resultParams': [_term(const TBound(0))],
    },
  ],
};

Term _perMemberMotiveD() => TLam(
  const TType(LConst(0)),
  TLam(const TData('test/D', <Term>[TBound(0)]), _nat()),
);

Term _perMemberMotiveF() =>
    TLam(_nat(), TLam(const TData('test/F', <Term>[TBound(0)]), _nat()));

Term _perMemberMethodD() => TLam(
  const TType(LConst(0)),
  TLam(_nat(), _app(_top('nCount'), const TBound(0))),
);

Term _perMemberMethodF() => TLam(_nat(), _zero());

Map<String, Object?> _perMemberArtifact({
  Term? methodD,
  Term? methodF,
  List<String> branches = const <String>['dwrap', 'fbase'],
  List<String> members = const <String>['test/D', 'test/F'],
  String member = 'test/D',
}) {
  final recursor = TMutualRec(members, member, const <Term?>[
    null,
    null,
  ], branches);
  final body = TLam(
    TData('test/D', <Term>[_nat()]),
    _apply(recursor, [
      _perMemberMotiveD(),
      _perMemberMotiveF(),
      methodD ?? _perMemberMethodD(),
      methodF ?? _perMemberMethodF(),
      _nat(),
      const TBound(0),
    ]),
  );
  return _artifact(
    [
      _natDecl(),
      _perMemberDDecl(),
      _perMemberFDecl(),
      _defDecl(
        'dRec',
        type: TPi(TData('test/D', <Term>[_nat()]), _nat()),
        body: body,
        group: 'test/group/rec',
        decreasingArg: 0,
        arity: 1,
      ),
      _defDecl(
        'nCount',
        type: _natFun(),
        body: _lamNat(const TBound(0)),
        group: 'test/group/rec',
        decreasingArg: 0,
        arity: 1,
      ),
    ],
    [
      {
        'id': 'test/group/rec',
        'members': <String>['dRec', 'nCount'],
      },
    ],
    blocks: [
      {
        'members': <String>['test/D', 'test/F'],
      },
    ],
  );
}

void main() {
  test('the toy recursive double passes the guard verifier', () {
    final artifact = loadArtifact('test/fixtures/toy.export.json');
    checkArtifact(artifact);
    expect(artifact.globals.defs['toy/double']!.verified, isTrue);
  });

  test('the rational fragment checks with the guard verifier', () {
    final artifact = loadArtifact(
      'test/fixtures/rational.export.json',
      root: '..',
    );
    final summary = checkArtifact(artifact);
    expect(summary.fragment, 'rational-v1');
    expect(summary.declarations, 638);
    expect(summary.inductives, 27);
    expect(summary.definitions, 611);
    expect(summary.groups, 36);
    var recursive = 0;
    for (final def in artifact.globals.defs.values) {
      if (!def.recursive) continue;
      recursive++;
      expect(def.verified, isTrue, reason: def.id);
    }
    expect(recursive, 37);
  });

  test('a self-call passing the designated parameter unchanged fails', () {
    final artifact = _artifact(
      [
        _natDecl(),
        _defDecl(
          'loop',
          type: _natFun(),
          body: _lamNat(_app(_top('loop'), const TBound(0))),
          group: 'test/group/loop',
          decreasingArg: 0,
          arity: 1,
        ),
      ],
      [_singleGroup('loop')],
    );
    _expectUnverified(
      artifact,
      declaration: 'test/loop',
      messageContains: 'not guarded',
    );
  });

  test('an unguarded call inside every quotient term field is rejected', () {
    final call = _app(_top('loop'), const TBound(0));
    final terms = <Term>[
      TQuot(call, _nat(), _nat()),
      TQuot(_nat(), call, _nat()),
      TQuot(_nat(), _nat(), call),
      TQuotMk(call, _nat()),
      TQuotMk(_nat(), call),
      TQuotLift(call, _nat()),
      TQuotLift(_nat(), call),
      TQuotSound(call, _nat(), _nat()),
      TQuotSound(_nat(), call, _nat()),
      TQuotSound(_nat(), _nat(), call),
      TQuotInd(call, _nat()),
      TQuotInd(_nat(), call),
    ];
    for (final term in terms) {
      final artifact = _artifact(
        [
          _natDecl(),
          _defDecl(
            'loop',
            type: _natFun(),
            body: _lamNat(term),
            group: 'test/group/loop',
            decreasingArg: 0,
            arity: 1,
          ),
        ],
        [_singleGroup('loop')],
      );
      _expectUnverified(
        artifact,
        declaration: 'test/loop',
        messageContains: 'not guarded',
      );
    }
  });

  test('a self-call passing a constructor subterm succeeds', () {
    _run(_recursiveDouble());
  });

  test('an unapplied recursive reference fails', () {
    final artifact = _artifact(
      [
        _natDecl(),
        _defDecl(
          'loop',
          type: _natFun(),
          body: _lamNat(_app(TLam(_natFun(), _zero()), _top('loop'))),
          group: 'test/group/loop',
          decreasingArg: 0,
          arity: 1,
        ),
      ],
      [_singleGroup('loop')],
    );
    _expectUnverified(
      artifact,
      declaration: 'test/loop',
      messageContains: 'not a fully applied call',
    );
  });

  test('an under-applied recursive call fails', () {
    final arityTwoType = TPi(_nat(), _natFun());
    final body = TLam(
      _nat(),
      TLam(
        _nat(),
        _app(TLam(_natFun(), _zero()), _app(_top('f'), const TBound(1))),
      ),
    );
    final artifact = _artifact(
      [
        _natDecl(),
        _defDecl(
          'f',
          type: arityTwoType,
          body: body,
          group: 'test/group/f',
          decreasingArg: 0,
          arity: 2,
        ),
      ],
      [_singleGroup('f')],
    );
    _expectUnverified(
      artifact,
      declaration: 'test/f',
      messageContains: 'under-applied',
    );
  });

  test('an acyclic unchanged-parameter mutual graph is accepted', () {
    final artifact = _mutualAcyclic();
    _run(artifact);
    // Reload to inspect the verified flags set by the check.
    final dir = Directory.systemTemp.createTempSync('doxa_recursion-');
    addTearDown(() {
      if (dir.existsSync()) dir.deleteSync(recursive: true);
    });
    final file = File('${dir.path}/artifact.json')
      ..writeAsStringSync(jsonEncode(artifact));
    final loaded = loadArtifact(file.path);
    checkArtifact(loaded);
    expect(loaded.globals.defs['test/f']!.verified, isTrue);
    expect(loaded.globals.defs['test/g']!.verified, isTrue);
  });

  test('an unguarded mutual cycle fails', () {
    _expectUnverified(
      _mutualCycle(),
      declaration: 'test/g',
      messageContains: 'test/f',
    );
  });

  test('the reported cross-call on succ n is rejected', () {
    _expectUnverified(
      _reportedMutualLoop(),
      declaration: 'test/f',
      messageContains: 'not guarded',
    );
  });

  test('a callee designated argument on a changed parameter is rejected', () {
    _expectUnverified(
      _fallbackFailure(),
      declaration: 'test/f',
      messageContains: 'not guarded',
    );
  });

  test('lambda shadowing of the designated parameter is not a subterm', () {
    _expectUnverified(
      _shadowedParameter(),
      declaration: 'test/f',
      messageContains: 'not guarded',
    );
  });

  test('lambda shadowing of a match subterm is not a subterm', () {
    _expectUnverified(
      _shadowedSubterm(),
      declaration: 'test/f',
      messageContains: 'not guarded',
    );
  });

  test('a later recursor method argument does not make an earlier method '
      'binder a subterm', () {
    _expectUnverified(
      _recursorLayout(),
      declaration: 'test/f',
      messageContains: 'not guarded',
    );
  });

  test('a non-recursive definition with a self-reference fails', () {
    final artifact = _artifact([
      _natDecl(),
      _defDecl('self', type: _natFun(), body: _top('self')),
    ], const []);
    _expectUnverified(
      artifact,
      declaration: 'test/self',
      messageContains: 'references itself',
    );
  });

  test('an encoded Acc.rect definition checks with null recursion', () {
    final artifact = loadArtifact('test/fixtures/acc_rect.export.json');
    final summary = checkArtifact(artifact);
    expect(summary.groups, 0);
    expect(artifact.globals.defs['acc_rect/accRectToy']!.recursive, isFalse);
  });

  test('a recursor method constructor binder is a strict subterm', () {
    _run(_recursorDefinition(passConstructor: true));
  });

  test('a recursor method IH binder is not a strict subterm', () {
    _expectUnverified(
      _recursorDefinition(passConstructor: false),
      declaration: 'test/rec',
      messageContains: 'not guarded',
    );
  });

  test('a guarded per-member mutual recursor application verifies', () {
    final artifact = _perMemberArtifact();
    final dir = Directory.systemTemp.createTempSync('doxa_recursion-');
    addTearDown(() {
      if (dir.existsSync()) dir.deleteSync(recursive: true);
    });
    final file = File('${dir.path}/artifact.json')
      ..writeAsStringSync(jsonEncode(artifact));
    final loaded = loadArtifact(file.path);
    final summary = checkArtifact(loaded);
    expect(summary.groups, 1);
    expect(loaded.globals.defs['test/dRec']!.verified, isTrue);
    expect(loaded.globals.defs['test/nCount']!.verified, isTrue);
  });

  test('a per-member mutual recursor method using an owner parameter '
      'is rejected', () {
    final artifact = _perMemberArtifact(
      methodF: TLam(_nat(), _app(_top('nCount'), const TBound(0))),
    );
    _expectUnverified(
      artifact,
      declaration: 'test/dRec',
      messageContains: 'not guarded',
    );
  });

  test('a malformed per-member mutual recursor branch layout is rejected', () {
    final artifact = _perMemberArtifact(
      branches: const <String>['fbase', 'dwrap'],
    );
    _expectUnverified(
      artifact,
      declaration: 'test/dRec',
      messageContains: 'branch 0 is "fbase"',
    );
  });

  test('a per-member mutual recursor method missing a binder is rejected', () {
    final artifact = _perMemberArtifact(
      methodD: TLam(const TType(LConst(0)), _zero()),
    );
    _expectUnverified(
      artifact,
      declaration: 'test/dRec',
      messageContains: 'leading lambda binder',
    );
  });

  test('a malformed per-member mutual recursor block fails closed', () {
    _expectUnverified(
      _perMemberArtifact(members: const <String>[]),
      declaration: 'test/dRec',
      messageContains: 'no block members',
    );
    _expectUnverified(
      _perMemberArtifact(members: const <String>['test/F'], member: 'test/D'),
      declaration: 'test/dRec',
      messageContains: 'block member list',
    );
  });
}
