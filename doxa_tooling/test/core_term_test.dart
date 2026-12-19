/// The core term decoder: tags, name resolution, and malformed input.
library;

import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/core_term.dart';
import 'package:test/test.dart';

void main() {
  test('decodes data, application, and bound variables', () {
    final data = decodeCoreTerm({
      'tag': 'data',
      'id': 'doxa_stdlib/stdlib/nat/Nat',
      'args': <Object?>[],
    });
    expect(data, const TData('Nat', <Term>[]));

    final app = decodeCoreTerm({
      'tag': 'app',
      'fn': {'tag': 'name', 'id': 'doxa_stdlib/stdlib/nat/plus'},
      'arg': {'tag': 'bound', 'index': 0},
    });
    expect(app, const TApp(TTop('plus'), TBound(0)));

    final pi = decodeCoreTerm({
      'tag': 'pi',
      'icit': 'explicit',
      'domain': {
        'tag': 'data',
        'id': 'doxa_stdlib/stdlib/nat/Nat',
        'args': <Object?>[],
      },
      'codomain': {
        'tag': 'data',
        'id': 'doxa_stdlib/stdlib/nat/Nat',
        'args': <Object?>[],
      },
    });
    expect(pi, const TPi(TData('Nat', <Term>[]), TData('Nat', <Term>[])));
  });

  test('decodes match and projection nodes', () {
    final match = decodeCoreTerm({
      'tag': 'match',
      'scrutinee': {
        'tag': 'ctor',
        'data': 'doxa_stdlib/stdlib/nat/Nat',
        'name': 'zero',
        'args': <Object?>[],
      },
      'motive': null,
      'cases': [
        {
          'ctor': 'zero',
          'nBinders': 0,
          'body': {'tag': 'prop'},
        },
      ],
    });
    expect(
      match,
      const TMatch(TConstr('Nat', 'zero', <Term>[]), null, [
        TMatchCase('zero', 0, TProp(), <String?>[]),
      ]),
    );

    final projection = decodeCoreTerm({
      'tag': 'proj',
      'expr': {'tag': 'name', 'id': 'doxa_stdlib/stdlib/rational/ratZero'},
      'field': 'num',
    });
    expect(projection, const TProj(TTop('ratZero'), 'num'));
  });

  test('decodes quotient terms with their sort', () {
    final quot = decodeCoreTerm({
      'tag': 'quot',
      'carrier': {'tag': 'bound', 'index': 0},
      'relation': {'tag': 'prop'},
      'sort': {'tag': 'prop'},
    });
    expect(quot, const TQuot(TBound(0), TProp(), TProp()));

    final mk = decodeCoreTerm({
      'tag': 'quotMk',
      'arg': {'tag': 'bound', 'index': 0},
      'sort': {
        'tag': 'type',
        'level': {'tag': 'const', 'value': 0},
      },
    });
    expect(mk, const TQuotMk(TBound(0), TType(LLevel(0))));

    final table = CoreSubterms(<Object?>[
      [3, 0],
      [1],
      [
        0,
        [0, 0],
      ],
      [12, 0, 1, 2],
      [13, 0, 2],
    ]);
    expect(table.resolveTerm(3), {
      'tag': 'quot',
      'carrier': {'tag': 'bound', 'index': 0},
      'relation': {'tag': 'prop'},
      'sort': {
        'tag': 'type',
        'level': {'tag': 'const', 'value': 0},
      },
    });
    expect(table.resolveTerm(4), {
      'tag': 'quotMk',
      'arg': {'tag': 'bound', 'index': 0},
      'sort': {
        'tag': 'type',
        'level': {'tag': 'const', 'value': 0},
      },
    });
    expect(
      () => CoreSubterms(<Object?>[
        [3, 0],
        [1],
        [12, 0, 1],
      ]).resolveTerm(2),
      throwsA(isA<CoreTermError>()),
    );
  });

  test('decodes quotInd inline and compact forms and rejects wrong arity', () {
    final ind = decodeCoreTerm({
      'tag': 'quotInd',
      'motive': {'tag': 'bound', 'index': 0},
      'proof': {'tag': 'prop'},
    });
    expect(ind, const TQuotInd(TBound(0), TProp()));

    final table = CoreSubterms(<Object?>[
      [3, 0],
      [1],
      [18, 0, 1],
    ]);
    expect(table.resolveTerm(2), {
      'tag': 'quotInd',
      'motive': {'tag': 'bound', 'index': 0},
      'proof': {'tag': 'prop'},
    });
    expect(
      () => CoreSubterms(<Object?>[
        [3, 0],
        [18, 0],
      ]).resolveTerm(1),
      throwsA(isA<CoreTermError>()),
    );
  });

  test('a malformed term is a CoreTermError', () {
    expect(
      () => decodeCoreTerm({'tag': 'data', 'args': <Object?>[]}),
      throwsA(isA<CoreTermError>()),
    );
    expect(
      () => decodeCoreTerm({'tag': 'unknown'}),
      throwsA(isA<CoreTermError>()),
    );
    expect(
      () => decodeCoreTerm(<String, Object?>{}),
      throwsA(isA<CoreTermError>()),
    );
  });
}
