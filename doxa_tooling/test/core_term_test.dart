/// The core term decoder: tags, name resolution, malformed input, and the
/// match/projection guard for statement types.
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

  test('decodes match and projection nodes for the guard', () {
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
    expect(containsMatchOrProjection(match), isTrue);

    final projection = decodeCoreTerm({
      'tag': 'proj',
      'expr': {'tag': 'name', 'id': 'doxa_stdlib/stdlib/rational/ratZero'},
      'field': 'num',
    });
    expect(containsMatchOrProjection(projection), isTrue);

    final pi = decodeCoreTerm({
      'tag': 'pi',
      'icit': 'explicit',
      'domain': {'tag': 'prop'},
      'codomain': {'tag': 'prop'},
    });
    expect(containsMatchOrProjection(pi), isFalse);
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
