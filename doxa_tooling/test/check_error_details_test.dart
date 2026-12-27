/// Structured recursion and measure details in the shared check JSON model.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/output.dart';
import 'package:doxa_tooling/src/web_check.dart';
import 'package:test/test.dart';

const _span = DoxaSpan(4, 9);
const _componentSpan = DoxaSpan(2, 7);

final class _Case {
  final ElabError error;
  final String kind;
  final Map<String, dynamic> details;
  final String? expected;
  final String? actual;

  const _Case(
    this.error,
    this.kind,
    this.details, {
    this.expected,
    this.actual,
  });
}

void main() {
  const cases = <_Case>[
    _Case(
      DecreasesProofFailed('f', 'call_1: Lt n m', ['n', 'h'], _span),
      'decreases_proof_failed',
      {
        'funName': 'f',
        'obligation': 'call_1: Lt n m',
        'binders': ['n', 'h'],
      },
    ),
    _Case(
      DecreasesNotDecreasing('f', ['n', 'm'], 'no position decreases', _span),
      'decreases_not_decreasing',
      {
        'funName': 'f',
        'measure': ['n', 'm'],
        'detail': 'no position decreases',
      },
    ),
    _Case(
      DecreasesUnsupportedMeasure('f', 'unsupported carrier', _span),
      'decreases_unsupported_measure',
      {'funName': 'f', 'reason': 'unsupported carrier'},
    ),
    _Case(
      DecreasesLibraryMissing('f', 'natWf', _span),
      'decreases_library_missing',
      {'funName': 'f', 'missingName': 'natWf'},
    ),
    _Case(
      DecreasesBadParams('f', 'unknown parameter', _span),
      'decreases_bad_params',
      {'funName': 'f', 'reason': 'unknown parameter'},
    ),
    _Case(DecreasesWithStruct('f', _span), 'decreases_with_struct', {
      'funName': 'f',
    }),
    _Case(DecreasesInMutualBlock('f', _span), 'decreases_in_mutual_block', {
      'funName': 'f',
    }),
    _Case(DecreasesNonRecursive('f', _span), 'decreases_non_recursive', {
      'funName': 'f',
    }),
    _Case(
      DecreasesRelationTypeMismatch(
        'f',
        1,
        'Nat -> Nat -> Prop',
        'Nat',
        componentSpan: _componentSpan,
        span: _span,
      ),
      'decreases_relation_type_mismatch',
      {
        'funName': 'f',
        'component': 2,
        'componentSpan': {'start': 2, 'end': 7},
      },
      expected: 'Nat -> Nat -> Prop',
      actual: 'Nat',
    ),
    _Case(
      DecreasesWellFoundedTypeMismatch(
        'f',
        0,
        '(x: Nat) -> Acc Nat ltRel x',
        'Nat',
        componentSpan: _componentSpan,
        span: _span,
      ),
      'decreases_well_founded_type_mismatch',
      {
        'funName': 'f',
        'component': 1,
        'componentSpan': {'start': 2, 'end': 7},
      },
      expected: '(x: Nat) -> Acc Nat ltRel x',
      actual: 'Nat',
    ),
    _Case(NonStructuralRecursion('g', _span), 'non_structural_recursion', {
      'calleeName': 'g',
    }),
    _Case(RecursionInTacticBlock('f', _span), 'recursion_in_tactic_block', {
      'funName': 'f',
    }),
    _Case(
      StructAnnotationNotFound('f', 'x', _span),
      'struct_annotation_not_found',
      {'funName': 'f', 'paramName': 'x'},
    ),
  ];

  for (final case_ in cases) {
    test('${case_.kind} serializes its details after existing fields', () {
      final json =
          CheckError(
            kind: case_.kind,
            line: 1,
            column: 2,
            expected: case_.expected,
            actual: case_.actual,
            message: 'message',
            span: _span,
            details: checkErrorDetails(case_.error),
          ).toJson();
      expect(json, {
        'kind': case_.kind,
        'line': 1,
        'column': 2,
        if (case_.expected != null) 'expected': case_.expected,
        if (case_.actual != null) 'actual': case_.actual,
        'message': 'message',
        'span': {'start': 4, 'end': 9},
        'details': case_.details,
      });
      expect(json.keys.last, 'details');
    });
  }

  test('synthetic component spans are omitted', () {
    const relation = DecreasesRelationTypeMismatch(
      'f',
      0,
      'expected',
      'actual',
      span: _span,
    );
    const wellFounded = DecreasesWellFoundedTypeMismatch(
      'f',
      0,
      'expected',
      'actual',
      span: _span,
    );
    for (final error in <ElabError>[relation, wellFounded]) {
      expect(checkErrorDetails(error), {'funName': 'f', 'component': 1});
    }
  });

  test('other errors and empty details keep the existing JSON shape', () {
    expect(checkErrorDetails(const UnresolvedName('x', _span)), isNull);
    expect(
      const CheckError(
        kind: 'unresolved_name',
        line: 1,
        column: 2,
        message: 'message',
        span: _span,
      ).toJson(),
      {
        'kind': 'unresolved_name',
        'line': 1,
        'column': 2,
        'message': 'message',
        'span': {'start': 4, 'end': 9},
      },
    );
    expect(
      const CheckError(
        kind: 'unresolved_name',
        line: 1,
        column: 2,
        message: 'message',
        details: {},
      ).toJson().containsKey('details'),
      isFalse,
    );
    expect(const CheckSuccess(declarations: [], count: 0).toJson(), {
      'status': 'success',
      'declarations': <Object?>[],
      'count': 0,
    });
  });

  test('CLI and Wasm check JSON share measure details', () async {
    final nat = File('../doxa_stdlib/lib/stdlib/nat.doxa').absolute.path;
    final proofs = File('../doxa_stdlib/lib/stdlib/proofs.doxa').absolute.path;
    final source = '''
import "$nat"
import "$proofs"
fun f(m: Nat, n: Nat): Nat
  decreases (sub m n, n) := match m {
  case zero => zero
  case succ m_ => f m_ n
}
''';
    final directory = Directory.systemTemp.createTempSync(
      'doxa-measure-details-',
    );
    addTearDown(() => directory.deleteSync(recursive: true));
    final file = File('${directory.path}/measure.doxa')
      ..writeAsStringSync(source);
    final cli = await Process.run(Platform.resolvedExecutable, [
      'run',
      'bin/doxa.dart',
      'check',
      '--json',
      file.path,
    ]);
    expect(cli.exitCode, 0, reason: '${cli.stdout}\n${cli.stderr}');
    final cliJson = jsonDecode(cli.stdout as String) as Map<String, Object?>;
    final webJson =
        jsonDecode(checkSourceJson(source, filename: file.path))
            as Map<String, Object?>;
    expect(webJson, cliJson);
    final error = (cliJson['errors'] as List).single as Map<String, Object?>;
    expect(error['kind'], 'decreases_proof_failed');
    final details = error['details'] as Map<String, Object?>;
    expect(details['funName'], 'f');
    expect(details['obligation'], contains('call_1:'));
    expect(details['binders'], containsAll(['m', 'm_', 'n']));
  }, timeout: const Timeout(Duration(minutes: 2)));

  test('CLI and Wasm check JSON share recursion details', () async {
    const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
fun loop(x: Nat): Nat := loop x
''';
    final directory = Directory.systemTemp.createTempSync(
      'doxa-error-details-',
    );
    addTearDown(() => directory.deleteSync(recursive: true));
    final file = File('${directory.path}/loop.doxa')..writeAsStringSync(source);
    final cli = await Process.run(Platform.resolvedExecutable, [
      'run',
      'bin/doxa.dart',
      'check',
      '--json',
      file.path,
    ]);
    expect(cli.exitCode, 0, reason: '${cli.stdout}\n${cli.stderr}');
    final cliJson = jsonDecode(cli.stdout as String) as Map<String, Object?>;
    final webJson =
        jsonDecode(checkSourceJson(source, filename: file.path))
            as Map<String, Object?>;
    expect(webJson, cliJson);
    final error = (cliJson['errors'] as List).single as Map<String, Object?>;
    expect(error['kind'], 'non_structural_recursion');
    expect(error['details'], {'calleeName': 'loop'});
  }, timeout: const Timeout(Duration(minutes: 2)));
}
