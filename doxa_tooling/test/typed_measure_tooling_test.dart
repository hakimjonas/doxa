/// Tooling coverage for T1: formatter round-trip and CLI/web diagnostics
/// for the typed measure language and relation/wf pairs.
library;

import 'dart:async';
import 'dart:convert';
import 'dart:io';

import 'package:doxa/src/parse.dart' show parseProgram;
import 'package:doxa/src/source.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa_tooling/src/format.dart' show formatSource;
import 'package:doxa_tooling/src/output.dart';
import 'package:doxa_tooling/src/web_check.dart' show checkSourceOutput;
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

import '../bin/doxa.dart' show checkSource;

class _BufferedSink implements IOSink {
  final StringBuffer _buffer = StringBuffer();

  @override
  void write(Object? obj) {
    _buffer.write(obj);
  }

  @override
  void writeln([Object? obj = '']) {
    _buffer.writeln(obj);
  }

  @override
  void writeAll(Iterable<dynamic> objects, [String sep = '']) {
    _buffer.writeAll(objects, sep);
  }

  @override
  void writeCharCode(int charCode) {
    _buffer.writeCharCode(charCode);
  }

  @override
  String toString() => _buffer.toString();
  @override
  Encoding encoding = utf8;
  @override
  void add(List<int> data) {}
  @override
  void addError(Object error, [StackTrace? st]) {}
  @override
  Future<dynamic> addStream(Stream<List<int>> stream) async {}
  @override
  Future<dynamic> close() async {}
  @override
  Future<dynamic> get done => Future.value();
  @override
  Future<dynamic> flush() async {}
}

({int code, String stdout, String stderr}) _runSource(String src) {
  final source = SourceFile(filename: 'typed_measure_test.doxa', text: src);
  final outBuf = _BufferedSink();
  final errBuf = _BufferedSink();
  final code = checkSource(source, out: outBuf, err: errBuf);
  return (code: code, stdout: outBuf.toString(), stderr: errBuf.toString());
}

const String _imports = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
''';

void main() {
  group('typed measure formatting', () {
    test('formats one and multiple using pairs deterministically', () {
      const input =
          'fun f(m: Nat, n: Nat): Nat decreases (m, n) '
          'using (rel, wf), (rel2, wf2) := m';
      const expected =
          'fun f(m: Nat, n: Nat): Nat decreases (m, n) '
          'using (rel, wf), (rel2, wf2) := m\n';
      expect(formatSource(input), expected);
      expect(formatSource(expected), expected);
    });

    test('formats using before decreasing_by and round-trips', () {
      const input =
          'fun f(n: Nat): Nat decreases (n) using (rel, wf) '
          'decreasing_by { exact h } := n';
      const expected =
          'fun f(n: Nat): Nat decreases (n) using (rel, wf) '
          'decreasing_by {\n'
          '  exact h\n'
          '  } := n\n';
      final formatted = formatSource(input);
      expect(formatted, expected);
      expect(formatSource(formatted), formatted);
      final result = parseProgram(formatted);
      expect(result, isA<Success<ParseError, SProgram>>());
      final program = (result as Success<ParseError, SProgram>).value;
      final fun = program.decls.single.kind as SFunKind;
      expect(fun.usingPairs, hasLength(1));
      expect((fun.usingPairs!.single.relation.kind as SIdentKind).name, 'rel');
      expect((fun.usingPairs!.single.proof.kind as SIdentKind).name, 'wf');
    });

    test('formats a parenthesized relation expression without dropping it', () {
      const input =
          'fun f(n: Nat): Nat decreases (n) '
          'using ((x: Nat) => (y: Nat) => Eq Nat x y, wf) := n';
      final formatted = formatSource(input);
      expect(
        formatted,
        contains('using ((x: Nat) => (y: Nat) => Eq Nat x y, wf)'),
      );
      expect(formatSource(formatted), formatted);
    });
  });

  group('typed measure diagnostics', () {
    test('relation type mismatch is rendered and classified', () {
      const src = '''
$_imports
val badRel: Nat := zero
fun down(n: Nat): Nat
  decreases (n)
  using (badRel, natWf) := match n {
  case zero => zero
  case succ n_ => down n_
}
''';
      final run = _runSource(src);
      expect(run.code, 1);
      expect(run.stderr, contains('decreases relation has the wrong type'));
      expect(run.stderr, contains('expected: Nat -> Nat -> Prop'));
      expect(run.stderr, contains('actual:   Nat'));

      final output = checkSourceOutput(
        src,
        filename: 'typed_measure_test.doxa',
      );
      expect(output, isA<CheckFailure>());
      final failure = output as CheckFailure;
      expect(failure.kind, 'decreases_relation_type_mismatch');
      expect(failure.expected, 'Nat -> Nat -> Prop');
      expect(failure.actual, 'Nat');
      expect(failure.message, contains('measure component 1'));
      final details = failure.errors.single.details!;
      expect(details['funName'], 'down');
      expect(details['component'], 1);
      expect(details['componentSpan'], isA<Map<String, dynamic>>());
      expect(details.containsKey('expected'), isFalse);
      expect(details.containsKey('actual'), isFalse);
    });

    test('well-foundedness proof mismatch is rendered and classified', () {
      const src = '''
$_imports
fun down(n: Nat): Nat
  decreases (n)
  using (ltRel, zero) := match n {
  case zero => zero
  case succ n_ => down n_
}
''';
      final run = _runSource(src);
      expect(run.code, 1);
      expect(
        run.stderr,
        contains('decreases well-foundedness proof has the wrong type'),
      );
      expect(run.stderr, contains('expected: (x: Nat) -> Acc Nat ltRel x'));
      expect(run.stderr, contains('actual:   Nat'));

      final output = checkSourceOutput(
        src,
        filename: 'typed_measure_test.doxa',
      );
      expect(output, isA<CheckFailure>());
      final failure = output as CheckFailure;
      expect(failure.kind, 'decreases_well_founded_type_mismatch');
      expect(failure.expected, contains('(x: Nat) -> Acc Nat'));
      expect(failure.actual, 'Nat');
      final details = failure.errors.single.details!;
      expect(details['funName'], 'down');
      expect(details['component'], 1);
      expect(details['componentSpan'], isA<Map<String, dynamic>>());
    });

    test('an explicit using declaration is accepted and encoded', () {
      const src = '''
$_imports
fun down(n: Nat): Nat
  decreases (n)
  using (ltRel, natWf) := match n {
  case zero => zero
  case succ n_ => down n_
}
''';
      final run = _runSource(src);
      expect(run.code, 0, reason: 'stderr: ${run.stderr}');
      expect(run.stderr, isEmpty);
    });

    test('a multi-component non-name measure needs an obligation proof', () {
      const src = '''
$_imports
fun f(m: Nat, n: Nat): Nat
  decreases (sub m n, n) := match m {
  case zero => zero
  case succ m_ => f m_ n
}
''';
      final run = _runSource(src);
      expect(run.code, 1);
      expect(
        run.stderr,
        contains('decreasing_by proof does not prove the decrease obligation'),
      );
      expect(run.stderr, contains('obligation: call_1: Lt'));
      expect(run.stderr, contains('available binders: m, m_, n'));
      expect(run.stderr, isNot(contains('Bad state')));

      final output = checkSourceOutput(
        src,
        filename: 'typed_measure_test.doxa',
      );
      final failure = output as CheckFailure;
      expect(failure.kind, 'decreases_proof_failed');
      final details = failure.errors.single.details!;
      expect(details['funName'], 'f');
      expect(details['obligation'], contains('call_1:'));
      expect(details['binders'], containsAll(['m', 'm_', 'n']));
    });
  });
}
