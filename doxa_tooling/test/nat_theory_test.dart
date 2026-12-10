/// The number-theory layer in `natTheory.doxa` checks, the literal Nat
/// arithmetic stage of `omega` closes closed Eq/Lt/Leq/== goals, and a
/// false literal goal reports the named diagnostic.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa/src/source.dart';
import 'package:test/test.dart';

import '../bin/doxa.dart' show checkSource;

void _check(String path, {required bool expectOk}) {
  final file = File(path);
  final source = SourceFile(filename: file.path, text: file.readAsStringSync());
  final out = _BufferedSink();
  final err = _BufferedSink();
  final code = checkSource(source, out: out, err: err);
  if (expectOk) {
    expect(code, 0, reason: '$path: ${err.toString()}');
    expect(out.toString(), contains('OK:'), reason: path);
  } else {
    expect(code, isNot(0), reason: path);
  }
}

void main() {
  test('the number-theory layer and the literal goals check', () {
    _check('test/fixtures/nat_theory_checks.doxa', expectOk: true);
  });

  test('the case study still checks with the moved helpers', () {
    _check('../doxa_stdlib/lib/stdlib/caseStudy.doxa', expectOk: true);
  });

  test('a false literal Eq Nat reports the literal diagnostic', () {
    final source = SourceFile(
      filename: 'test/fixtures/nat_literal_negative.doxa',
      text: '''
import "../../../doxa_stdlib/lib/stdlib/natTheory.doxa"

val badEq: Eq Nat natTwo (succ (succ (succ zero))) := by { omega }
''',
    );
    final out = _BufferedSink();
    final err = _BufferedSink();
    final code = checkSource(source, out: out, err: err);
    expect(code, isNot(0));
    expect(err.toString(), contains('omega: the literal Nat sides differ'));
  });

  test('a false literal Bool side reports the literal diagnostic', () {
    final source = SourceFile(
      filename: 'test/fixtures/nat_literal_negative_bool.doxa',
      text: '''
import "../../../doxa_stdlib/lib/stdlib/natTheory.doxa"
import "../../../doxa_stdlib/lib/stdlib/eqbInstances.doxa"

val badEq: Eq Bool (natTwo == natFour) true_ := by { omega }
''',
    );
    final out = _BufferedSink();
    final err = _BufferedSink();
    final code = checkSource(source, out: out, err: err);
    expect(code, isNot(0));
    expect(
      err.toString(),
      contains('omega: the literal Bool side is not true_'),
    );
  });

  test('a false literal Lt reports the literal diagnostic', () {
    final source = SourceFile(
      filename: 'test/fixtures/nat_literal_negative_lt.doxa',
      text: '''
import "../../../doxa_stdlib/lib/stdlib/natTheory.doxa"

val badLt: Lt natFour natTwo := by { omega }
''',
    );
    final out = _BufferedSink();
    final err = _BufferedSink();
    final code = checkSource(source, out: out, err: err);
    expect(code, isNot(0));
    expect(err.toString(), contains('omega: the literal Lt is false'));
  });
}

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
  void writeAll(Iterable<dynamic> objects, [String separator = '']) {
    _buffer.writeAll(objects, separator);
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
  void addError(Object error, [StackTrace? stackTrace]) {}
  @override
  Future<void> addStream(Stream<List<int>> stream) async {}
  @override
  Future<void> close() async {}
  @override
  Future<void> get done => Future<void>.value();
  @override
  Future<void> flush() async {}
}
