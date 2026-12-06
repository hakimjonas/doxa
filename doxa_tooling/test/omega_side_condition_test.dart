/// The Nat side-condition procedure behind `omega`: the documented `Lt`
/// and `Leq` shapes check against the standard library's order facts, and
/// an unsupported shape reports its named diagnostic.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa/src/source.dart';
import 'package:test/test.dart';

import '../bin/doxa.dart' show checkSource;

void main() {
  test('the documented Lt and Leq side-condition shapes check', () {
    final fixture = File('test/fixtures/omega_side_condition_proofs.doxa');
    final source = SourceFile(
      filename: fixture.path,
      text: fixture.readAsStringSync(),
    );
    final out = _BufferedSink();
    final err = _BufferedSink();
    final code = checkSource(source, out: out, err: err);
    expect(code, 0, reason: err.toString());
    expect(out.toString(), contains('OK:'));
  });

  test('an unsupported Lt shape reports the named diagnostic', () {
    final source = SourceFile(
      filename: 'test/fixtures/omega_side_condition_negative.doxa',
      text: '''
import "../../../doxa_stdlib/lib/stdlib/proofs.doxa"

val badLt: (n: Nat) -> Lt zero n := (n: Nat) => by { omega }
''',
    );
    final out = _BufferedSink();
    final err = _BufferedSink();
    final code = checkSource(source, out: out, err: err);
    expect(code, isNot(0));
    expect(
      err.toString(),
      contains('omega: unsupported Nat Lt side-condition'),
    );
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
