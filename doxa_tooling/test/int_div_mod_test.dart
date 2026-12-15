/// Euclidean integer division and modulo. Each row is checked by `refl`,
/// so the definitions must reduce to the expected quotient and remainder.
/// A value `v = n` is `pos n` and `v = -(n + 1)` is `neg n`, so -7 is
/// `neg 6`.
library;

import 'dart:async';
import 'dart:convert';
import 'dart:io';

import 'package:doxa/src/source.dart';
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

({int code, String stdout, String stderr}) runSource(
  String src, {
  String filename = 'test.doxa',
}) {
  final source = SourceFile(filename: filename, text: src);
  final outBuf = _BufferedSink();
  final errBuf = _BufferedSink();
  final code = checkSource(source, out: outBuf, err: errBuf);
  return (code: code, stdout: outBuf.toString(), stderr: errBuf.toString());
}

const _numerals = '''
val n0: Nat := zero
val n1: Nat := succ n0
val n2: Nat := succ n1
val n3: Nat := succ n2
val n4: Nat := succ n3
val n5: Nat := succ n4
val n6: Nat := succ n5
val n7: Nat := succ n6
val p0: Int := pos n0
val p1: Int := pos n1
val p2: Int := pos n2
val p3: Int := pos n3
val p4: Int := pos n4
val p5: Int := pos n5
val p6: Int := pos n6
val p7: Int := pos n7
val m2: Int := neg n1
val m3: Int := neg n2
val m4: Int := neg n3
val m5: Int := neg n4
val m6: Int := neg n5
val m7: Int := neg n6
''';

String _src(String body) => '''
import "../doxa_stdlib/lib/stdlib/int.doxa"
$_numerals
$body
''';

void main() {
  final cases = <String, List<(String, String, String, String)>>{
    'positive dividend, positive divisor': [
      ('intDiv p7 p2', 'p3', 'intMod p7 p2', 'p1'),
      ('intDiv p6 p3', 'p2', 'intMod p6 p3', 'p0'),
      ('intDiv p2 p2', 'p1', 'intMod p2 p2', 'p0'),
      ('intDiv p0 p2', 'p0', 'intMod p0 p2', 'p0'),
    ],
    'negative dividend, positive divisor': [
      ('intDiv m7 p2', 'm4', 'intMod m7 p2', 'p1'),
      ('intDiv m6 p2', 'm3', 'intMod m6 p2', 'p0'),
      ('intDiv m5 p2', 'm3', 'intMod m5 p2', 'p1'),
      ('intDiv m6 p3', 'm2', 'intMod m6 p3', 'p0'),
    ],
    'positive dividend, negative divisor': [
      ('intDiv p7 m2', 'm3', 'intMod p7 m2', 'p1'),
      ('intDiv p7 m3', 'm2', 'intMod p7 m3', 'p1'),
      ('intDiv p6 m3', 'm2', 'intMod p6 m3', 'p0'),
      ('intDiv p0 m2', 'p0', 'intMod p0 m2', 'p0'),
    ],
    'negative dividend, negative divisor': [
      ('intDiv m7 m2', 'p4', 'intMod m7 m2', 'p1'),
      ('intDiv m6 m2', 'p3', 'intMod m6 m2', 'p0'),
      ('intDiv m5 m2', 'p3', 'intMod m5 m2', 'p1'),
      ('intDiv m6 m3', 'p2', 'intMod m6 m3', 'p0'),
      ('intDiv m2 m2', 'p1', 'intMod m2 m2', 'p0'),
    ],
    'zero divisor': [
      ('intDiv p5 p0', 'p0', 'intMod p5 p0', 'p5'),
      ('intDiv m5 p0', 'p0', 'intMod m5 p0', 'm5'),
    ],
  };

  cases.forEach((name, rows) {
    test(name, () {
      final buffer = StringBuffer();
      for (final (divExpr, divExpected, modExpr, modExpected) in rows) {
        buffer.writeln(
          'val ${divExpr.replaceAll(' ', '_')}_d: '
          'Eq Int ($divExpr) $divExpected := refl',
        );
        buffer.writeln(
          'val ${modExpr.replaceAll(' ', '_')}_m: '
          'Eq Int ($modExpr) $modExpected := refl',
        );
      }
      final r = runSource(_src(buffer.toString()));
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });
  });

  test('exact quotient magnitudes', () {
    final r = runSource(
      _src('''
val one: Nat := succ zero
val two: Nat := succ (succ zero)
val five: Nat := succ (succ (succ (succ (succ zero))))
val negFive: Int := neg five

val t1: Eq Nat (intAbs (intDiv negFive (pos two))) (div (intAbs negFive) two) :=
  intAbsIntDivPos negFive one (refl zero)
val t2: Eq Nat (intAbs (intDiv negFive (pos two))) (div (intAbs negFive) two) :=
  intAbsIntDivAt negFive two one (refl two) (refl zero)
val t3: Eq Nat (intAbs (intNegate (pos five))) five :=
  intAbsNegPos five
'''),
    );
    expect(r.code, 0, reason: 'stderr: ${r.stderr}');
  });

  test('Bezout coefficients', () {
    final r = runSource(
      _src('''
val b1: Eq
  Int
  (intPlus
    (intMultiply (ipS (bezoutPair (plus n6 n4) n6 n4)) (pos n6))
    (intMultiply (ipT (bezoutPair (plus n6 n4) n6 n4)) (pos n4)))
  (pos (gcdAcc (plus n6 n4) n6 n4)) := bezoutSpec (plus n6 n4) n6 n4
val b2: Eq
  Int
  (intPlus
    (intMultiply (ipS (bezoutPair (plus n3 n5) n3 n5)) (pos n3))
    (intMultiply (ipT (bezoutPair (plus n3 n5) n3 n5)) (pos n5)))
  (pos (gcdAcc (plus n3 n5) n3 n5)) := bezoutSpec (plus n3 n5) n3 n5
'''),
    );
    expect(r.code, 0, reason: 'stderr: ${r.stderr}');
  });

  test('Int uniqueness support', () {
    final r = runSource(
      _src('''
val u1: Eq Nat (intAbs (intMultiply m6 p2)) (intAbs m6 * n2) :=
  intAbsMultiplyRight m6 n2
val u2: Eq Bool (intSign (intMultiply m6 p2)) (intSign m6) :=
  intSignMultiplyPos m6 n1
val u3: Eq Int m6 m6 :=
  intEqOfAbsSign m6 m6 (refl (intAbs m6)) (refl (intSign m6))
val u4: Eq Int m6 m6 :=
  intMultiplyCancelPos n2 m6 m6 (ltZeroSucc n1) (refl (intMultiply m6 p2))
val u5: Eq Int (intMod m6 p2) p0 :=
  intModZeroOfDivides m6 n2 (refl zero)
val u6: Eq Int m6 m6 :=
  intLeqAntisym m6 m6 (refl true_) (refl true_)
val u7: Eq Int m6 m6 :=
  intEqbSound m6 m6 (refl true_)
'''),
    );
    expect(r.code, 0, reason: 'stderr: ${r.stderr}');
  });

  test('intLeqRefl checks through match and returning match forms', () {
    final r = runSource('''
import "../doxa_stdlib/lib/stdlib/int.doxa"

val byMatch: (a: Int) -> Eq Bool (intLeq a a) true_ :=
  (a: Int) => match a {
    case pos n => leqRefl n
    case neg n => leqRefl n
  }

val byMatchReturning: (a: Int) -> Eq Bool (intLeq a a) true_ :=
  (a: Int) => match a returning Eq Bool (intLeq a a) true_ {
    case pos n => leqRefl n
    case neg n => leqRefl n
  }
''');
    expect(r.code, 0, reason: 'stderr: ${r.stderr}');
  });
}
