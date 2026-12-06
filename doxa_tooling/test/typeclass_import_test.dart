/// Typeclass instances survive an import: one file declares a class and an
/// instance, another imports it and calls the method.
library;

import 'dart:io';

import 'package:doxa/src/source.dart';
import 'package:test/test.dart';

import '../bin/doxa.dart' show checkSource;

/// Minimal [IOSink] that records writes.
final class _Sink implements IOSink {
  final StringBuffer buffer = StringBuffer();

  @override
  void write(Object? obj) {
    buffer.write(obj);
  }

  @override
  void writeln([Object? obj = '']) {
    buffer.writeln(obj);
  }

  @override
  dynamic noSuchMethod(Invocation invocation) => null;
}

void main() {
  test('an imported class and instance resolve at the importing site', () {
    final directory = Directory.systemTemp.createTempSync('doxa-typeclass-');
    addTearDown(() => directory.deleteSync(recursive: true));

    File('${directory.path}/eqb.doxa').writeAsStringSync('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := match x {
    case zero => true_
    case succ n => false_
  };
}
''');
    final mainFile = File('${directory.path}/main.doxa')..writeAsStringSync('''
import "eqb.doxa"
val r: Bool := equals zero zero
''');

    final source = SourceFile(
      filename: mainFile.path,
      text: mainFile.readAsStringSync(),
    );
    final out = _Sink();
    final err = _Sink();
    final code = checkSource(source, out: out, err: err);

    expect(code, 0, reason: 'stderr: ${err.buffer}');
  });

  test('an imported parameterised instance resolves at a concrete type', () {
    final directory = Directory.systemTemp.createTempSync('doxa-typeclass-');
    addTearDown(() => directory.deleteSync(recursive: true));

    File('${directory.path}/eqb.doxa').writeAsStringSync('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
data List[A: Type] : Type { nil : List A; cons : A -> List A -> List A; }
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
fun andb(a: Bool, b: Bool): Bool := match a {
  case true_ => b
  case false_ => false_
}
fun equalsNat(x: Nat, y: Nat): Bool := match x {
  case zero => match y {
    case zero => true_
    case succ _ => false_
  }
  case succ n => match y {
    case zero => false_
    case succ m => equalsNat n m
  }
}
fun equalsList[A: Eqb](xs: List A, ys: List A): Bool {struct xs} := match xs {
  case nil => match ys {
    case nil => true_
    case cons _ _ => false_
  }
  case cons h t => match ys {
    case nil => false_
    case cons h2 t2 => andb (equals h h2) (equalsList A t t2)
  }
}
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := equalsNat x y;
}
impl[A: Eqb] Eqb[List A] {
  fun equals(x: List A, y: List A): Bool := equalsList A x y;
}
''');
    final mainFile = File('${directory.path}/main.doxa')..writeAsStringSync('''
import "eqb.doxa"
val r: Bool := equals (cons zero nil) (cons zero nil)
''');

    final source = SourceFile(
      filename: mainFile.path,
      text: mainFile.readAsStringSync(),
    );
    final out = _Sink();
    final err = _Sink();
    final code = checkSource(source, out: out, err: err);

    expect(code, 0, reason: 'stderr: ${err.buffer}');
  });
}
