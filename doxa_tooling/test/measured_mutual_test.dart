/// Measured mutual recursion: shared measures, generated helpers, and
/// preservation of the structural mutual path.
library;

import 'dart:async';
import 'dart:convert';
import 'dart:io';

import 'package:doxa/src/source.dart';
import 'package:doxa_tooling/src/export.dart';
import '../bin/doxa.dart' show checkSource;
import 'package:test/test.dart';

class _BufferedSink implements IOSink {
  final StringBuffer _buffer = StringBuffer();

  @override
  void write(Object? obj) => _buffer.write(obj);

  @override
  void writeln([Object? obj = '']) => _buffer.writeln(obj);

  @override
  void writeAll(Iterable<dynamic> objects, [String sep = '']) =>
      _buffer.writeAll(objects, sep);

  @override
  void writeCharCode(int charCode) => _buffer.writeCharCode(charCode);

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
  Future<dynamic> flush() async {}

  @override
  Future<void> close() async {}

  @override
  Future<dynamic> get done => Future.value();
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

const String _imports = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
''';

const String _twoMember = '''
$_imports
fun even(m: Nat): Nat
  decreases (m) := match m {
  case zero => zero
  case succ m_ => odd m_
}
and odd(n: Nat): Nat
  decreases (n) := match n {
  case zero => succ zero
  case succ n_ => even n_
}
val two: Nat := succ (succ zero)
val even_two: Eq Nat (even two) zero := refl zero
val odd_zero: Eq Nat (odd zero) (succ zero) := refl (succ zero)
''';

const String _threeMember = '''
$_imports
import "../doxa_stdlib/lib/stdlib/bool.doxa"
fun a(m: Nat, flag: Bool): Nat
  decreases (m) := match m {
  case zero => zero
  case succ m_ => match flag {
    case true_ => a m_ true_
    case false_ => b m_
  }
}
and b(n: Nat): Nat
  decreases (n) := match n {
  case zero => zero
  case succ n_ => c n_
}
and c(k: Nat): Nat
  decreases (k) decreasing_by { call_1 => exact ltSucc k_ } := match k {
  case zero => zero
  case succ k_ => a k_ false_
}
val one: Nat := succ zero
val two: Nat := succ one
val a_one: Eq Nat (a one true_) zero := refl zero
val a_two: Eq Nat (a two true_) zero := refl zero
val b_one: Eq Nat (b one) zero := refl zero
val c_one: Eq Nat (c one) zero := refl zero
''';

const String _customCarrier = '''
$_imports
data No: Prop {}
data Color: Type { red: Color; blue: Color; }
fun colorRel(a: Color, b: Color): Prop := No
fun colorWf(x: Color): Acc Color colorRel x := match x {
  case red => accIntro red ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
  case blue => accIntro blue ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
}
fun downA(c: Color, h: No): Color
  decreases (c) using (colorRel, colorWf) decreasing_by { exact h } := match c {
  case red => red
  case blue => downB red h
}
and downB(c: Color, h: No): Color
  decreases (c) using (colorRel, colorWf) decreasing_by { exact h } := match c {
  case red => blue
  case blue => downA red h
}
fun color_result(h: No): Eq Color (downA red h) red := refl red
''';

const String _compound = '''
$_imports
import "../doxa_stdlib/lib/stdlib/measureLemmas.doxa"
fun sumA(m: Nat, n: Nat): Nat
  decreases (m + n) decreasing_by { call_1 => exact plusLtSucc m_ n } := match m {
  case zero => n
  case succ m_ => sumB m_ n
}
and sumB(m: Nat, n: Nat): Nat
  decreases (m + n) decreasing_by { call_1 => exact plusLtSucc m_ n } := match m {
  case zero => n
  case succ m_ => sumA m_ n
}
val three: Nat := succ (succ (succ zero))
val sum_result: Eq Nat (sumA (succ (succ zero)) three) three := refl three
''';

const String _nested = '''
$_imports
fun f(m: Nat, n: Nat): Nat
  decreases (m) := match m {
  case zero => n
  case succ m_ => g m_ (f m_ n)
}
and g(m: Nat, n: Nat): Nat
  decreases (m) := match m {
  case zero => n
  case succ m_ => f m_ n
}
val two: Nat := succ (succ zero)
val result: Eq Nat (f two zero) zero := refl zero
''';

const String _shadow = '''
$_imports
fun f(m: Nat): Nat
  decreases (m) := match m {
  case zero => zero
  case succ m_ => ((g: (n: Nat) -> Nat) => g m_) ((n: Nat) => zero)
}
and g(n: Nat): Nat
  decreases (n) := match n {
  case zero => zero
  case succ n_ => f n_
}
val result: Eq Nat (f (succ zero)) zero := refl zero
''';

const String _explicitNat = '''
$_imports
fun a(m: Nat): Nat decreases (m) using (ltRel, natWf) := match m {
  case zero => zero
  case succ m_ => b m_
}
and b(n: Nat): Nat decreases (n) := match n {
  case zero => zero
  case succ n_ => a n_
}
val result: Eq Nat (a (succ zero)) zero := refl zero
''';

const String _polymorphic = '''
$_imports
fun idA[A: Type](x: Nat): Nat
  decreases (x) := match x {
  case zero => zero
  case succ x_ => idB[A] x_
}
and idB[A: Type](x: Nat): Nat
  decreases (x) := match x {
  case zero => zero
  case succ x_ => idA[A] x_
}
val two: Nat := succ (succ zero)
val result: Eq Nat (idA[Nat] two) zero := refl zero
''';

const String _polyRelation = '''
$_imports
data No: Prop {}
data BoolT: Type { tt: BoolT; ff: BoolT; }
fun polyRel[A: Type](a: BoolT, b: BoolT): Prop := No
fun polyWf[A: Type](x: BoolT): Acc BoolT (polyRel[A]) x := match x {
  case tt => accIntro tt ((y: BoolT) => (h: No) => No.rec ((_: No) => Acc BoolT (polyRel[A]) y) h)
  case ff => accIntro ff ((y: BoolT) => (h: No) => No.rec ((_: No) => Acc BoolT (polyRel[A]) y) h)
}
fun polyA[A: Type](x: BoolT, h: No): BoolT
  decreases (x) using (polyRel[A], polyWf[A]) decreasing_by { exact h } := match x {
  case tt => tt
  case ff => polyB[A] tt h
}
and polyB[A: Type](x: BoolT, h: No): BoolT
  decreases (x) using (polyRel[A], polyWf[A]) decreasing_by { exact h } := match x {
  case tt => ff
  case ff => polyA[A] tt h
}
fun poly_result[A: Type](h: No): Eq BoolT (polyA[A] tt h) tt := refl tt
''';

const String _polyChange = '''
$_imports
fun idA[A: Type](x: Nat): Nat
  decreases (x) := match x {
  case zero => zero
  case succ x_ => idB[Nat] x_
}
and idB[A: Type](x: Nat): Nat
  decreases (x) := match x {
  case zero => zero
  case succ x_ => idA[A] x_
}
''';

const String _polyTelescope = '''
$_imports
fun a[A: Type](x: Nat): Nat decreases (x) := match x {
  case zero => zero
  case succ x_ => b[A] x_
}
and b[B: Type](x: Nat): Nat decreases (x) := match x {
  case zero => zero
  case succ x_ => a[B] x_
}
''';

const String _polyPadding = '''
$_imports
fun a[A: Type](x: Nat): Nat
  decreases (x) := match x {
  case zero => zero
  case succ x_ => b[A, Nat] x_
}
and b[A: Type, B: Type](x: Nat): Nat
  decreases (x) := match x {
  case zero => zero
  case succ x_ => a[A] x_
}
val two: Nat := succ (succ zero)
val result: Eq Nat (a[Nat] two) zero := refl zero
''';

const String _polyKind = '''
$_imports
fun a[A: Type](x: Nat): Nat decreases (x) := zero
and b[B: Type 1](x: Nat): Nat decreases (x) := zero
''';

const String _nonNatWithoutUsing = '''
$_imports
data Color: Type { red: Color; blue: Color; }
fun a(c: Color): Color decreases (c) := a c
and b(c: Color): Color decreases (c) := b c
''';

const String _levelMember = '''
$_imports
fun a.{u}[A: Type (u)](x: Nat): Nat decreases (x) := zero
and b(x: Nat): Nat decreases (x) := zero
''';

const String _siblingMeasure = '''
$_imports
fun a(m: Nat): Nat decreases (plus m b) := zero
and b(n: Nat): Nat decreases (n) := zero
''';

const String _unappliedMember = '''
$_imports
fun a(m: Nat): Nat decreases (m) := b
and b(n: Nat): Nat decreases (n) := a n
''';

const String _wrongProof = '''
$_imports
fun a(m: Nat): Nat decreases (m) decreasing_by { exact zero } := match m {
  case zero => zero
  case succ m_ => b m_
}
and b(n: Nat): Nat decreases (n) := match n {
  case zero => zero
  case succ n_ => a n_
}
''';

const String _wfXCollision = '''
$_imports
fun even(__wf_x: Nat): Nat
  decreases (__wf_x) := match __wf_x {
  case zero => zero
  case succ m_ => odd m_
}
and odd(__wf_x: Nat): Nat
  decreases (__wf_x) := match __wf_x {
  case zero => succ zero
  case succ m_ => even m_
}
val two: Nat := succ (succ zero)
val r: Eq Nat (even two) zero := refl zero
''';

const String _wfQCollision = '''
$_imports
fun left(__wf_q: Nat): Nat
  decreases (__wf_q) := match __wf_q {
  case zero => zero
  case succ m_ => right m_
}
and right(__wf_q: Nat): Nat
  decreases (__wf_q) := match __wf_q {
  case zero => succ zero
  case succ m_ => left m_
}
val two: Nat := succ (succ zero)
val r: Eq Nat (left two) zero := refl zero
''';

const String _wfHCollision = '''
$_imports
fun even(__wf_h: Nat): Nat
  decreases (__wf_h) := match __wf_h {
  case zero => zero
  case succ m_ => odd m_
}
and odd(__wf_h: Nat): Nat
  decreases (__wf_h) := match __wf_h {
  case zero => succ zero
  case succ m_ => even m_
}
val two: Nat := succ (succ zero)
val r: Eq Nat (even two) zero := refl zero
''';

const String _localBinderCollision = '''
$_imports
fun even(m: Nat): Nat
  decreases (m) := match m {
  case zero => zero
  case succ m_ => ((__wf_h: Nat) => ((__wf_eq: Nat) => odd m_) m_) zero
}
and odd(m: Nat): Nat
  decreases (m) := match m {
  case zero => succ zero
  case succ m_ => ((__wf_h: Nat) => ((__wf_eq: Nat) => even m_) m_) zero
}
val two: Nat := succ (succ zero)
val r: Eq Nat (even two) zero := refl zero
''';

const String _nestedOrder = '''
$_imports
fun a(m: Nat): Nat
  decreases (m)
  decreasing_by {
    call_1 => exact ltSucc (succ m__)
    | call_2 => exact ltTrans m__ (succ m__) (succ (succ m__)) (ltSucc m__) (ltSucc (succ m__))
  } := match m {
  case zero => zero
  case succ m_ => match m_ {
    case zero => zero
    case succ m__ => b m_ (a m__)
  }
}
and b(x: Nat, y: Nat): Nat
  decreases (x) := match x {
  case zero => y
  case succ x_ => a x_
}
val r: Eq Nat (a (succ (succ zero))) zero := refl zero
''';

const String _tupleThree = '''
$_imports
fun a(m: Nat, n: Nat, k: Nat): Nat decreases (m, n, k) := match m {
  case zero => k
  case succ m_ => b m_ n k
}
and b(m: Nat, n: Nat, k: Nat): Nat decreases (m, n, k) := match m {
  case zero => k
  case succ m_ => c m_ n k
}
and c(m: Nat, n: Nat, k: Nat): Nat decreases (m, n, k) := match m {
  case zero => k
  case succ m_ => a m_ n k
}
val one: Nat := succ zero
val result: Eq Nat (a one zero one) one := refl one
''';

const String _tupleMiddle = '''
$_imports
fun a(m: Nat, n: Nat, k: Nat): Nat decreases (m, n, k) := match n {
  case zero => k
  case succ n_ => b m n_ (succ k)
}
and b(m: Nat, n: Nat, k: Nat): Nat decreases (m, n, k) := match n {
  case zero => k
  case succ n_ => a m n_ (succ k)
}
val result: Eq Nat (a (succ zero) (succ zero) zero) (succ zero) := refl (succ zero)
''';

const String _tupleLast = '''
$_imports
fun a(m: Nat, n: Nat, k: Nat): Nat decreases (m, n, k) := match k {
  case zero => m
  case succ k_ => b m n k_
}
and b(m: Nat, n: Nat, k: Nat): Nat decreases (m, n, k) := match k {
  case zero => m
  case succ k_ => a m n k_
}
val result: Eq Nat (a (succ zero) zero (succ zero)) (succ zero) := refl (succ zero)
''';

const String _tupleMixed = '''
$_imports
data No: Prop {}
data Color: Type { red: Color; blue: Color; }
fun colorRel(a: Color, b: Color): Prop := No
fun colorWf(x: Color): Acc Color colorRel x := match x {
  case red => accIntro red ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
  case blue => accIntro blue ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
}
fun colorA(c: Color, n: Nat, h: No): Nat
  decreases (c, n) using (colorRel, colorWf), (ltRel, natWf)
  decreasing_by { exact h } := match c {
  case red => n
  case blue => colorB red n h
}
and colorB(c: Color, n: Nat, h: No): Nat
  decreases (c, n) using (colorRel, colorWf), (ltRel, natWf)
  decreasing_by { exact h } := match c {
  case red => n
  case blue => colorA red n h
}
fun mixA(c: Color, n: Nat): Nat
  decreases (c, n) using (colorRel, colorWf), (ltRel, natWf) := match n {
  case zero => zero
  case succ n_ => mixB c n_
}
and mixB(c: Color, n: Nat): Nat
  decreases (c, n) using (colorRel, colorWf), (ltRel, natWf) := match n {
  case zero => zero
  case succ n_ => mixA c n_
}
fun color_result(h: No): Eq Nat (colorA red (succ zero) h) (succ zero) := refl (succ zero)
val mix_result: Eq Nat (mixA red (succ zero)) zero := refl zero
''';

const String _tupleIndexed = '''
$_imports
data D: Nat -> Type { dk: (k: Nat) -> D k; }
fun a(n: Nat, m: Nat, b: D n): Nat decreases (n, m) decreasing_by { exact ltSucc m_ } := match b {
  case dk k => match m {
    case zero => zero
    case succ m_ => c k m_ (dk k)
  }
}
and c(n: Nat, m: Nat, b: D n): Nat decreases (n, m) decreasing_by { exact ltSucc m_ } := match b {
  case dk k => match m {
    case zero => zero
    case succ m_ => a k m_ (dk k)
  }
}
val two: Nat := succ (succ zero)
val result: Eq Nat (a two (succ zero) (dk two)) zero := refl zero
''';

const String _tupleNested = '''
$_imports
fun a(n: Nat, m: Nat, z: Nat): Nat
  decreases (n, succ m, z)
  decreasing_by {
    call_1 => exact ltTrans m_ (succ m_) (succ (succ m_)) (ltSucc m_) (ltSucc (succ m_))
    | call_2 => exact ltSucc (succ m_)
  } := match m {
  case zero => z
  case succ m_ => b n m_ (a n m_ zero)
}
and b(n: Nat, x: Nat, z: Nat): Nat decreases (n, x, z) := zero
val result: Eq Nat (a zero (succ zero) zero) zero := refl zero
''';

const String _tupleCompound = '''
$_imports
import "../doxa_stdlib/lib/stdlib/measureLemmas.doxa"
fun sumA(m: Nat, n: Nat): Nat
  decreases (m + n, n) decreasing_by { call_1 => exact plusLtSucc m_ n } := match m {
  case zero => n
  case succ m_ => sumB m_ n
}
and sumB(m: Nat, n: Nat): Nat
  decreases (m + n, n) decreasing_by { call_1 => exact plusLtSucc m_ n } := match m {
  case zero => n
  case succ m_ => sumA m_ n
}
val three: Nat := succ (succ (succ zero))
val result: Eq Nat (sumA (succ (succ zero)) three) three := refl three
''';

const String _tupleEqual = '''
$_imports
fun a(m: Nat, n: Nat): Nat decreases (m, n) := b m n
and b(m: Nat, n: Nat): Nat decreases (m, n) := a m n
''';

const String _tupleArity = '''
$_imports
fun a(m: Nat, n: Nat): Nat decreases (m, n) := zero
and b(m: Nat): Nat decreases (m) := zero
''';

const String _mixed = '''
$_imports
fun a(m: Nat): Nat decreases (m) := match m {
  case zero => zero
  case succ m_ => b m_
}
and b(n: Nat): Nat := match n {
  case zero => zero
  case succ n_ => a n_
}
''';

const String _struct = '''
$_imports
fun a(m: Nat): Nat {struct m} decreases (m) := match m {
  case zero => zero
  case succ m_ => b m_
}
and b(n: Nat): Nat decreases (n) := match n {
  case zero => zero
  case succ n_ => a n_
}
''';

const String _tuple = '''
$_imports
fun a(m: Nat, n: Nat): Nat decreases (m, n) := match m {
  case zero => n
  case succ m_ => b m_ n
}
and b(m: Nat, n: Nat): Nat decreases (m, n) := match m {
  case zero => n
  case succ m_ => a m_ n
}
''';

const String _nondecreasing = '''
$_imports
fun a(m: Nat): Nat decreases (m) := b m
and b(n: Nat): Nat decreases (n) := a n
''';

const String _selfNonDecreasing = '''
$_imports
fun a(m: Nat): Nat decreases (m) := a m
and b(n: Nat): Nat decreases (n) := b n
''';

const String _relationDisagreement = '''
$_imports
data NoA: Prop {}
data NoB: Prop {}
fun relA(a: Nat, b: Nat): Prop := NoA
fun relB(a: Nat, b: Nat): Prop := NoB
fun wfA(x: Nat): Acc Nat relA x := accIntro x ((y: Nat) => (h: NoA) => NoA.rec ((_: NoA) => Acc Nat relA y) h)
fun wfB(x: Nat): Acc Nat relB x := accIntro x ((y: Nat) => (h: NoB) => NoB.rec ((_: NoB) => Acc Nat relB y) h)
fun a(m: Nat): Nat decreases (m) using (relA, wfA) := zero
and b(n: Nat): Nat decreases (n) using (relB, wfB) := zero
''';

final _tupleRelationDisagreement = _relationDisagreement.replaceFirst(
  'fun a(m: Nat): Nat decreases (m) using (relA, wfA) := zero\nand b(n: Nat): Nat decreases (n) using (relB, wfB) := zero',
  'fun a(m: Nat, n: Nat): Nat decreases (m, n) using (ltRel, natWf), (relA, wfA) := zero\nand b(n: Nat, m: Nat): Nat decreases (n, m) using (ltRel, natWf), (relB, wfB) := zero',
);

final _tupleProofDisagreement = _relationDisagreement.replaceFirst(
  'fun a(m: Nat): Nat decreases (m) using (relA, wfA) := zero\nand b(n: Nat): Nat decreases (n) using (relB, wfB) := zero',
  '''fun wfA2(x: Nat): Acc Nat relA x := match x {
  case zero => wfA zero
  case succ n => wfA (succ n)
}
fun a(m: Nat, n: Nat): Nat decreases (m, n) using (ltRel, natWf), (relA, wfA) := zero
and b(n: Nat, m: Nat): Nat decreases (n, m) using (ltRel, natWf), (relA, wfA2) := zero''',
);

const String _tupleCarrierDisagreement = '''
$_imports
data No: Prop {}
data Color: Type { red: Color; }
fun anyRel[A: Type](a: A, b: A): Prop := No
fun anyWf[A: Type](x: A): Acc A (anyRel[A]) x := accIntro x ((y: A) => (h: No) => No.rec ((_: No) => Acc A (anyRel[A]) y) h)
fun a(x: Nat, n: Nat): Nat decreases (x, n) using (anyRel[Nat], anyWf[Nat]), (ltRel, natWf) := zero
and b(c: Color, n: Nat): Nat decreases (c, n) using (anyRel[Color], anyWf[Color]), (ltRel, natWf) := zero
''';

const String _tuplePolyTelescope = '''
$_imports
fun a[A: Type](x: Nat, n: Nat): Nat decreases (x, n) := match x {
  case zero => n
  case succ x_ => b[A] x_ n
}
and b[B: Type](y: Nat, k: Nat): Nat decreases (y, k) := match y {
  case zero => k
  case succ y_ => a[B] y_ k
}
val result: Eq Nat (a[Nat] (succ zero) zero) zero := refl zero
''';

const String _tuplePolyRelation = '''
$_imports
data No: Prop {}
data BoolT: Type { tt: BoolT; ff: BoolT; }
fun polyRel[A: Type](a: BoolT, b: BoolT): Prop := No
fun polyWf[A: Type](x: BoolT): Acc BoolT (polyRel[A]) x := match x {
  case tt => accIntro tt ((y: BoolT) => (h: No) => No.rec ((_: No) => Acc BoolT (polyRel[A]) y) h)
  case ff => accIntro ff ((y: BoolT) => (h: No) => No.rec ((_: No) => Acc BoolT (polyRel[A]) y) h)
}
fun polyA[A: Type](x: BoolT, n: Nat, h: No): Nat
  decreases (x, n) using (polyRel[A], polyWf[A]), (ltRel, natWf)
  decreasing_by { exact h } := match x {
  case tt => n
  case ff => polyB[A] tt n h
}
and polyB[B: Type](x: BoolT, n: Nat, h: No): Nat
  decreases (x, n) using (polyRel[B], polyWf[B]), (ltRel, natWf)
  decreasing_by { exact h } := match x {
  case tt => n
  case ff => polyA[B] tt n h
}
fun poly_result[A: Type](h: No): Eq Nat (polyA[A] tt (succ zero) h) (succ zero) := refl (succ zero)
''';

const String _tuplePolyPadding = '''
$_imports
fun a[A: Type](x: Nat, n: Nat): Nat decreases (x, n) := match x {
  case zero => n
  case succ x_ => b[A, Nat] x_ n
}
and b[A: Type, B: Type](x: Nat, n: Nat): Nat decreases (x, n) := match x {
  case zero => n
  case succ x_ => a[A] x_ n
}
val result: Eq Nat (a[Nat] (succ zero) zero) zero := refl zero
''';

final _tupleExplicitNat = _tuple.replaceFirst(
  'decreases (m, n) := match m {',
  'decreases (m, n) using (ltRel, natWf), (ltRel, natWf) := match m {',
);

final _tuplePolyChange = _tuplePolyTelescope.replaceFirst(
  'case succ x_ => b[A] x_ n',
  'case succ x_ => b[Nat] x_ n',
);

const String _tupleShadow = '''
$_imports
fun f(m: Nat, n: Nat): Nat decreases (m, n) := match m {
  case zero => n
  case succ m_ => ((g: (n: Nat) -> Nat) => g m_) ((n: Nat) => zero)
}
and g(n: Nat, m: Nat): Nat decreases (n, m) := match n {
  case zero => m
  case succ n_ => f n_ m
}
val result: Eq Nat (f (succ zero) zero) zero := refl zero
''';

const String _tupleUnapplied = '''
$_imports
fun a(m: Nat, n: Nat): Nat decreases (m, n) := b
and b(m: Nat, n: Nat): Nat decreases (m, n) := a m n
''';

const String _tupleLevelMember = '''
$_imports
fun a.{u}[A: Type (u)](x: Nat, n: Nat): Nat decreases (x, n) := zero
and b(x: Nat, n: Nat): Nat decreases (x, n) := zero
''';

const String _tupleSiblingMeasure = '''
$_imports
fun a(m: Nat, n: Nat): Nat decreases (plus m b, n) := zero
and b(m: Nat, n: Nat): Nat decreases (m, n) := zero
''';

const String _wrongLabel = '''
$_imports
fun a(m: Nat): Nat decreases (m) decreasing_by {
  call_2 => exact ltSucc m_
} := match m {
  case zero => zero
  case succ m_ => b m_
}
and b(n: Nat): Nat decreases (n) := match n {
  case zero => zero
  case succ n_ => a n_
}
''';

void _expectOk(String source) {
  final result = runSource(source);
  expect(result.code, 0, reason: result.stderr);
}

void _expectError(String source, String text) {
  final result = runSource(source);
  expect(result.code, 1, reason: result.stdout);
  expect(result.stderr, contains(text), reason: result.stderr);
}

void main() {
  group('measured mutual acceptance', () {
    test('two members with only cross-member calls check and compute', () {
      _expectOk(_twoMember);
    });

    test('three members cover self, earlier, and later calls', () {
      _expectOk(_threeMember);
    });

    test('an explicit shared Nat pair agrees with the default', () {
      _expectOk(_explicitNat);
    });

    test('two- and three-component tuples check and compute', () {
      _expectOk(_tuple);
      _expectOk(_tupleThree);
      _expectOk(_tupleExplicitNat);
    });

    test('first, middle, and last tuple components can decrease', () {
      _expectOk(_tupleMiddle);
      _expectOk(_tupleLast);
    });

    test('mixed carriers share relations and Nat defaults', () {
      _expectOk(_tupleMixed);
    });

    test('indexed branch equations transport earlier equalities', () {
      _expectOk(_tupleIndexed);
    });

    test('nested tuple calls use outer-before-inner labels', () {
      _expectOk(_tupleNested);
      final wrongOuter = _tupleNested.replaceFirst(
        'call_1 => exact ltTrans m_ (succ m_) (succ (succ m_)) (ltSucc m_) (ltSucc (succ m_))',
        'call_1 => exact ltSucc zero',
      );
      _expectError(wrongOuter, 'call_1: Lt m_ (succ (succ m_))');
      final wrongInner = _tupleNested.replaceFirst(
        'call_2 => exact ltSucc (succ m_)',
        'call_2 => exact ltSucc zero',
      );
      _expectError(wrongInner, 'call_2: Lt (succ m_) (succ (succ m_))');
    });

    test('a compound tuple component uses a named proof arm', () {
      _expectOk(_tupleCompound);
    });

    test('a custom carrier checks and computes with using', () {
      _expectOk(_customCarrier);
    });

    test('a compound measure uses a named proof arm', () {
      _expectOk(_compound);
    });

    test('nested calls in arguments are checked', () {
      _expectOk(_nested);
    });

    test('a local binding shadows a sibling member name', () {
      _expectOk(_shadow);
    });

    test('a shared type-parameter telescope checks and computes', () {
      _expectOk(_polymorphic);
    });

    test('a shared type parameter can parameterize the relation', () {
      _expectOk(_polyRelation);
      _expectOk(_tuplePolyRelation);
    });

    test('different member telescopes check and compute', () {
      _expectOk(_polyTelescope);
    });

    test('positional type arguments pad unused positions', () {
      _expectOk(_polyPadding);
      _expectOk(_tuplePolyPadding);
    });

    test('tuple members keep different telescopes and shadowing', () {
      _expectOk(_tuplePolyTelescope);
      _expectOk(_tupleShadow);
    });

    test('generated names avoid member-local parameters', () {
      _expectOk(_wfXCollision);
      _expectOk(_wfQCollision);
      _expectOk(_wfHCollision);
    });

    test('generated names avoid member-local binders', () {
      _expectOk(_localBinderCollision);
    });

    test('nested calls use pre-order call indices', () {
      _expectOk(_nestedOrder);
      final wrongOuter = _nestedOrder.replaceFirst(
        'call_1 => exact ltSucc (succ m__)',
        'call_1 => exact ltSucc zero',
      );
      _expectError(wrongOuter, 'call_1: Lt (succ m__) (succ (succ m__))');
      final wrongInner = _nestedOrder.replaceFirst(
        'call_2 => exact ltTrans m__ (succ m__) (succ (succ m__)) (ltSucc m__) (ltSucc (succ m__))',
        'call_2 => exact ltSucc zero',
      );
      _expectError(wrongInner, 'call_2: Lt m__ (succ (succ m__))');
    });
  });

  group('measured mutual rejection', () {
    test('mixed measured and structural members are rejected', () {
      _expectError(_mixed, 'decreases is not available in a mutual block');
    });

    test('struct and decreases retain their named rejection', () {
      _expectError(_struct, 'decreases cannot be combined with {struct}');
    });

    test('unchanged cross-member calls are rejected', () {
      _expectError(_nondecreasing, 'recursive call does not decrease');
      _expectError(_tupleEqual, 'recursive call does not decrease');
    });

    test('different tuple component counts are rejected', () {
      _expectError(_tupleArity, 'same number of measure components');
    });

    test('unchanged self calls are rejected', () {
      _expectError(_selfNonDecreasing, 'recursive call does not decrease');
    });

    test('relation and proof disagreement is rejected', () {
      _expectError(
        _relationDisagreement,
        'shared measure carrier, relation, and well-foundedness proof',
      );
      _expectError(_tupleRelationDisagreement, 'at component 2');
      _expectError(_tupleProofDisagreement, 'at component 2');
    });

    test('tuple carrier disagreement is rejected at its position', () {
      _expectError(_tupleCarrierDisagreement, 'at component 1');
    });

    test('wrong call labels are rejected', () {
      _expectError(_wrongLabel, 'does not match a recursive call site');
    });

    test('duplicate labels are rejected', () {
      final source = _wrongLabel.replaceFirst(
        'call_2 => exact ltSucc m_',
        'call_1 => exact ltSucc m_ | call_1 => exact ltSucc m_',
      );
      _expectError(source, 'appears more than once');
    });

    test('mixed labelled and unlabelled arms are rejected', () {
      final source = _wrongLabel.replaceFirst(
        'call_2 => exact ltSucc m_',
        'call_1 => exact ltSucc m_ | exact ltSucc m_',
      );
      _expectError(source, 'cannot mix labelled and unlabelled arms');
    });

    test('a missing call arm is rejected', () {
      final source = _nested.replaceFirst(
        'decreases (m) :=',
        'decreases (m) decreasing_by { call_1 => exact ltSucc m_ } :=',
      );
      _expectError(source, 'missing an arm for call_2');
    });

    test('changed type instantiation is rejected', () {
      _expectError(_polyChange, 'current type parameter instantiation');
      _expectError(_tuplePolyChange, 'current type parameter instantiation');
    });

    test('incompatible type-parameter kinds are rejected', () {
      _expectError(_polyKind, 'incompatible type-parameter kinds');
    });

    test('a non-Nat measure without using is rejected', () {
      _expectError(
        _nonNatWithoutUsing,
        'non-Nat component needs a `using (R, W)` pair',
      );
    });

    test('a level-parameterized member is rejected', () {
      _expectError(_levelMember, 'level parameters are not supported');
      _expectError(_tupleLevelMember, 'level parameters are not supported');
    });

    test('a measure cannot reference a sibling member', () {
      _expectError(_siblingMeasure, 'references block member');
      _expectError(_tupleSiblingMeasure, 'references block member');
    });

    test('an unapplied member reference is rejected', () {
      _expectError(_unappliedMember, 'non-structural recursion');
      _expectError(_tupleUnapplied, 'non-structural recursion');
    });

    test('a wrong decrease proof names the obligation', () {
      _expectError(
        _wrongProof,
        'decreasing_by proof does not prove the decrease obligation',
      );
    });
  });

  test(
    'exported helpers and wrappers are ordinary and check independently',
    () async {
      final dir = Directory.systemTemp.createTempSync('doxa-mutual-export-');
      addTearDown(() => dir.deleteSync(recursive: true));
      final result = exportRootPaths(
        paths: ['test/programs/positive/measured_mutual.doxa'],
        fragmentName: 'measured-mutual-test',
        outDir: dir,
      );
      final artifact = jsonDecode(result.text) as Map<String, Object?>;
      final semantic =
          (artifact['semantic'] as Map<String, Object?>)['declarations']
              as List<dynamic>;
      final records = semantic.cast<Map<String, Object?>>();
      for (final name in const ['even', 'odd']) {
        final record = records.firstWhere(
          (d) => d['id'].toString().endsWith('/$name'),
        );
        final recursion = record['recursion'] as Map<String, Object?>;
        expect(recursion['encoding'], 'mutual-wf');
        expect(recursion['group'], isNull);
        expect(recursion['decreasingArg'], isNull);
        expect(recursion['arity'], isNull);
      }
      final core = artifact['core'] as Map<String, Object?>;
      final declarations =
          (core['declarations'] as List<dynamic>).cast<Map<String, Object?>>();
      for (final name in const [
        '_mutual_even_odd__domain',
        '_mutual_even_odd__block',
        'even',
        'odd',
      ]) {
        final record = declarations.firstWhere(
          (d) => d['id'].toString().endsWith('/$name'),
        );
        expect(record['recursion'], isNull);
      }
      final exportPath = '${dir.path}/export.json';
      final checked = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa_checker.dart',
        '--export',
        exportPath,
      ], workingDirectory: '../doxa_checker');
      expect(checked.exitCode, 0, reason: '${checked.stderr}');
      expect(checked.stdout as String, contains('doxa_checker: OK'));
    },
  );

  test(
    'exported tuple helpers and wrappers are ordinary and check independently',
    () async {
      final dir = Directory.systemTemp.createTempSync(
        'doxa-mutual-tuple-export-',
      );
      addTearDown(() => dir.deleteSync(recursive: true));
      final result = exportRootPaths(
        paths: ['test/programs/positive/measured_mutual_tuple.doxa'],
        fragmentName: 'measured-mutual-tuple-test',
        outDir: dir,
      );
      final artifact = jsonDecode(result.text) as Map<String, Object?>;
      final semantic =
          (artifact['semantic'] as Map<String, Object?>)['declarations']
              as List<dynamic>;
      final records = semantic.cast<Map<String, Object?>>();
      for (final name in const ['firstA', 'firstB', 'laterA', 'laterB']) {
        final record = records.firstWhere(
          (d) => d['id'].toString().endsWith('/$name'),
        );
        final recursion = record['recursion'] as Map<String, Object?>;
        expect(recursion['encoding'], 'mutual-wf');
        expect(recursion['group'], isNull);
        expect(recursion['decreasingArg'], isNull);
        expect(recursion['arity'], isNull);
      }
      final core = artifact['core'] as Map<String, Object?>;
      final declarations =
          (core['declarations'] as List<dynamic>).cast<Map<String, Object?>>();
      for (final name in const [
        '_mutual_firstA_firstB__domain',
        '_mutual_firstA_firstB__block',
        '_mutual_laterA_laterB__domain',
        '_mutual_laterA_laterB__block',
        'firstA',
        'firstB',
        'laterA',
        'laterB',
      ]) {
        final record = declarations.firstWhere(
          (d) => d['id'].toString().endsWith('/$name'),
        );
        expect(record['recursion'], isNull);
      }
      final exportPath = '${dir.path}/export.json';
      final checked = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa_checker.dart',
        '--export',
        exportPath,
      ], workingDirectory: '../doxa_checker');
      expect(checked.exitCode, 0, reason: '${checked.stderr}');
      expect(checked.stdout as String, contains('doxa_checker: OK'));
    },
  );

  test('tuple helper names avoid declaration and binder collisions', () {
    final dir = Directory.systemTemp.createTempSync(
      'doxa-mutual-tuple-collision-',
    );
    addTearDown(() => dir.deleteSync(recursive: true));
    final result = exportRootPaths(
      paths: ['test/programs/positive/measured_mutual_tuple_collision.doxa'],
      fragmentName: 'measured-mutual-tuple-collision',
      outDir: dir,
    );
    final artifact = jsonDecode(result.text) as Map<String, Object?>;
    final core = artifact['core'] as Map<String, Object?>;
    final ids =
        (core['declarations'] as List<dynamic>)
            .map((d) => (d as Map<String, Object?>)['id'].toString())
            .toList();
    expect(ids.any((id) => id.endsWith('/_mutual_a_b__tag_2')), isTrue);
    expect(ids.any((id) => id.endsWith('/_mutual_a_b__domain_2')), isTrue);
    expect(ids.any((id) => id.endsWith('/_mutual_a_b__block_2')), isTrue);
  });

  test('helper names are fresh and deterministic under collision', () {
    final dir = Directory.systemTemp.createTempSync('doxa-mutual-collision-');
    addTearDown(() => dir.deleteSync(recursive: true));
    final result = exportRootPaths(
      paths: ['test/programs/positive/measured_mutual_collision.doxa'],
      fragmentName: 'measured-mutual-collision',
      outDir: dir,
    );
    final artifact = jsonDecode(result.text) as Map<String, Object?>;
    final core = artifact['core'] as Map<String, Object?>;
    final ids =
        (core['declarations'] as List<dynamic>)
            .map((d) => (d as Map<String, Object?>)['id'].toString())
            .toList();
    expect(ids.any((id) => id.endsWith('/_mutual_a_b__tag')), isTrue);
    expect(ids.any((id) => id.endsWith('/_mutual_a_b__tag_2')), isTrue);
  });
}
