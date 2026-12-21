/// Typeclass surface through the CLI: a class and an instance elaborate,
/// and unsupported forms report their named diagnostics.
library;

import 'dart:async';
import 'dart:convert';
import 'dart:io';

import 'package:doxa/src/source.dart';
import 'package:doxa_tooling/src/export.dart';
import 'package:doxa_tooling/src/output.dart' show CheckFailure, CheckSuccess;
import 'package:doxa_tooling/src/web_check.dart' show checkSourceOutput;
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

void main() {
  group('typeclass surface', () {
    test('typeclass declaration is accepted', () {
      const src = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
typeclass Default[A: Type] {
  fun default(): A;
}
''';
      final r = runSource(src);
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('impl declaration is accepted for a declared class', () {
      const src = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
typeclass Default[A: Type] {
  fun default(): A;
}
impl Default[Nat] {
  fun default(): Nat := zero;
}
''';
      final r = runSource(src);
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('a superclass is accepted', () {
      const src = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
typeclass Default[A: Type] {
  fun default(): A;
}
typeclass WithDefault[A: Type]: Default[A] {
  fun withDefault(): A;
}
''';
      final r = runSource(src);
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('two superclasses are accepted', () {
      const src = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
typeclass Left[A: Type] {
  fun left(x: A): A;
}
typeclass Right[A: Type] {
  fun right(x: A): A;
}
typeclass Both[A: Type]: Left[A] & Right[A] {
  fun both(x: A): A;
}
''';
      final r = runSource(src);
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('a class law that uses an operation projection checks', () {
      // The fixture consumes the stdlib algebra module, so checking it
      // elaborates the module's law fields through the import.
      final fixture = File('test/fixtures/class_laws_algebra.doxa');
      final r = runSource(fixture.readAsStringSync(), filename: fixture.path);
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('a ring checks the square and the qualified projections', () {
      // The fixture imports the ring, so the module's `squareOne` refl and
      // the fixture's `square_two` refl are both checked, together with
      // `Ring.multiply` and the inherited `Ring.add`.
      final fixture = File('test/fixtures/ring_int.doxa');
      final r = runSource(fixture.readAsStringSync(), filename: fixture.path);
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
      expect(r.stdout, contains('OK'));
    });

    test('a commutative ring checks the commutative reductions', () {
      // The fixture imports the algebra module, so the `AddCommMonoid[Int]`,
      // `AddCommGroup[Int]`, and `CommRing[Int]` instances, their derived
      // parents, and the `addComm`/`multiplyComm` reductions are all
      // elaborated. `sumViaComm Int` and the `CommRing` constraint
      // exercises for `square`, `double`, `negTwice`, and `sum` follow.
      final fixture = File('test/fixtures/comm_ring_int.doxa');
      final r = runSource(fixture.readAsStringSync(), filename: fixture.path);
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
      expect(r.stdout, contains('OK'));
    });

    test('a block val dictionary supplies a class projection', () {
      // SPEC's local dictionary: an ordinary `val` binding of the
      // dictionary type, followed by a call that needs the dictionary.
      const src = '''
import "../doxa_stdlib/lib/stdlib/algebra.doxa"
fun g(x: Nat): Nat := {
  val d : AddMonoid Nat := _impl_AddMonoid_Nat;
  add x x
}
val r : Eq Nat (g (succ zero)) (succ (succ zero)) := refl (succ (succ zero))
''';
      final r = runSource(src);
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('an ambiguous bare method name reports the diagnostic', () {
      // `one` is declared by `Monoid` and `Ring` and has no top-level
      // binding, so the bare name stays ambiguous after the top-level step
      // of SPEC's Projection names order.
      const src = '''
import "../doxa_stdlib/lib/stdlib/algebra.doxa"
val bad: Nat := one
''';
      final r = runSource(src);
      expect(r.code, 1);
      expect(r.stderr, contains('ambiguous class method'));
      expect(r.stderr, contains('Monoid.one'));
      expect(r.stderr, contains('Ring.one'));
    });

    test('a top-level function wins over the class projections', () {
      // `multiply` is declared by `Monoid` and `Ring` and by `nat.doxa`.
      // The top-level binding selects the Nat operation, so the same bare
      // name that reported ambiguity before the top-level step now checks.
      const src = '''
import "../doxa_stdlib/lib/stdlib/algebra.doxa"
val twice_two: Eq Nat (multiply (succ zero) (succ zero)) (succ zero) :=
  refl (succ zero)
''';
      final r = runSource(src);
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('an accepted expected-type projection program exports cleanly', () {
      const src = '''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
typeclass Monoid[A: Type] {
  fun multiply(x: A, y: A): A;
  fun one(): A;
}
impl Monoid[Nat] {
  fun multiply(x: Nat, y: Nat): Nat := zero;
  fun one(): Nat := succ zero;
}
val directOne: Nat := Monoid.one
fun needNat(x: Nat): Nat := x
val argOne: Nat := needNat Monoid.one
val lambdaOne: (x: Nat) -> Nat := (x: Nat) => Monoid.one
val eqOne: Eq Nat Monoid.one (succ zero) := refl (succ zero)
''';
      final dir = Directory.systemTemp.createTempSync(
        'doxa-projection-export-',
      );
      addTearDown(() => dir.deleteSync(recursive: true));
      final filename = '${dir.path}/projection_export.doxa';
      final result = exportFragment(
        root: SourceFile(filename: filename, text: src),
        allowedModules: {moduleIdForPath(filename)},
        fragmentName: 'toy-v1',
        outDir: dir,
      );
      expect(result.declarationCount, greaterThan(0));
    });

    test('a missing instance carets the call site, not the class', () {
      const src = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
data Color : Type { red : Color; blue : Color; }
val bad: Bool := equals red red
''';
      final r = runSource(src);
      expect(r.code, 1);
      expect(r.stderr, contains('no instance found'));
      expect(r.stderr, contains('test.doxa:6:18'));
      expect(r.stderr, isNot(contains('test.doxa:2:')));
    });

    test('an unknown class reports the named diagnostic', () {
      const src = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
impl Default[Nat] {
  fun default(): Nat := zero;
}
''';
      final r = runSource(src);
      expect(r.code, 1);
      expect(r.stderr, contains('unknown typeclass'));
      expect(r.stderr, contains('"Default"'));
    });

    test('an unsolved typeclass obligation maps to its web error kind', () {
      const src = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
typeclass Tag[A: Type] {
  fun tag(): Nat;
}
impl Tag[Nat] {
  fun tag(): Nat := succ zero;
}
val bad : Nat := Tag.tag
''';
      final output = checkSourceOutput(src, filename: 'test.doxa');
      final errors = switch (output) {
        CheckFailure(:final errors) => errors,
        CheckSuccess() => fail('expected a check failure'),
      };
      expect(errors, hasLength(1));
      expect(errors.single.kind, 'unsolved_typeclass_obligation');
      expect(errors.single.message, contains('unsolved typeclass obligation'));
    });

    test('a forward parent class is accepted by CLI and web check', () {
      const src = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Child[A: Type]: Parent[A] {
  fun child(x: A): Bool;
}
typeclass Parent[A: Type] {
  fun parent(x: A): Bool;
}
impl Parent[Nat] {
  fun parent(x: Nat): Bool := true_;
}
impl Child[Nat] {
  fun child(x: Nat): Bool := true_;
}
fun parentViaChild[A: Child](x: A): Bool := parent x
val result : Bool := parentViaChild Nat zero
''';
      final r = runSource(src);
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
      expect(checkSourceOutput(src), isA<CheckSuccess>());
    });

    test('forward impl parent instances are accepted by CLI and web check', () {
      const src = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}
impl Ord[Nat] {
  fun cmp(x: Nat, y: Nat): Bool := true_;
}
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := true_;
}
val result : Bool := equals zero zero
''';
      final r = runSource(src);
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
      expect(checkSourceOutput(src), isA<CheckSuccess>());
    });

    test('a superclass cycle reports one diagnostic in CLI and web check', () {
      const src = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
typeclass A[A: Type]: B[A] { fun a(x: A): Nat; }
typeclass B[A: Type]: A[A] { fun b(x: A): Nat; }
''';
      final r = runSource(src);
      expect(r.code, 1);
      expect(r.stderr, contains('superclass cycle: A -> B -> A'));
      expect('error:'.allMatches(r.stderr).length, 1);
      final output = checkSourceOutput(src);
      final errors = switch (output) {
        CheckFailure(:final errors) => errors,
        CheckSuccess() => fail('expected a check failure'),
      };
      expect(errors, hasLength(1));
      expect(errors.single.kind, 'typeclass_unsupported');
      expect(errors.single.message, contains('superclass cycle: A -> B -> A'));
      expect(
        errors.single.span?.start,
        src.indexOf('A[A]', src.indexOf('typeclass B')),
      );
    });

    test(
      'a dependent class before a superclass cycle reports one diagnostic',
      () {
        const src = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
typeclass C[A: Type]: A[A] { fun c(x: A): Nat; }
typeclass A[A: Type]: B[A] { fun a(x: A): Nat; }
typeclass B[A: Type]: A[A] { fun b(x: A): Nat; }
''';
        final closing = src.indexOf('A[A]', src.indexOf('typeclass B'));
        final r = runSource(src);
        expect(r.code, 1);
        expect(r.stderr, contains('superclass cycle: A -> B -> A'));
        expect('error:'.allMatches(r.stderr).length, 1);
        final output = checkSourceOutput(src);
        final errors = switch (output) {
          CheckFailure(:final errors) => errors,
          CheckSuccess() => fail('expected a check failure'),
        };
        expect(errors, hasLength(1));
        expect(errors.single.kind, 'typeclass_unsupported');
        expect(errors.single.span?.start, closing);
      },
    );

    test(
      'a dependent class after a superclass cycle reports one diagnostic',
      () {
        const src = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
typeclass A[A: Type]: B[A] { fun a(x: A): Nat; }
typeclass B[A: Type]: A[A] { fun b(x: A): Nat; }
typeclass C[A: Type]: A[A] { fun c(x: A): Nat; }
''';
        final closing = src.indexOf('A[A]', src.indexOf('typeclass B'));
        final r = runSource(src);
        expect(r.code, 1);
        expect(r.stderr, contains('superclass cycle: A -> B -> A'));
        expect('error:'.allMatches(r.stderr).length, 1);
        final output = checkSourceOutput(src);
        final errors = switch (output) {
          CheckFailure(:final errors) => errors,
          CheckSuccess() => fail('expected a check failure'),
        };
        expect(errors, hasLength(1));
        expect(errors.single.kind, 'typeclass_unsupported');
        expect(errors.single.span?.start, closing);
      },
    );

    test('an impl depending on a cycle class reports one diagnostic', () {
      const src = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
typeclass A[A: Type]: B[A] { fun a(x: A): Nat; }
typeclass B[A: Type]: A[A] { fun b(x: A): Nat; }
impl A[Nat] { fun a(x: Nat): Nat := zero; }
''';
      final closing = src.indexOf('A[A]', src.indexOf('typeclass B'));
      final r = runSource(src);
      expect(r.code, 1);
      expect(r.stderr, contains('superclass cycle: A -> B -> A'));
      expect('error:'.allMatches(r.stderr).length, 1);
      final output = checkSourceOutput(src);
      final errors = switch (output) {
        CheckFailure(:final errors) => errors,
        CheckSuccess() => fail('expected a check failure'),
      };
      expect(errors, hasLength(1));
      expect(errors.single.kind, 'typeclass_unsupported');
      expect(errors.single.span?.start, closing);
    });

    test('a forward derived-parent val has the in-order normal form', () {
      const src = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Child[A: Type]: Parent[A] { fun child(x: A): Bool; }
typeclass Parent[A: Type] { fun parent(x: A): Bool; }
impl Child[Nat] { fun child(x: Nat): Bool := true_; }
impl Parent[Nat] { fun parent(x: Nat): Bool := true_; }
fun parentViaChild[A: Child](x: A): Bool := parent x
val result : Bool := parentViaChild Nat zero
''';
      final output = checkSourceOutput(src);
      final success = output as CheckSuccess;
      final result = success.declarations.firstWhere((d) => d.name == 'result');
      expect(result.normalForm, 'true_');
    });

    test(
      'a missing forward parent instance reports at the original impl span',
      () {
        const src = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}
impl Ord[Nat] {
  fun cmp(x: Nat, y: Nat): Bool := true_;
}
''';
        final r = runSource(src);
        expect(r.code, 1);
        expect(r.stderr, contains('no instance found'));
        expect(r.stderr, contains('Eqb'));
        final output = checkSourceOutput(src);
        final errors = switch (output) {
          CheckFailure(:final errors) => errors,
          CheckSuccess() => fail('expected a check failure'),
        };
        expect(errors, hasLength(1));
        expect(errors.single.kind, 'no_instance_found');
        expect(
          errors.single.span?.start,
          src.indexOf('Ord[Nat]', src.indexOf('impl')),
        );
      },
    );
  });
}
