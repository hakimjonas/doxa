/// Tests for declaration-prefix reuse in the tooling checker session.
library;

import 'dart:io';

import 'package:doxa_tooling/src/output.dart';
import 'package:doxa_tooling/src/web_check.dart';
import 'package:test/test.dart';

void main() {
  group('IncrementalCheckSession', () {
    const initial = '''
data Bool : Type { true_ : Bool; false_ : Bool; }
val first : Bool := true_
val second : Bool := first
val third : Bool := second
''';

    test('later edit reuses the earlier declaration prefix', () {
      final session = IncrementalCheckSession(filename: 'incremental.doxa');
      expect(session.update(initial), isA<CheckSuccess>());

      const changed = '''
data Bool : Type { true_ : Bool; false_ : Bool; }
val first : Bool := true_
val second : Bool := first
val third : Bool := false_
''';
      final output = session.update(changed);
      expect(output, isA<CheckSuccess>());
      expect(session.lastRecheckStart, 3);
      expect(session.lastReusedDeclarationCount, 3);
      expect(session.lastRecheckedDeclarationCount, 1);
      expect(output.toJson(), checkSourceOutput(changed).toJson());
    });

    test('earlier edit rechecks its complete suffix', () {
      final session = IncrementalCheckSession(filename: 'incremental.doxa');
      session.update(initial);
      const changed = '''
data Bool : Type { true_ : Bool; false_ : Bool; }
val first : Bool := true_
val second : Bool := false_
val third : Bool := second
''';
      expect(session.update(changed), isA<CheckSuccess>());
      expect(session.lastRecheckStart, 2);
      expect(session.lastRecheckedDeclarationCount, 2);
    });

    test('failure followed by repair reuses the successful prefix', () {
      final session = IncrementalCheckSession(filename: 'incremental.doxa');
      session.update(initial);
      const broken = '''
data Bool : Type { true_ : Bool; false_ : Bool; }
val first : Bool := true_
val second : Bool := first
val third : Bool := Type
''';
      expect(session.update(broken), isA<CheckFailure>());
      expect(session.lastReusedDeclarationCount, 3);
      expect(session.update(initial), isA<CheckSuccess>());
      expect(session.lastReusedDeclarationCount, 3);
      expect(session.lastRecheckedDeclarationCount, 1);
    });

    test('parse failure retains records for a later repair', () {
      final session = IncrementalCheckSession(filename: 'incremental.doxa');
      session.update(initial);
      const broken = ')';

      expect(session.update(broken), isA<CheckFailure>());
      expect(session.lastFallbackReason, 'parse_failure');

      expect(session.update(initial), isA<CheckSuccess>());
      expect(session.lastReusedDeclarationCount, 4);
      expect(session.lastRecheckedDeclarationCount, 0);
    });

    test('parse failures retain their furthest source span', () {
      const source = 'val value : Type :=\n';

      final output = checkSourceOutput(source);

      expect(output, isA<CheckFailure>());
      final failure = output as CheckFailure;
      expect(failure.errors, hasLength(1));
      expect(failure.errors.single.span?.start, source.length);
      expect(failure.errors.single.span?.end, source.length);
      expect(failure.errors.single.message, 'expected an expression');
    });

    test('repair completes normal forms retained from a failed pass', () {
      final session = IncrementalCheckSession(filename: 'incremental.doxa');
      const broken = '''
data Bool : Type { true_ : Bool; false_ : Bool; }
val first : Bool := true_
val second : Bool := first
val third : Bool := Type
''';
      const repaired = '''
data Bool : Type { true_ : Bool; false_ : Bool; }
val first : Bool := true_
val second : Bool := first
val third : Bool := second
''';

      expect(session.update(broken), isA<CheckFailure>());
      final output = session.update(repaired);

      expect(output, isA<CheckSuccess>());
      expect(session.lastReusedDeclarationCount, 3);
      expect(output.toJson(), checkSourceOutput(repaired).toJson());
    });

    test('root import change resets import resolution and records', () {
      final directory = Directory.systemTemp.createTempSync(
        'doxa_incremental_',
      );
      try {
        File(
          '${directory.path}/one.doxa',
        ).writeAsStringSync('data One : Type { one : One; }');
        File(
          '${directory.path}/two.doxa',
        ).writeAsStringSync('data Two : Type { two : Two; }');
        final filename = '${directory.path}/root.doxa';
        final session = IncrementalCheckSession(filename: filename);
        expect(session.update('import "one.doxa"'), isA<CheckSuccess>());
        expect(session.update('import "two.doxa"'), isA<CheckSuccess>());
        expect(session.lastFallbackReason, 'root_imports_changed');
        expect(session.lastRecheckStart, 0);
        expect(session.lastReusedDeclarationCount, 0);
      } finally {
        directory.deleteSync(recursive: true);
      }
    });

    test('external import invalidation rebuilds the session baseline', () {
      final directory = Directory.systemTemp.createTempSync(
        'doxa_incremental_',
      );
      try {
        final dependency = File('${directory.path}/dependency.doxa')
          ..writeAsStringSync('data One : Type { one : One; }');
        final session = IncrementalCheckSession(
          filename: '${directory.path}/root.doxa',
        );
        const source = 'import "dependency.doxa"\nval x : One := one\n';
        expect(session.update(source), isA<CheckSuccess>());
        expect(session.importsPath(dependency.path), isTrue);

        dependency.writeAsStringSync('data Two : Type { two : Two; }');
        session.invalidateImports();

        expect(session.update(source), isA<CheckFailure>());
        expect(session.lastFallbackReason, 'initial_check');
      } finally {
        directory.deleteSync(recursive: true);
      }
    });

    test(
      'editing a later parent class rechecks an earlier dependent class',
      () {
        const initial = '''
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
''';
        const changed = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Child[A: Type]: Parent[A] {
  fun child(x: A): Bool;
}
typeclass Parent[A: Type] {
  fun parent(x: A): Bool;
  fun parentAgain(x: A): Bool := parent x;
}
impl Parent[Nat] {
  fun parent(x: Nat): Bool := true_;
}
impl Child[Nat] {
  fun child(x: Nat): Bool := true_;
}
''';
        final session = IncrementalCheckSession(filename: 'forward.doxa');
        expect(session.update(initial), isA<CheckSuccess>());
        final output = session.update(changed);
        expect(output, isA<CheckSuccess>());
        expect(session.lastRecheckStart, 2);
        expect(session.lastReusedDeclarationCount, 2);
        expect(output.toJson(), checkSourceOutput(changed).toJson());
      },
    );

    test(
      'editing a later parent instance rechecks an earlier dependent impl',
      () {
        const initial = '''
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
''';
        const changed = '''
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
  fun equals(x: Nat, y: Nat): Bool := false_;
}
''';
        final session = IncrementalCheckSession(filename: 'forward-impl.doxa');
        expect(session.update(initial), isA<CheckSuccess>());
        final output = session.update(changed);
        expect(output, isA<CheckSuccess>());
        expect(session.lastRecheckStart, 4);
        expect(session.lastReusedDeclarationCount, 4);
        expect(output.toJson(), checkSourceOutput(changed).toJson());
      },
    );

    test('a forward derived-parent normal form survives invalidation', () {
      const initial = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Child[A: Type]: Parent[A] { fun child(x: A): Bool; }
typeclass Parent[A: Type] { fun parent(x: A): Bool; }
impl Child[Nat] { fun child(x: Nat): Bool := true_; }
impl Parent[Nat] { fun parent(x: Nat): Bool := true_; }
fun parentViaChild[A: Child](x: A): Bool := parent x
val result : Bool := parentViaChild Nat zero
''';
      const changed = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Child[A: Type]: Parent[A] { fun child(x: A): Bool; }
typeclass Parent[A: Type] { fun parent(x: A): Bool; }
impl Child[Nat] { fun child(x: Nat): Bool := true_; }
impl Parent[Nat] { fun parent(y: Nat): Bool := true_; }
fun parentViaChild[A: Child](x: A): Bool := parent x
val result : Bool := parentViaChild Nat zero
''';
      final session = IncrementalCheckSession(filename: 'forward-nf.doxa');
      final first = session.update(initial) as CheckSuccess;
      expect(
        first.declarations.firstWhere((d) => d.name == 'result').normalForm,
        'true_',
      );
      final output = session.update(changed) as CheckSuccess;
      expect(session.lastRecheckStart, 4);
      expect(
        output.declarations.firstWhere((d) => d.name == 'result').normalForm,
        'true_',
      );
      expect(output.toJson(), checkSourceOutput(changed).toJson());
    });

    test(
      'appending a missing later parent rechecks an earlier failed class',
      () {
        const initial = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Child[A: Type]: Parent[A] {
  fun child(x: A): Bool;
}
''';
        const added = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Child[A: Type]: Parent[A] {
  fun child(x: A): Bool;
}
typeclass Parent[A: Type] {
  fun parent(x: A): Bool;
}
''';
        final session = IncrementalCheckSession(filename: 'forward-added.doxa');
        expect(session.update(initial), isA<CheckFailure>());
        final output = session.update(added);
        expect(output, isA<CheckSuccess>());
        expect(session.lastRecheckStart, 2);
        expect(session.lastReusedDeclarationCount, 2);
        expect(output.toJson(), checkSourceOutput(added).toJson());
      },
    );
  });

  group('IncrementalCheckSession partial semantics', () {
    const prefix = '''
data Bool : Type { true_ : Bool; false_ : Bool; }
val first : Bool := true_
''';
    const broken = '$prefix\nval second : Bool := Type\n';

    test('a failure carries the checked prefix before the first error', () {
      final session = IncrementalCheckSession(filename: 'partial.doxa');
      final output = session.update(broken);
      expect(output, isA<CheckFailure>());
      final failure = output as CheckFailure;

      expect(failure.errors, hasLength(1));
      expect(failure.errors.single.message, contains('type mismatch'));
      expect(
        failure.declarations.map((d) => d.name),
        containsAll(<String>['Bool', 'true_', 'false_', 'first']),
      );
      expect(failure.semInfo, isNotEmpty);
      final prefixOutput = checkSourceOutput(prefix);
      expect(prefixOutput, isA<CheckSuccess>());
      expect(failure.checkedCount, (prefixOutput as CheckSuccess).count);
      expect(failure.toJson().containsKey('declarations'), isFalse);
      expect(failure.toJson().containsKey('semInfo'), isFalse);
      expect(failure.toJson().containsKey('checkedCount'), isFalse);
    });

    test('a failure in the first declaration carries no partial info', () {
      final session = IncrementalCheckSession(filename: 'partial.doxa');
      final output = session.update(
        'val broken : Bool := Type\nval later : Bool := true_\n',
      );
      expect(output, isA<CheckFailure>());
      final failure = output as CheckFailure;

      expect(failure.declarations, isEmpty);
      expect(failure.semInfo, isEmpty);
      expect(failure.checkedCount, 0);
    });

    test('repairing the failing declaration restores full semantic info', () {
      final session = IncrementalCheckSession(filename: 'partial.doxa');
      expect(session.update(broken), isA<CheckFailure>());

      final output = session.update('$prefix\nval second : Bool := first\n');
      expect(output, isA<CheckSuccess>());
      expect(session.lastReusedDeclarationCount, 2);
      expect(session.lastRecheckedDeclarationCount, 1);
      expect(
        (output as CheckSuccess).semInfo.any((info) => info.name == 'first'),
        isTrue,
      );
    });

    test('a declaration failure carries the resolved imports cache', () {
      final directory = Directory.systemTemp.createTempSync(
        'doxa_incremental_',
      );
      try {
        final dependency = File('${directory.path}/dependency.doxa')
          ..writeAsStringSync('data One : Type { one : One; }');
        final session = IncrementalCheckSession(
          filename: '${directory.path}/root.doxa',
        );
        const source =
            'import "dependency.doxa"\n'
            'val good : One := one\n'
            'val broken : One := Type\n';

        final output = session.update(source);
        expect(output, isA<CheckFailure>());
        final failure = output as CheckFailure;

        expect(failure.imports, isNotNull);
        expect(
          failure.imports!.importState.sourceFiles.keys,
          contains(dependency.resolveSymbolicLinksSync()),
        );
        expect(failure.toJson().containsKey('imports'), isFalse);
      } finally {
        directory.deleteSync(recursive: true);
      }
    });

    test('parse recovery keeps imports; import failures carry no cache', () {
      final directory = Directory.systemTemp.createTempSync(
        'doxa_incremental_',
      );
      try {
        File(
          '${directory.path}/dependency.doxa',
        ).writeAsStringSync('data One : Type { one : One; }');
        final session = IncrementalCheckSession(
          filename: '${directory.path}/root.doxa',
        );
        expect(
          session.update('import "dependency.doxa"\nval good : One := one\n'),
          isA<CheckSuccess>(),
        );

        final recovered = session.update(
          'import "dependency.doxa"\nval good : One :=\n',
        );
        expect(recovered, isA<CheckFailure>());
        expect((recovered as CheckFailure).errors, isNotEmpty);
        expect(
          recovered.imports,
          isNotNull,
          reason: 'the recovered import still resolves',
        );

        final resolutionFailure = session.update(
          'import "missing.doxa"\nval good : One := one\n',
        );
        expect(resolutionFailure, isA<CheckFailure>());
        expect((resolutionFailure as CheckFailure).imports, isNull);
      } finally {
        directory.deleteSync(recursive: true);
      }
    });
  });
}
