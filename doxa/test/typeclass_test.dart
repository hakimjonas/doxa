import 'package:doxa/src/elab.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

/// Parse a program, asserting success.
SProgram pp(String input) {
  final r = parseProgram(input);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

/// Parse a single expression, asserting success.
SExpr pe(String input) {
  final r = parseExpr(input);
  if (r is Success<ParseError, SExpr>) return r.value;
  if (r is Partial<ParseError, SExpr>) return r.value;
  fail('parse failed: $r');
}

String _parentName(SExpr parent) {
  var cursor = parent;
  while (cursor.kind is SAppKind) {
    cursor = (cursor.kind as SAppKind).fn;
  }
  return (cursor.kind as SIdentKind).name;
}

void main() {
  group('Typeclass parsing', () {
    test('typeclass Eq[A] parses to STypeclassKind', () {
      final prog = pp('typeclass Eq[A] { fun equals(x: A, y: A): Bool }');
      expect(prog.decls.length, 1);
      final kind = prog.decls.first.kind;
      expect(kind, isA<STypeclassKind>());
      final tc = kind as STypeclassKind;
      expect(tc.name, 'Eq');
      expect(tc.typeParams.length, 1);
      expect(tc.typeParams.first.$1, 'A');
      expect(tc.methods.length, 1);
      expect(tc.methods.first.name, 'equals');
    });

    test('typeclass with superclass parses', () {
      final prog = pp(
        'typeclass Ord[A]: Eq[A] { fun compare(x: A, y: A): Int }',
      );
      expect(prog.decls.length, 1);
      final kind = prog.decls.first.kind as STypeclassKind;
      expect(kind.superclass, isNotNull);
      expect(kind.superclasses, hasLength(1));
    });

    test('typeclass with two superclasses parses in declaration order', () {
      const source =
          'typeclass Both[A]: Eq[A] & Ord[A] { fun compare(x: A, y: A): Int }';
      final prog = pp(source);
      final kind = prog.decls.first.kind as STypeclassKind;
      expect(kind.superclasses, hasLength(2));
      expect(kind.superclass, kind.superclasses.first);
      expect(
        [for (final parent in kind.superclasses) _parentName(parent)],
        ['Eq', 'Ord'],
      );
      for (final parent in kind.superclasses) {
        expect(parent.span.isSynthetic, isFalse);
        expect(
          source.substring(parent.span.start, parent.span.end),
          isNotEmpty,
        );
      }
    });

    test('typeclass with no superclass has an empty parent list', () {
      final prog = pp('typeclass Eq[A] { fun equals(x: A, y: A): Bool }');
      final kind = prog.decls.first.kind as STypeclassKind;
      expect(kind.superclass, isNull);
      expect(kind.superclasses, isEmpty);
    });

    test('impl Eq[Int] parses to SImplKind', () {
      final prog = pp(
        'impl Eq[Int] { fun equals(x: Int, y: Int): Bool := true }',
      );
      expect(prog.decls.length, 1);
      final kind = prog.decls.first.kind;
      expect(kind, isA<SImplKind>());
      final impl = kind as SImplKind;
      expect(impl.members.length, 1);
      expect(impl.members.first.name, 'equals');
    });

    test('fun with constrained param [A: Eq] parses', () {
      final prog = pp('fun find[A: Eq](x: A): A := x');
      expect(prog.decls.length, 1);
      final kind = prog.decls.first.kind;
      expect(kind, isA<SFunKind>());
    });

    test('fun with multi-constraint [A: Eq & Ord] parses', () {
      final prog = pp('fun sorted[A: Eq & Ord](xs: List[A]): List[A] := xs');
      expect(prog.decls.length, 1);
      final kind = prog.decls.first.kind;
      expect(kind, isA<SFunKind>());
    });
  });

  group('Typeclass declaration kind', () {
    test('STypeclassKind has correct name', () {
      const tc = STypeclassKind('Eq', [], []);
      expect(tc.name, 'Eq');
    });

    test('STypeclassKind with type params', () {
      const tc = STypeclassKind('Eq', [('A', null)], []);
      expect(tc.typeParams.length, 1);
    });

    test('STypeclassKind with superclass', () {
      const superRef = SExpr(SIdentKind('Eq'), DoxaSpan.synthetic);
      const tc = STypeclassKind('Ord', [('A', null)], [], superclass: superRef);
      // superclass is tested via the parser test above.
      expect(tc.name, 'Ord');
      expect(tc.superclass, superRef);
      expect(tc.superclasses, [superRef]);
    });

    test('STypeclassKind compares and hashes the ordered parent list', () {
      const p = SExpr(SIdentKind('P'), DoxaSpan.synthetic);
      const q = SExpr(SIdentKind('Q'), DoxaSpan.synthetic);
      const pq = STypeclassKind('C', [], [], superclasses: [p, q]);
      const qp = STypeclassKind('C', [], [], superclasses: [q, p]);
      const same = STypeclassKind('C', [], [], superclasses: [p, q]);
      expect(pq, same);
      expect(pq.hashCode, same.hashCode);
      expect(pq, isNot(qp));
      expect(pq.superclass, p);
      expect(pq.toString(), contains('superclasses:'));
    });
  });

  group('Instance parsing', () {
    test('SImplKind parsing from full program', () {
      final prog = pp(
        'impl Eq[Int] { fun equals(x: Int, y: Int): Bool := true }',
      );
      final impl = prog.decls.first.kind as SImplKind;
      expect(impl.typeclassRef.kind, isA<SAppKind>());
    });

    test('Simple fun constraint works', () {
      final prog = pp('fun id[A: Type](x: A): A := x');
      expect(prog.decls.length, 1);
    });
  });

  group('Elaboration smoke tests', () {
    test('empty program elaborates', () {
      final topEnv = elabProgram(pp(''));
      expect(topEnv.bindings.length, 0);
    });

    test('simple val with type annotation works', () {
      final topEnv = elabProgram(pp('val x: Type 1 := Type'));
      expect(topEnv.bindings.length, 1);
      expect(topEnv.bindings.first.name, 'x');
    });

    test('simple fun elaborates', () {
      final topEnv = elabProgram(pp('fun id[A: Type](x: A): A := x'));
      expect(topEnv.bindings.length, 1);
      expect(topEnv.bindings.first.name, 'id');
    });
  });

  group('Typeclass elaboration', () {
    test('typeclass declaration is accepted', () {
      final env = elabProgram(
        pp('''
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Eqb[A: Type] { fun equals(x: A, y: A): Bool }
'''),
      );
      expect(env.lookupData('Eqb'), isNotNull);
      expect(env.bindings.any((b) => b.name == 'Eqb.equals'), isTrue);
    });

    test('impl declaration is accepted for a declared class', () {
      final env = elabProgram(
        pp('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Eqb[A: Type] { fun equals(x: A, y: A): Bool }
impl Eqb[Nat] { fun equals(x: Nat, y: Nat): Bool := true_ }
'''),
      );
      expect(env.classRegistry['Eqb']!.instances.length, 1);
    });

    test('superclass is accepted and recorded', () {
      final env = elabProgram(
        pp('''
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Eqb[A: Type] { fun equals(x: A, y: A): Bool }
typeclass Ord[A: Type]: Eqb[A] { fun cmp(x: A, y: A): Bool }
'''),
      );
      final ord = env.classRegistry['Ord']!;
      expect(ord.superclassName, 'Eqb');
      expect(ord.superclassParameters, ['A']);
    });

    test('a second instance for the same head is rejected', () {
      expect(
        () => elabProgram(
          pp('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Eqb[A: Type] { fun equals(x: A, y: A): Bool }
impl Eqb[Nat] { fun equals(x: Nat, y: Nat): Bool := true_ }
impl Eqb[Nat] { fun equals(x: Nat, y: Nat): Bool := false_ }
'''),
        ),
        throwsA(isA<OverlappingInstances>()),
      );
    });
  });
}
