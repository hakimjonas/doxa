/// Block-expression local bindings: parse, elaborate, eval, infer, pretty.
library;

import 'package:doxa/src/check.dart';
import 'package:doxa/src/ctx.dart';
import 'package:doxa/src/elab.dart';
import 'package:doxa/src/env.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/pretty.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

Term ee(String src) {
  final r = parseExpr(src);
  final expr = switch (r) {
    Success<ParseError, SExpr>(:final value) => value,
    Partial<ParseError, SExpr>(:final value) => value,
    _ => fail('parse failed: $r'),
  };
  return elabExpr(TopEnv.empty, expr);
}

SProgram parseProgramOk(String src) {
  final r = parseProgram(src);
  return switch (r) {
    Success<ParseError, SProgram>(:final value) => value,
    Partial<ParseError, SProgram>(:final value) => value,
    _ => fail('parse failed: $r'),
  };
}

void main() {
  group('Block parsing', () {
    test('block with one annotated binding parses to SLetKind', () {
      final r = parseExpr('{ val x: Type := Type; x }');
      expect(r, isA<Success<ParseError, SExpr>>());
      final v = (r as Success<ParseError, SExpr>).value.kind;
      expect(v, isA<SLetKind>());
      final k = v as SLetKind;
      expect(k.param, 'x');
      expect(k.domain?.kind, const STypeKind(null));
    });

    test('block with unannotated binding parses (rejected at elab)', () {
      final r = parseExpr('{ val x := Type; x }');
      expect(r, isA<Success<ParseError, SExpr>>());
      final v = (r as Success<ParseError, SExpr>).value.kind;
      expect(v, isA<SLetKind>());
      expect((v as SLetKind).domain, isNull);
    });

    test('block with no bindings is just its result expression', () {
      final r = parseExpr('{ Type }');
      expect(r, isA<Success<ParseError, SExpr>>());
      final v = (r as Success<ParseError, SExpr>).value.kind;
      expect(v, isA<STypeKind>());
    });

    test('a block must end in a result expression', () {
      expect(
        parseExpr('{ val x: Type := Type }'),
        isA<Failure<ParseError, SExpr>>(),
      );
    });

    test('val is reserved: cannot be a bare identifier', () {
      expect(parseExpr('val'), isA<Failure<ParseError, SExpr>>());
    });

    test('let is no longer reserved: usable as an identifier', () {
      final r = parseExpr('let');
      expect(r, isA<Success<ParseError, SExpr>>());
      final v = (r as Success<ParseError, SExpr>).value.kind;
      expect(v, isA<SIdentKind>());
      expect((v as SIdentKind).name, 'let');
    });
  });

  group('Block elaboration (de Bruijn)', () {
    test('body references bound name via TBound(0)', () {
      final t = ee('{ val x: Type 1 := Type; x }');
      expect(
        t,
        const TLet(TType(LLevel(1)), TType(LLevel(0)), TBound(0), name: 'x'),
      );
    });

    test('two bindings: result refers to outer via TBound(1)', () {
      final t = ee('{ val x: Type 1 := Type; val y: Type 1 := Type; x }');
      // Under inner's binder, x = TBound(1), y = TBound(0).
      expect(
        t,
        const TLet(
          TType(LLevel(1)),
          TType(LLevel(0)),
          TLet(TType(LLevel(1)), TType(LLevel(0)), TBound(1), name: 'y'),
          name: 'x',
        ),
      );
    });

    test('elab infers an unannotated binding from the bound expr', () {
      final t = ee('{ val x := Type; x }');
      expect(
        t,
        const TLet(TType(LLevel(1)), TType(LLevel(0)), TBound(0), name: 'x'),
      );
    });
  });

  group('Block evaluation', () {
    test('bound value is inlined into env; no block value remains', () {
      final t = ee('{ val x: Type 6 := Type 5; x }');
      final v = eval(t, const ENil());
      expect(v, isA<VType>());
      expect((v as VType).level, const LLevel(5));
    });

    test('shared value across body uses', () {
      final t = ee('{ val x: Type 4 := Type 3; x -> x }');
      final nf_ = nf(t);
      // Normalizes to TPi(Type 3, Type 3): binding gone, both x resolved.
      expect(nf_, isA<TPi>());
      final pi = nf_ as TPi;
      expect(pi.domain, const TType(LLevel(3)));
      expect(pi.codomain, const TType(LLevel(3)));
    });
  });

  group('Block type inference', () {
    test('infer type of block body under extended ctx', () {
      final t = ee('{ val x: Type 1 := Type; x }');
      expect(t, isA<TLet>());
      final env = elabProgram(
        parseProgramOk('val x: Type 2 := { val x: Type 1 := Type; x }'),
      );
      expect(env.bindings, hasLength(1));
    });

    test('block checked against expected type (success)', () {
      final program = parseProgramOk(
        'val y: Type 2 := { val x: Type 1 := Type; x }',
      );
      final env = elabProgram(program);
      expect(env.bindings, hasLength(1));
    });

    test('block with ill-typed bound expression fails at elab time', () {
      // `Type : Type 1` is NOT <= `Type 0` (the annotation); the bound
      // is now checked against the domain at elab time via check mode.
      final program = parseProgramOk(
        'val y: Type 1 := { val x: Type := Type; x }',
      );
      expect(() => elabProgram(program), throwsA(isA<TypeMismatch>()));
    });

    test('block with matching types succeeds (Type 1 annotation)', () {
      final program = parseProgramOk(
        'val y: Type 2 := { val x: Type 1 := Type; x }',
      );
      final env = elabProgram(program);
      final b = env.bindings[0];
      final ctx = env.toCtx();
      // No throw = success.
      check(ctx, b.term, eval(b.type, ctx.env));
    });

    test('a checked block tail takes its motive from the result type', () {
      final env = checkProgram(
        parseProgramOk('''
data Bool : Type { true_ : Bool; false_ : Bool; }
fun f(b: Bool): Bool := {
  val k : Bool := true_;
  match b {
    case true_ => true_
    case false_ => false_
  }
}
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('f'));
    });
  });

  group('Kernel let check rule', () {
    test('a checked let body takes the motive from the expected type', () {
      // The check rule is load-bearing: the body is a TMatch with no
      // motive, which infer mode rejects. The expected type supplies the
      // constant motive for the arm checks.
      final env = elabProgram(
        parseProgramOk('data Bool : Type { true_ : Bool; false_ : Bool; }'),
      );
      final ctx = env.toCtx();
      const match = TMatch(TBound(0), null, [
        TMatchCase('true_', 0, TConstr('Bool', 'true_', []), []),
        TMatchCase('false_', 0, TConstr('Bool', 'false_', []), []),
      ]);
      const letTerm = TLet(
        TData('Bool', []),
        TConstr('Bool', 'true_', []),
        match,
      );
      check(ctx, letTerm, const VData('Bool', []));
    });

    test('an ill-typed checked let body still throws', () {
      // The surface rejects a wrong arm type at elaboration, so forge the
      // term to exercise the kernel rule directly.
      final env = elabProgram(
        parseProgramOk('''
data Bool : Type { true_ : Bool; false_ : Bool; }
data Nat : Type { zero : Nat; }
'''),
      );
      final ctx = env.toCtx();
      const match = TMatch(TBound(0), null, [
        TMatchCase('true_', 0, TConstr('Nat', 'zero', []), []),
        TMatchCase('false_', 0, TConstr('Nat', 'zero', []), []),
      ]);
      const letTerm = TLet(
        TData('Bool', []),
        TConstr('Bool', 'true_', []),
        match,
      );
      expect(
        () => check(ctx, letTerm, const VData('Bool', [])),
        throwsA(isA<TypeMismatch>()),
      );
    });
  });

  group('Stack safety of blocks', () {
    test('10,000-deep nested binding normalizes without blowing stack', () {
      // Built kernel-first as nested TLet (the desugared block form).
      // Verifies _EvalLetBody frames are tail-style.
      const depth = 10000;
      Term inner = const TBound(0);
      for (var i = 0; i < depth; i++) {
        inner = TLet(const TType(LLevel(0)), const TType(LLevel(0)), inner);
      }
      final v = eval(inner, const ENil());
      expect(v, isA<VType>());
      expect((v as VType).level, const LLevel(0));
    });

    test('10,000-deep checked binding completes without blowing stack', () {
      // The check rule's frames are tail-style too: the body check for
      // each level is scheduled after the level's frame fires, so the
      // driver does not recurse on the Dart stack.
      const depth = 10000;
      Term inner = const TBound(0);
      for (var i = 0; i < depth; i++) {
        inner = TLet(const TType(LLevel(1)), const TType(LLevel(0)), inner);
      }
      final v = check(const CNil(), inner, const VType(LLevel(1)));
      expect(v, isA<VType>());
    });
  });

  group('Block + cumulativity', () {
    test('block body type uses cumulativity upward', () {
      final env = elabProgram(
        parseProgramOk('val y: Type 2 := { val x: Type 1 := Type; Type }'),
      );
      final b = env.bindings[0];
      final ctx = env.toCtx();
      check(ctx, b.term, eval(b.type, ctx.env));
    });

    test('block body type rejected when target is too narrow', () {
      // The body is checked against the declared type during elaboration,
      // so the mismatch is raised at elab time.
      expect(
        () => elabProgram(
          parseProgramOk('val y: Type 0 := { val x: Type 1 := Type; Type }'),
        ),
        throwsA(isA<TypeMismatch>()),
      );
    });
  });

  group('Block pretty-printing', () {
    test('simple binding round-trips as a block', () {
      final t = ee('{ val x: Type 1 := Type; x }');
      expect(prettyTerm(t), '{ val x: Type 1 := Type; x }');
    });
  });

  group('Local val rec', () {
    test('val rec parses to SLetKind with isRec', () {
      final r = parseExpr('{ val rec f(x: Nat): Nat := x; f }');
      expect(r, isA<Success<ParseError, SExpr>>());
      final v = (r as Success<ParseError, SExpr>).value.kind;
      expect(v, isA<SLetKind>());
      expect((v as SLetKind).isRec, isTrue);
    });

    test('val rec elaborates to TLet with isRec', () {
      final prog = parseProgramOk('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
val t := { val rec f(x: Nat): Nat := x; f(zero) }
''');
      final env = elabProgram(prog);
      expect(env.bindings, hasLength(3)); // Nat.rec + Nat.rect + t
      final b = env.bindings[2];
      expect(b.term, isA<TLet>());
      final let = b.term as TLet;
      expect(let.isRec, isTrue);
      expect(let.name, 'f');
    });

    test('val rec non-recursive body (no self-call) type-checks', () {
      final env = elabProgram(
        parseProgramOk('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ m_ => succ (plus m_ n)
}
val r : Nat := { val rec f(x: Nat): Nat := x; f(zero) }
'''),
      );
      final b = env.bindings.lastWhere((b) => b.name == 'r');
      final ctx = env.toCtx();
      check(ctx, b.term, eval(b.type, ctx.env));
    });

    test('val rec body type-checks (non-recursive body)', () {
      final env = elabProgram(
        parseProgramOk('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ m_ => succ (plus m_ n)
}
val r : Nat := {
  val rec f(x: Nat): Nat := x;
  f(succ zero)
}
'''),
      );
      final b = env.bindings.lastWhere((b) => b.name == 'r');
      final ctx = env.toCtx();
      check(ctx, b.term, eval(b.type, ctx.env));
    });

    test('val rec with multiple params parses and type-checks', () {
      final env = elabProgram(
        parseProgramOk('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ m_ => succ (plus m_ n)
}
val r : Nat := {
  val rec f(a: Nat, b: Nat): Nat := a;
  f zero zero
}
'''),
      );
      final b = env.bindings.lastWhere((b) => b.name == 'r');
      final ctx = env.toCtx();
      check(ctx, b.term, eval(b.type, ctx.env));
    });
  });

  group('Block bindings before implicit calls', () {
    const prelude = '''
data Eq[A: Type]: A -> A -> Prop {
  refl: (x: A) -> Eq A x x;
}
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
fun idI{A: Type}(x: A): A := x
''';

    test('a block val before an implicit call checks', () {
      // The inserted meta must be applied to a distinct neutral for the
      // binding, not to its value.
      final env = checkProgram(
        parseProgramOk('''
$prelude
fun g(x: Nat): Nat := { val d : Nat := zero; idI x }
val r : Eq Nat (g (succ zero)) (succ zero) := refl (succ zero)
'''),
      );
      expect(env.bindings.where((b) => b.name == 'r'), hasLength(1));
    });

    test('an aliased block value before an implicit call checks', () {
      final env = checkProgram(
        parseProgramOk('''
$prelude
fun g(x: Nat, y: Nat): Nat := { val d : Nat := y; idI x }
val r : Eq Nat (g (succ zero) (succ (succ zero))) (succ zero) :=
  refl (succ zero)
'''),
      );
      expect(env.bindings.where((b) => b.name == 'r'), hasLength(1));
    });

    test('a block val keeps its definitional unfolding', () {
      final env = checkProgram(
        parseProgramOk('''
$prelude
fun g(x: Nat): Nat := { val d : Nat := zero; d }
val r : Eq Nat (g (succ zero)) zero := refl zero
'''),
      );
      expect(env.bindings.where((b) => b.name == 'r'), hasLength(1));
    });

    test('an aliased block val keeps its definitional unfolding', () {
      final env = checkProgram(
        parseProgramOk('''
$prelude
fun g(y: Nat): Nat := { val d : Nat := y; d }
val r : Eq Nat (g (succ zero)) (succ zero) := refl (succ zero)
'''),
      );
      expect(env.bindings.where((b) => b.name == 'r'), hasLength(1));
    });

    test('an implicit call on the block binding itself checks', () {
      final env = checkProgram(
        parseProgramOk('''
$prelude
fun g(x: Nat): Nat := { val d : Nat := zero; idI d }
val r : Eq Nat (g (succ zero)) zero := refl zero
'''),
      );
      expect(env.bindings.where((b) => b.name == 'r'), hasLength(1));
    });
  });
}
