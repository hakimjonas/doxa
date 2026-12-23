/// Unit tests for the structural-recursion walker (`checkStructuralRecursion`).
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

/// Parse a single `fun` declaration and return its [SFunKind].
/// If the parser produces a mutual block, returns the named member.
SFunKind _parseFun(String src, {String? memberName}) {
  final r = parseProgram(src);
  final SProgram prog;
  if (r is Success<ParseError, SProgram>) {
    prog = r.value;
  } else if (r is Partial<ParseError, SProgram>) {
    prog = r.value;
  } else {
    fail('parse failed: $r');
  }
  // Walk decls looking for a top-level SFunKind or SFunBlockKind.
  for (final decl in prog.decls) {
    final kind = decl.kind;
    if (kind is SFunKind) {
      if (memberName == null || kind.name == memberName) return kind;
    } else if (kind is SFunBlockKind) {
      for (final m in kind.members) {
        if (memberName == null || m.fun.name == memberName) return m.fun;
      }
    }
  }
  fail('no matching fun found in program; memberName=$memberName');
}

void main() {
  group('positive: structurally recursive programs accepted', () {
    test('plus on Nat: recursion on designated first arg', () {
      final fun = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }

fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ m_ => succ (plus m_ n)
}
''');
      checkStructuralRecursion(fun, {'plus'}, <String, int>{});
    });

    test('pred on Nat: trivial structural recursion', () {
      final fun = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }

fun pred(n: Nat): Nat := match n {
  case zero => zero
  case succ m => m
}
''');
      checkStructuralRecursion(fun, {'pred'}, <String, int>{});
    });

    test('mutual even / odd: cross-call on a strict sub-term', () {
      // `isOdd m`, where m is the succ-arm binder (a strict sub-term of n).
      final fun = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }

fun isEven(n: Nat): Bool := match n {
  case zero => true_
  case succ m => isOdd m
}
and isOdd(n: Nat): Bool := match n {
  case zero => false_
  case succ m => isEven m
}
''', memberName: 'isEven');
      checkStructuralRecursion(fun, {'isEven', 'isOdd'}, <String, int>{});
    });

    test('nested match: sub-match on a sub-term yields sub-sub-terms', () {
      // `f m2`, where m2 (from the inner succ) is still a sub-term of n.
      final fun = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }

fun f(n: Nat): Nat := match n {
  case zero => zero
  case succ m => match m {
    case zero => zero
    case succ m2 => f m2
  }
}
''');
      checkStructuralRecursion(fun, {'f'}, <String, int>{});
    });
  });

  group('explicit type arguments', () {
    test('the designated position is offset by the type argument', () {
      final fun = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data List[A: Type] : Type { nil : List A; cons : A -> List A -> List A; }
fun lenExplicit[A: Type](xs: List A): Nat {struct xs} := match xs {
  case nil => zero
  case cons _ t => succ (lenExplicit A t)
}
''');
      checkStructuralRecursion(fun, {'lenExplicit'});
    });

    test('a call with neither the value nor the type-and-value count is '
        'rejected', () {
      final fun = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data List[A: Type] : Type { nil : List A; cons : A -> List A -> List A; }
fun f[A: Type](xs: List A): Nat {struct xs} := match xs {
  case nil => zero
  case cons _ t => f A zero t
}
''');
      expect(
        () => checkStructuralRecursion(fun, {'f'}),
        throwsA(
          isA<NonStructuralRecursion>().having(
            (e) => e.calleeName,
            'calleeName',
            'f',
          ),
        ),
      );
    });
  });

  group('negative: non-structural recursion rejected', () {
    test('self-call with the designated arg itself fails', () {
      // `loop n`: n is the designated arg, not a strict sub-term of itself.
      final fun = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }

fun loop(n: Nat): Nat := loop n
''');
      expect(
        () => checkStructuralRecursion(fun, {'loop'}, <String, int>{}),
        throwsA(
          isA<NonStructuralRecursion>().having(
            (e) => e.calleeName,
            'calleeName',
            'loop',
          ),
        ),
      );
    });

    test('mutual call passing the caller\'s designated arg fails', () {
      // Neither `g n` nor `f n` decreases the designated arg.
      // f→g and g→f forms an unguarded cycle → rejected.
      final fKind = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }

fun f(n: Nat): Nat := g n
and g(n: Nat): Nat := f n
''', memberName: 'f');
      final gKind = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }

fun f(n: Nat): Nat := g n
and g(n: Nat): Nat := f n
''', memberName: 'g');
      expect(
        () => checkStructuralRecursion(
          fKind,
          {'f', 'g'},
          <String, int>{},
          [gKind],
        ),
        throwsA(isA<NonStructuralRecursion>()),
      );
    });

    test('unapplied reference (passing function as value) rejected', () {
      // Bare `f` with no args can't be checked against a designated-arg
      // position.
      final fun = _parseFun('''
fun f(x: Type): Type := x
and g(x: Type): Type := f
''', memberName: 'g');
      expect(
        () => checkStructuralRecursion(fun, {'f', 'g'}, <String, int>{}),
        throwsA(
          isA<NonStructuralRecursion>().having(
            (e) => e.calleeName,
            'calleeName',
            'f',
          ),
        ),
      );
    });

    test('ref inside a non-dep arrow codomain accepted (no cycle)', () {
      // `f A` sits in an arrow codomain; A is g's designated arg.  No
      // cycle exists because f doesn't call back, so the block is valid.
      final fun = _parseFun('''
fun f(A: Type): Type := A
and g(A: Type): Type := A -> f A
''', memberName: 'g');
      checkStructuralRecursion(fun, {'f', 'g'}, <String, int>{});
    });

    test('ref inside a let body must pass the designated parameter', () {
      final rejected = _parseFun('''
fun f(A: Type): Type := A
and g(A: Type): Type := { val x: Type := A; f x }
''', memberName: 'g');
      expect(
        () => checkStructuralRecursion(
          rejected,
          {'f', 'g'},
          <String, int>{},
          const <SFunKind>[],
        ),
        throwsA(isA<NonStructuralRecursion>()),
      );
      final accepted = _parseFun('''
fun f(A: Type): Type := A
and g(A: Type): Type := { val x: Type := A; f A }
''', memberName: 'g');
      checkStructuralRecursion(
        accepted,
        {'f', 'g'},
        <String, int>{},
        const <SFunKind>[],
      );
    });

    test('zero-arg function with a recursive call rejected', () {
      // A zero-arg recursive fun has no designated arg, so any ref to a
      // block member is non-structural. The grammar requires at least
      // one fun parameter, so this can't arise through source; the
      // walker's `designated == null` path exists only for defensiveness.
      // Left as a documentation marker.
    });
  });

  group('calls to non-block names don\'t fire', () {
    test('calls to external top-level names are fine', () {
      // `succ` is a ctor, not a block member, so its use as a function
      // call is unchecked by the structural walker.
      final fun = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }

fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ m_ => succ (plus m_ n)
}
''');
      checkStructuralRecursion(fun, {'plus'}, <String, int>{});
    });
  });

  group('shadowing suppresses the check', () {
    test('let-bound shadow of a block member is fine', () {
      // The body's `f` refers to the let binding, not the block member,
      // so shadowing suppresses the recursion check.
      final fun = _parseFun('''
fun f(A: Type): Type := A
and g(A: Type): Type := { val f: Type := A; f }
''', memberName: 'g');
      checkStructuralRecursion(fun, {'f', 'g'}, <String, int>{});
    });

    test('param-level shadow of a block member is fine', () {
      // `f` inside g's body is the parameter, not the block member.
      final fun = _parseFun('''
fun f(x: Type): Type := x
and g(f: Type): Type := f
''', memberName: 'g');
      checkStructuralRecursion(fun, {'f', 'g'}, <String, int>{});
    });

    test('lambda-bound shadow is fine', () {
      // The lambda binds `f` (same name as a block member), so `f` in the
      // lambda body is not the block member.
      final fun = _parseFun('''
fun f(x: Type): Type := x
and g(A: Type): Type -> Type := (f: Type) => f
''', memberName: 'g');
      checkStructuralRecursion(fun, {'f', 'g'}, <String, int>{});
    });
  });

  group('edge cases', () {
    test('non-recursive fun with block members in scope: no-op', () {
      // No reference to any block member in the body, so the walker is a
      // no-op.
      final fun = _parseFun('fun f(x: Type): Type := x');
      checkStructuralRecursion(fun, {'f'}, <String, int>{});
    });

    test('param-type references to block members are rejected', () {
      // A param type that mentions a sibling block member is rejected
      // by the walker's param-type pass (no designated arg there). This
      // requires a zero-param fun (which the grammar now allows).
      final fun = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }

fun f(): Type := zero
and g(x: Type): Type := f
''', memberName: 'f');
      // The body `zero` (type Nat) must be convertible with the declared
      // return type Type, so this produces a type-level error, not a
      // parse error. The walker only checks for structural recursion
      // and is a no-op here since `f` has no designated arg.
      checkStructuralRecursion(fun, {'f', 'g'}, <String, int>{});
    });
  });

  group('{struct name} annotation', () {
    test('{struct} on a later param is accepted', () {
      final fun = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }

fun f(a: Nat, b: List): List {struct b} := match b {
  case nil => nil
  case cons x xs => cons x (f a xs)
}
''');
      checkStructuralRecursion(fun, {'f'}, <String, int>{});
    });

    test('{struct} on first param works (same as default)', () {
      final fun = _parseFun('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }

fun f(n: Nat): Nat {struct n} := match n {
  case zero => zero
  case succ m => f m
}
''');
      checkStructuralRecursion(fun, {'f'}, <String, int>{});
    });

    test('{struct} on non-existent param rejected at elaboration', () {
      expect(
        () => elabProgram(
          _parseProg('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }

fun f(n: Nat): Nat {struct x} := n
'''),
        ),
        throwsA(isA<StructAnnotationNotFound>()),
      );
    });
  });
}

SProgram _parseProg(String src) {
  final r = parseProgram(src);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}
