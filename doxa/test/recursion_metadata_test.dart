/// Recursion metadata follows the elaborated lambda telescope.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

SProgram _parse(String src) {
  final result = parseProgram(src);
  if (result is Success<ParseError, SProgram>) return result.value;
  if (result is Partial<ParseError, SProgram>) return result.value;
  fail('parse failed: $result');
}

const _constrained = '''
typeclass C[A] {
  fun e(): A;
  fun op(x: A): A;
}

data List[A] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}

fun sum[A: C](xs: List A): A := match xs {
  case nil => e
  case cons x rest => op (sum A rest)
}
''';

void main() {
  test('a constrained recursive function counts the inserted dictionary', () {
    final env = elabProgram(_parse(_constrained));
    final sum = env.bindings.firstWhere((binding) => binding.name == 'sum');
    expect(sum.recArity, 3);
    expect(sum.recDecreasingArg, 1);
  });

  test('a struct-annotated constrained function counts the dictionary', () {
    final env = elabProgram(
      _parse('''
typeclass C[A] {
  fun e(): A;
  fun op(x: A): A;
}

data List[A] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}

fun g[A: C](xs: List A, ys: List A): A {struct xs} := match xs {
  case nil => e
  case cons x rest => op (g A rest ys)
}
'''),
    );
    final g = env.bindings.firstWhere((binding) => binding.name == 'g');
    expect(g.recArity, 4);
    expect(g.recDecreasingArg, 1);
  });

  test('an unconstrained recursive function keeps its metadata', () {
    final env = elabProgram(
      _parse('''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ m_ => succ (plus m_ n)
}
'''),
    );
    final plus = env.bindings.firstWhere((binding) => binding.name == 'plus');
    expect(plus.recArity, 2);
    expect(plus.recDecreasingArg, 0);
  });

  test('the VFun guard unfolds on the list, not the dictionary', () {
    final env = elabProgram(_parse(_constrained));
    final ctx = env.toCtx();
    final sum = eval(const TTop('sum'), ctx.env);
    const dictionary = VNeutral(NVar(100));
    const typeA = VType(LLevel(0));
    const nil = VConstr('List', 'nil', [typeA]);
    const cons = VConstr('List', 'cons', [typeA, VNeutral(NVar(101)), nil]);

    var unfolded = apply(sum, typeA, ctx.dataDecls);
    unfolded = apply(unfolded, cons, ctx.dataDecls);
    unfolded = apply(unfolded, dictionary, ctx.dataDecls);
    expect(unfolded, isNot(isA<VFun>()));

    var stuck = apply(sum, typeA, ctx.dataDecls);
    stuck = apply(stuck, const VNeutral(NVar(102)), ctx.dataDecls);
    stuck = apply(stuck, dictionary, ctx.dataDecls);
    expect(stuck, isA<VFun>());
    expect((stuck as VFun).spine, hasLength(3));
  });
}
