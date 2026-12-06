/// `xs ++ ys` elaborates to `append A xs ys` and computes like it.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/prelude.dart';
import 'package:doxa/src/surface.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

SProgram _parse(String src) {
  final result = parseProgram(src);
  if (result is Success<ParseError, SProgram>) return result.value;
  if (result is Partial<ParseError, SProgram>) return result.value;
  fail('parse failed: $result');
}

/// Elaborate and declaration-check [src] the way the CLI does, from the
/// prelude, so the append reduction and the associativity proof are checked.
TopEnv _elabAndCheck(String src) {
  final prelude = loadPrelude();
  var env = TopEnv(
    prelude.bindings,
    prelude.dataDecls,
    const {},
    prelude.namespaceBindings,
  );
  for (final decl in _parse(src).decls) {
    final produced = elabDecl(env, decl);
    final checked = checkDeclResult(
      TopEnv(
        env.bindings,
        [...env.dataDecls, ...produced.dataDecls],
        env.classRegistry,
        env.namespaceBindings,
      ),
      produced,
    );
    env = TopEnv(
      [...env.bindings, ...checked],
      [...env.dataDecls, ...produced.dataDecls],
      {...env.classRegistry, ...produced.classRegistry},
      mergeNamespace(env.namespaceBindings, produced.namespaceBindings),
    );
  }
  return env;
}

const _program = '''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}

data List[A: Type] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}

fun append{A: Type}(xs: List A, ys: List A): List A := match xs {
  case nil => ys
  case cons x rest => cons x (append rest ys)
}

val xs: List Nat := cons zero nil
val ys: List Nat := cons (succ zero) nil

val viaSugar: List Nat := xs ++ ys
val inferred := xs ++ ys
val viaExplicit: List Nat := append xs ys

val computedEq: Eq (List Nat) (cons zero nil ++ cons (succ zero) nil)
    (cons zero (cons (succ zero) nil)) := refl (cons zero (cons (succ zero) nil))

val rightAssoc: (a: List Nat) -> (b: List Nat) -> (c: List Nat) ->
    Eq (List Nat) (a ++ (b ++ c)) (a ++ b ++ c) :=
  (a: List Nat) => (b: List Nat) => (c: List Nat) => refl (a ++ (b ++ c))
''';

void main() {
  final env = _elabAndCheck(_program);
  TopBinding binding(String name) =>
      env.bindings.firstWhere((b) => b.name == name);

  test('visited sugar and explicit append elaborate to the same term', () {
    expect(binding('viaSugar').term, binding('viaExplicit').term);
    expect(binding('inferred').term, binding('viaExplicit').term);
  });

  test('++ reduces like append', () {
    expect(binding('computedEq').name, 'computedEq');
  });

  test('++ is right-associative at the term level', () {
    expect(binding('rightAssoc').name, 'rightAssoc');
  });
}
