/// The `= ` equality sugar elaborates to `Eq A lhs rhs`.
library;

import 'package:doxa/src/check.dart' show NotAType;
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

/// Elaborate [src] from the ambient prelude, without kernel-checking bodies.
TopEnv _elab(String src) {
  final prelude = loadPrelude();
  var env = TopEnv(
    prelude.bindings,
    prelude.dataDecls,
    const {},
    prelude.namespaceBindings,
  );
  for (final decl in _parse(src).decls) {
    final produced = elabDecl(env, decl);
    env = TopEnv(
      [...env.bindings, ...produced.bindings],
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

val reflEq : (a: Nat) -> a = a := (a: Nat) => refl a
val explicit : (a: Nat) -> Eq Nat a a := (a: Nat) => refl a

val calcEq : (a: Nat) -> (b: Nat) -> Eq Nat a b -> a = b :=
  (a: Nat) => (b: Nat) => (h: Eq Nat a b) => calc(a = b := h)
val calcExplicit : (a: Nat) -> (b: Nat) -> Eq Nat a b -> Eq Nat a b :=
  (a: Nat) => (b: Nat) => (h: Eq Nat a b) => h
''';

void main() {
  final env = _elab(_program);
  TopBinding binding(String name) =>
      env.bindings.firstWhere((b) => b.name == name);

  test('lhs = rhs elaborates to the same type as Eq A lhs rhs', () {
    expect(binding('reflEq').type, binding('explicit').type);
  });

  test('a calc endpoint written a = b elaborates to Eq Nat a b', () {
    expect(binding('calcEq').type, binding('calcExplicit').type);
  });

  test('a proposition carrier is rejected', () {
    expect(
      () => _elab('''
data Unit : Type { unit : Unit; }
val bad : (p: Prop) -> p = p := (p: Prop) => refl p
'''),
      throwsA(isA<NotAType>()),
    );
  });
}
