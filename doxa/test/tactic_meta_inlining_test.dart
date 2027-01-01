/// Tactic proof terms with nested open goal metas must finalize meta-free
/// and re-check in a context without a `MetaContext`.
library;

import 'package:doxa/src/ctx.dart';
import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/meta.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/prelude.dart';
import 'package:doxa/src/surface.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

final PreludeData prelude = loadPrelude();

SProgram _parse(String src) {
  final r = parseProgram(src);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

const _indexedInduction = '''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
data List: Type { nil: List; cons: Nat -> List -> List; }
data Bool: Type { false_: Bool; true_: Bool; }
data In: Nat -> List -> Prop {
  inHere: (iid: Nat) -> (irest: List) -> In iid (cons iid irest);
  inTail: (iid: Nat) -> (ihead: Nat) -> (irest: List) -> In iid irest -> In iid (cons ihead irest);
}
fun isConsList(xs: List): Bool := match xs { case nil => false_ case cons _ _ => true_ }
theorem inIsCons: (id: Nat) -> (l: List) -> In id l -> Eq Bool (isConsList l) true_ := by {
  intro id; intro l; intro h; induction h; refl; refl
  }
''';

void main() {
  test('indexed induction tactic proof stores a meta-free checked term', () {
    var env = TopEnv(
      prelude.bindings,
      prelude.dataDecls,
      const {},
      prelude.namespaceBindings,
    );
    final prog = _parse(_indexedInduction);
    List<TopBinding> checked = const [];
    for (final decl in prog.decls) {
      final produced = elabDecl(env, decl);
      checked = checkDeclResult(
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

    final binding = checked.firstWhere((b) => b.name == 'inIsCons');
    expect(firstMetaIdIn(binding.term), isNull);
    expect(termContainsMeta(binding.term), isFalse);

    final freshEnv = TopEnv(
      env.bindings,
      env.dataDecls,
      env.classRegistry,
      env.namespaceBindings,
      ImportState(),
    );
    final Ctx ctx = freshEnv.toCtx();
    expect(ctx.metas, isNull);
    expect(
      () => check(ctx, binding.term, eval(binding.type, ctx.env)),
      returnsNormally,
    );
  });
}
