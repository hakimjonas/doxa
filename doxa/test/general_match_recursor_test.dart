/// General typed-measure match and recursor lowering, automatic discharge,
/// wildcard expansion, body `by` blocks, and guarded-fallback removal.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/import_resolver.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/prelude.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

const String _imports = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
import "../doxa_stdlib/lib/stdlib/measureLemmas.doxa"
''';

TopEnv _elabSource(String src) {
  final result = parseProgram(src);
  final SProgram program;
  if (result is Success<ParseError, SProgram>) {
    program = result.value;
  } else if (result is Partial<ParseError, SProgram>) {
    program = result.value;
  } else {
    fail('parse failed: $result');
  }
  final prelude = loadPrelude();
  final importState = ImportState()..currentImportPath = 'test.doxa';
  final resolver = ImportResolver(importState, prelude: prelude);
  resolver.processTransitiveImports(program);

  var bindings = <TopBinding>[...resolver.bindings];
  var dataDecls = <DataDecl>[...resolver.dataDecls];
  var classRegistry = <String, ClassInfo>{...resolver.classRegistry};
  var namespaceBindings = <String, Set<String>>{...resolver.namespaceBindings};
  for (final decl in program.decls) {
    if (decl.kind is SImportKind) continue;
    final produced = elabDecl(
      TopEnv(
        bindings,
        dataDecls,
        classRegistry,
        namespaceBindings,
        importState,
      ),
      decl,
    );
    dataDecls = <DataDecl>[...dataDecls, ...produced.dataDecls];
    bindings = <TopBinding>[
      ...bindings,
      ...checkDeclResult(
        TopEnv(
          bindings,
          dataDecls,
          classRegistry,
          namespaceBindings,
          importState,
        ),
        produced,
      ),
    ];
    classRegistry = <String, ClassInfo>{
      ...classRegistry,
      ...produced.classRegistry,
    };
    namespaceBindings = mergeNamespace(
      namespaceBindings,
      produced.namespaceBindings,
    );
  }
  return TopEnv(bindings, dataDecls, classRegistry, namespaceBindings);
}

Term _nat(int n) {
  Term term = const TConstr('Nat', 'zero', <Term>[]);
  for (var i = 0; i < n; i++) {
    term = TConstr('Nat', 'succ', <Term>[term]);
  }
  return term;
}

Term _apply(String name, List<Term> args) => args.fold(TTop(name), TApp.new);

Term _termHead(Term term) {
  var current = term;
  while (current is TLam) {
    current = current.body;
  }
  while (current is TApp) {
    current = current.fn;
  }
  return current;
}

const String _source = '''
$_imports
data No: Prop {}
data Color: Type { red: Color; blue: Color; green: Color; }
fun colorRel(a: Color, b: Color): Prop := No
fun colorWf(x: Color): Acc Color colorRel x := match x {
  case red => accIntro red ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
  case blue => accIntro blue ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
  case green => accIntro green ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
}

fun wild(c: Color, h: No): Color
  decreases (c)
  using (colorRel, colorWf)
  decreasing_by { exact h } := match c {
    case red => wild blue h
    case _ => red
  }

data Box: Nat -> Type {
  bz: Box zero;
  bs: (n: Nat) -> Box n -> Box (succ n);
}

fun grow(n: Nat, b: Box n): Box n
  decreases (n)
  using (ltRel, natWf) := match b {
    case bz => bz
    case bs k rest => bs k (grow k rest)
  }

fun subGen(m: Nat): Nat
  decreases (sub m (succ zero))
  using (ltRel, natWf)
  decreasing_by { exact subStepLt m__ } := match m {
    case zero => zero
    case succ m_ => match m_ {
      case zero => zero
      case succ m__ => succ (subGen m_)
    }
  }

data Tree: Type { leaf: Tree; node: Tree -> Tree; }
fun treeRel(a: Tree, b: Tree): Prop := No
fun treeWf(x: Tree): Acc Tree treeRel x := match x {
  case leaf => accIntro leaf ((y: Tree) => (h: No) =>
    No.rec ((_: No) => Acc Tree treeRel y) h)
  case node k => accIntro (node k) ((y: Tree) => (h: No) =>
    No.rec ((_: No) => Acc Tree treeRel y) h)
}

fun downTree(t: Tree, h: No): Nat
  decreases (t)
  using (treeRel, treeWf)
  decreasing_by { exact h } :=
  Tree.rec ((_: Tree) => Nat) zero
    ((k: Tree) => (ih: Nat) => succ (downTree k h)) t

fun stepLoop(n: Nat): Nat
  decreases (n)
  using (ltRel, natWf) := Nat.rec
    ((_: Nat) => Nat)
    zero
    ((k: Nat) => (ih: Nat) => stepLoop k)
    n

fun byOk(c: Color, h: No): Nat
  decreases (c)
  using (colorRel, colorWf)
  decreasing_by { exact h } := match c {
    case red => by { exact zero }
    case blue => byOk red h
    case green => by { exact zero }
  }

fun down(n: Nat): Nat decreases (n) := match n {
  case zero => zero
  case succ n_ => down n_
}
fun sumAdd(m: Nat, n: Nat): Nat decreases (m + n) := match m {
  case zero => n
  case succ m_ => succ (sumAdd m_ n)
}
fun ack(m: Nat, n: Nat): Nat decreases (m, n) := match m {
  case zero => succ n
  case succ m_ => match n {
    case zero => ack m_ (succ zero)
    case succ n_ => ack m_ (ack m n_)
  }
}
fun holdB(a: Nat, b: Nat): Nat decreases (b, a) := match a {
  case zero => match b {
    case zero => zero
    case succ b_ => holdB a b_
  }
  case succ a_ => holdB a_ b
}

data D: Nat -> Type {
  dk: (k: Nat) -> D k;
}

fun g(n: Nat, m: Nat, b: D n): Nat
  decreases (n, m)
  using (ltRel, natWf), (ltRel, natWf)
  decreasing_by { call_1 => exact ltSucc m_ } := match b {
    case dk k => match m {
      case zero => zero
      case succ m_ => g k m_ (dk k)
    }
  }

fun h(n: Nat, m: Nat, b: D n): Nat
  decreases (n, m)
  using (ltRel, natWf), (ltRel, natWf)
  decreasing_by {
    call_1 => exact ltSucc m_
    | call_2 => exact ltSucc m_
  } := match b {
    case dk k => match k {
      case zero => match m {
        case zero => zero
        case succ m_ => h zero m_ (dk zero)
      }
      case succ k_ => match m {
        case zero => zero
        case succ m_ => h (succ k_) m_ (dk (succ k_))
      }
    }
  }

fun downSub(n: Nat): Nat
  decreases (n)
  using (ltRel, natWf) := match n {
    case zero => zero
    case succ m_ => Nat.rec ((_: Nat) => Nat) zero
      ((k: Nat) => (ih: Nat) => downSub k) m_
  }

val one: Nat := succ zero
val two: Nat := succ one
val three: Nat := succ two
val four: Nat := succ three
val five: Nat := succ four
val grow_one: Eq (Box one) (grow one (bs zero bz)) (bs zero bz) :=
  refl (bs zero bz)
val subGen_five: Eq Nat (subGen five) four := refl four
val stepLoop_two: Eq Nat (stepLoop two) zero := refl zero
val zeroN: Nat := zero
val g_value: Eq Nat (g two one (dk two)) zeroN := refl zeroN
val h_value: Eq Nat (h two one (dk two)) zeroN := refl zeroN
val downSub_value: Eq Nat (downSub two) zeroN := refl zeroN
''';

void main() {
  late TopEnv env;

  setUpAll(() {
    env = _elabSource(_source);
  });

  test('an indexed dependent match lowers to Box.rec with equations', () {
    final grow = env.bindings.firstWhere((b) => b.name == 'grow');
    expect(grow.terminationEncoding, 'well-founded');
    expect(grow.recDecreasingArg, isNull);
    expect(grow.recArity, isNull);
    expect(_termHead(grow.term), const TTop('Acc.rect'));
    final text = grow.term.toString();
    expect(text, contains('TTop(Box.rec)'));
    expect(text, contains('TTop(Eq.rec'));
    expect(env.bindings.any((b) => b.name == 'grow_one'), isTrue);
    expect(
      quote(
        0,
        eval(
          _apply('grow', [
            _nat(1),
            const TConstr('Box', 'bs', [
              TConstr('Nat', 'zero', []),
              TConstr('Box', 'bz', []),
            ]),
          ]),
          env.toCtx().env,
        ),
      ),
      const TConstr('Box', 'bs', [
        TConstr('Nat', 'zero', []),
        TConstr('Box', 'bz', []),
      ]),
    );
  });

  test('a nested sub-measure match composes equations and computes', () {
    final subGen = env.bindings.firstWhere((b) => b.name == 'subGen');
    expect(subGen.terminationEncoding, 'well-founded');
    expect(subGen.recDecreasingArg, isNull);
    expect(_termHead(subGen.term), const TTop('Acc.rect'));
    final text = subGen.term.toString();
    expect(text, contains('TTop(Nat.rec)'));
    expect(text, contains('TTop(subStepLt)'));
    expect(text, contains('TTop(Eq.rec'));
    expect(env.bindings.any((b) => b.name == 'subGen_five'), isTrue);
    expect(
      quote(0, eval(_apply('subGen', [_nat(5)]), env.toCtx().env)),
      _nat(4),
    );
  });

  test('explicit recursors lower on Nat and a custom data type', () {
    final stepLoop = env.bindings.firstWhere((b) => b.name == 'stepLoop');
    expect(stepLoop.terminationEncoding, 'well-founded');
    expect(stepLoop.recDecreasingArg, isNull);
    expect(_termHead(stepLoop.term), const TTop('Acc.rect'));
    expect(stepLoop.term.toString(), contains('TTop(Nat.rec)'));

    final downTree = env.bindings.firstWhere((b) => b.name == 'downTree');
    expect(downTree.terminationEncoding, 'well-founded');
    expect(downTree.recDecreasingArg, isNull);
    expect(_termHead(downTree.term), const TTop('Acc.rect'));
    expect(downTree.term.toString(), contains('TTop(Tree.rec)'));
  });

  test('an induction-hypothesis binder is not a strict subterm', () {
    const src = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun ihCall(n: Nat): Nat
  decreases (n)
  using (ltRel, natWf) :=
  Nat.rec ((_: Nat) => Nat) zero
    ((k: Nat) => (ih: Nat) => ihCall ih) n
''';
    expect(
      () => _elabSource(src),
      throwsA(
        isA<DecreasesProofFailed>()
            .having((e) => e.obligation, 'obligation', contains('Lt ih n'))
            .having((e) => e.binders, 'binders', equals(['ih', 'k', 'n'])),
      ),
    );
  });

  test('calls in a recursor motive or return type are rejected', () {
    const motiveSrc = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun motiveCall(n: Nat): Nat
  decreases (n)
  using (ltRel, natWf) :=
  Nat.rec ((k: Nat) => Eq Nat (motiveCall k) (motiveCall k) -> Nat)
    ((h: Eq Nat (motiveCall zero) (motiveCall zero)) => zero)
    ((k: Nat) => (ih: Eq Nat (motiveCall k) (motiveCall k) -> Nat) =>
      (h: Eq Nat (motiveCall (succ k)) (motiveCall (succ k))) => zero)
    n (refl (motiveCall n))
''';
    expect(
      () => _elabSource(motiveSrc),
      throwsA(
        isA<DecreasesUnsupportedMeasure>().having(
          (e) => e.reason,
          'reason',
          contains('recursor motive'),
        ),
      ),
    );
    const returnSrc = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
data Box: Nat -> Type {
  bz: Box zero;
  bs: (n: Nat) -> Box n -> Box (succ n);
}
fun returnCall(n: Nat): Box (returnCall n)
  decreases (n)
  using (ltRel, natWf) := bz
''';
    expect(
      () => _elabSource(returnSrc),
      throwsA(
        isA<DecreasesUnsupportedMeasure>().having(
          (e) => e.reason,
          'reason',
          contains('return type'),
        ),
      ),
    );
  });

  test('a wildcard arm expands from the data declaration', () {
    final wild = env.bindings.firstWhere((b) => b.name == 'wild');
    expect(wild.terminationEncoding, 'well-founded');
    expect(wild.recDecreasingArg, isNull);
    expect(_termHead(wild.term), const TTop('Acc.rect'));
    final text = wild.term.toString();
    expect(text, contains('TTop(Color.rec)'));
    expect(text, isNot(contains('TMatch')));
  });

  test('a multi-component indexed match transports earlier equalities', () {
    final g = env.bindings.firstWhere((b) => b.name == 'g');
    expect(g.terminationEncoding, 'well-founded');
    expect(g.recDecreasingArg, isNull);
    expect(g.recArity, isNull);
    expect(_termHead(g.term), const TTop('Acc.rect'));
    final text = g.term.toString();
    expect(text, contains('TTop(D.rec)'));
    expect(text, contains('TTop(Eq.rec'));
    expect(env.bindings.any((b) => b.name == 'g_value'), isTrue);
  });

  test('nested branch equations compose earlier equality transport', () {
    final h = env.bindings.firstWhere((b) => b.name == 'h');
    expect(h.terminationEncoding, 'well-founded');
    expect(h.recDecreasingArg, isNull);
    expect(h.recArity, isNull);
    expect(_termHead(h.term), const TTop('Acc.rect'));
    final text = h.term.toString();
    expect(text, contains('TTop(D.rec)'));
    expect(text, contains('TTop(Nat.rec)'));
    expect(text, contains('TTop(Eq.rec'));
    expect(env.bindings.any((b) => b.name == 'h_value'), isTrue);
  });

  test('a recursor on a tracked sub-measure lowers and computes', () {
    final downSub = env.bindings.firstWhere((b) => b.name == 'downSub');
    expect(downSub.terminationEncoding, 'well-founded');
    expect(downSub.recDecreasingArg, isNull);
    expect(downSub.recArity, isNull);
    expect(_termHead(downSub.term), const TTop('Acc.rect'));
    final text = downSub.term.toString();
    expect(text, contains('TTop(Nat.rec)'));
    expect(text, contains('TTop(Eq.rec'));
    expect(env.bindings.any((b) => b.name == 'downSub_value'), isTrue);
    expect(
      quote(0, eval(_apply('downSub', [_nat(2)]), env.toCtx().env)),
      _nat(0),
    );
  });

  test('an IH-using recursor with a constructor-binder call is rejected', () {
    const src = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun downIh(n: Nat): Nat
  decreases (n)
  using (ltRel, natWf) :=
  Nat.rec ((_: Nat) => Nat) zero
    ((k: Nat) => (ih: Nat) => plus (downIh k) ih) n
''';
    expect(
      () => _elabSource(src),
      throwsA(
        isA<DecreasesUnsupportedMeasure>()
            .having((e) => e.reason, 'reason', contains('induction hypothesis'))
            .having((e) => e.reason, 'reason', contains('constructor binder')),
      ),
    );
  });

  test('an IH-using recursor without constructor recursion is preserved', () {
    const src = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun usesIh(n: Nat): Nat
  decreases (n)
  using (ltRel, natWf) := match n {
    case zero => zero
    case succ n_ => plus (usesIh n_)
      (Nat.rec ((_: Nat) => Nat) zero
        ((k: Nat) => (ih: Nat) => succ ih) n_)
  }
val two: Nat := succ (succ zero)
val usesIh_two: Eq Nat (usesIh two) (succ zero) := refl (succ zero)
''';
    final env = _elabSource(src);
    final usesIh = env.bindings.firstWhere((b) => b.name == 'usesIh');
    expect(usesIh.terminationEncoding, 'well-founded');
    expect(usesIh.recDecreasingArg, isNull);
    expect(env.bindings.any((b) => b.name == 'usesIh_two'), isTrue);
  });

  test('a transparent non-recursive body by block is preserved', () {
    final byOk = env.bindings.firstWhere((b) => b.name == 'byOk');
    expect(byOk.terminationEncoding, 'well-founded');
    expect(byOk.recDecreasingArg, isNull);
    expect(_termHead(byOk.term), const TTop('Acc.rect'));
  });

  test('recursive body by blocks are rejected', () {
    const recursiveSrc = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun byRec(m: Nat): Nat
  decreases (m)
  using (ltRel, natWf)
  decreasing_by { exact ltSucc m_ } :=
  plus (byRec m_) (by { exact byRec m_ })
''';
    expect(
      () => _elabSource(recursiveSrc),
      throwsA(isA<RecursionInTacticBlock>()),
    );
  });

  test('clean auto in a measured body by block is accepted', () {
    const cleanSrc = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun byOpaque(m: Nat): Nat
  decreases (m)
  using (ltRel, natWf)
  decreasing_by { exact ltSucc m_ } := match m {
    case zero => by { auto }
    case succ m_ => byOpaque m_
  }
val byOpaque_two: Eq Nat (byOpaque (succ zero)) zero := refl zero
''';
    final cleanEnv = _elabSource(cleanSrc);
    final byOpaque = cleanEnv.bindings.firstWhere((b) => b.name == 'byOpaque');
    expect(byOpaque.terminationEncoding, 'well-founded');
    expect(byOpaque.recDecreasingArg, isNull);
  });

  test('no measured fun binding remains guarded', () {
    const measured = <String>{
      'wild',
      'grow',
      'subGen',
      'downTree',
      'stepLoop',
      'byOk',
      'down',
      'sumAdd',
      'ack',
      'holdB',
      'g',
      'h',
      'downSub',
    };
    for (final name in measured) {
      final binding = env.bindings.firstWhere((b) => b.name == name);
      expect(binding.terminationEncoding, isNotNull, reason: name);
      expect(binding.recDecreasingArg, isNull, reason: name);
      expect(binding.recArity, isNull, reason: name);
    }
  });
}
