/// General typed well-founded encoding: non-Nat carriers, per-component
/// relations, lexicographic products, named call-site arms, dependent
/// returns, dependent parameter telescopes, and parameterized relations.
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

const String _source = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/bool.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"

data No: Prop {}
data Color: Type { red: Color; blue: Color; }

fun colorRel(a: Color, b: Color): Prop := No
fun colorWf(x: Color): Acc Color colorRel x := match x {
  case red => accIntro red ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
  case blue => accIntro blue ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
}

fun downColor(c: Color, h: No): Color
  decreases (c)
  using (colorRel, colorWf)
  decreasing_by { exact h } := match c {
    case red => red
    case blue => downColor red h
  }

fun mix(c: Color, n: Nat): Nat
  decreases (c, n)
  using (colorRel, colorWf), (ltRel, natWf) := match n {
    case zero => zero
    case succ n_ => mix c n_
  }

fun two(c: Color, h: No): Color
  decreases (c)
  using (colorRel, colorWf)
  decreasing_by {
    call_1 => exact h
    | call_2 => exact h
  } := match c {
    case red => two blue h
    case blue => two red h
  }

data MyVec[A: Type]: Nat -> Type {
  mynil: MyVec A zero;
  mycons: (n: Nat) -> A -> MyVec A n -> MyVec A (succ n);
}

fun replicate(n: Nat): MyVec Bool n
  decreases (n)
  using (ltRel, natWf)
  decreasing_by { exact ltSucc n_ } := match n {
    case zero => mynil
    case succ n_ => mycons n_ true_ (replicate n_)
  }

data BoxS: Nat -> Type {
  bz: BoxS zero;
  bs: (n: Nat) -> BoxS n -> BoxS (succ n);
}

fun grow(n: Nat): BoxS n
  decreases (n)
  using (ltRel, natWf)
  decreasing_by { exact ltSucc n_ } := match n {
    case zero => bz
    case succ n_ => bs n_ (grow n_)
  }

fun depTel(n: Nat, p: Eq Nat n n): Nat
  decreases (n)
  using (ltRel, natWf)
  decreasing_by { exact ltSucc n_ } := match n {
    case zero => zero
    case succ n_ => depTel n_ refl
  }

data BoolT: Type { tt: BoolT; ff: BoolT; }

fun polyRel[A: Type](a: BoolT, b: BoolT): Prop := No
fun polyWf[A: Type](x: BoolT): Acc BoolT (polyRel[A]) x := match x {
  case tt => accIntro tt ((y: BoolT) => (h: No) =>
    No.rec ((_: No) => Acc BoolT (polyRel[A]) y) h)
  case ff => accIntro ff ((y: BoolT) => (h: No) =>
    No.rec ((_: No) => Acc BoolT (polyRel[A]) y) h)
}

fun poly[A: Type](x: BoolT, h: No): BoolT
  decreases (x)
  using (polyRel[A], polyWf[A])
  decreasing_by { exact h } := match x {
    case tt => poly[A] ff h
    case ff => ff
  }

fun lvlRel.{u}(a: BoolT, b: BoolT): Prop := No
fun lvlWf.{u}(x: BoolT): Acc BoolT (lvlRel.{u}) x := match x {
  case tt => accIntro tt ((y: BoolT) => (h: No) =>
    No.rec ((_: No) => Acc BoolT (lvlRel.{u}) y) h)
  case ff => accIntro ff ((y: BoolT) => (h: No) =>
    No.rec ((_: No) => Acc BoolT (lvlRel.{u}) y) h)
}

fun lvl.{u}[A: Type (u)](x: BoolT, h: No): BoolT
  decreases (x)
  using (lvlRel.{u}, lvlWf.{u})
  decreasing_by { exact h } := match x {
    case tt => lvl.{u}[A] ff h
    case ff => ff
  }

fun shadow(m: Nat, n: Nat, h: No): Nat
  decreases (m)
  using ((m: Nat) => (y: Nat) => No,
    (x: Nat) => accIntro x ((y: Nat) => (h: No) =>
      No.rec ((_: No) => Acc Nat ((m: Nat) => (y: Nat) => No) y) h))
  decreasing_by { exact h } := match m {
    case zero => zero
    case succ m_ => shadow m_ n h
  }

val zeroN: Nat := zero
val oneN: Nat := succ zeroN
val twoN: Nat := succ oneN
val mix_two: Eq Nat (mix blue twoN) zeroN := refl zeroN
val rep_two: Eq (MyVec Bool twoN) (replicate twoN)
    (mycons oneN true_ (mycons zeroN true_ mynil)) :=
  refl (mycons oneN true_ (mycons zeroN true_ mynil))
val grow_two: Eq (BoxS twoN) (grow twoN) (bs oneN (bs zeroN bz)) :=
  refl (bs oneN (bs zeroN bz))
val depTel_two: Eq Nat (depTel twoN refl) zeroN := refl zeroN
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

void main() {
  late TopEnv env;

  setUpAll(() {
    env = _elabSource(_source);
  });

  test('a non-Nat carrier with using encodes as well-founded', () {
    final down = env.bindings.firstWhere((b) => b.name == 'downColor');
    expect(down.terminationEncoding, 'well-founded');
    expect(down.recDecreasingArg, isNull);
    expect(down.recArity, isNull);
    expect(_termHead(down.term), const TTop('Acc.rect'));
    final text = down.term.toString();
    expect(text, contains('TTop(colorRel)'));
    expect(text, contains('TTop(colorWf)'));
    expect(text, contains('TTop(Eq.rec'));
  });

  test('a mixed-carrier lex product uses per-component pairs and computes', () {
    final mix = env.bindings.firstWhere((b) => b.name == 'mix');
    expect(mix.terminationEncoding, 'well-founded');
    expect(mix.recDecreasingArg, isNull);
    expect(mix.recArity, isNull);
    expect(_termHead(mix.term), const TTop('Acc.rect'));
    expect(
      quote(
        0,
        eval(
          _apply('mix', [const TConstr('Color', 'blue', []), _nat(2)]),
          env.toCtx().env,
        ),
      ),
      _nat(0),
    );
  });

  test('multiple call sites select named arms under a general relation', () {
    final two = env.bindings.firstWhere((b) => b.name == 'two');
    expect(two.terminationEncoding, 'well-founded');
    expect(two.recDecreasingArg, isNull);
    expect(two.recArity, isNull);
  });

  test('a dependent return type is preserved and computes', () {
    for (final name in ['replicate', 'grow']) {
      final binding = env.bindings.firstWhere((b) => b.name == name);
      expect(binding.terminationEncoding, 'well-founded', reason: name);
      expect(binding.recDecreasingArg, isNull, reason: name);
      expect(_termHead(binding.term), const TTop('Acc.rect'), reason: name);
      expect(binding.term.toString(), contains('TTop('), reason: name);
    }
    final replicate = env.bindings.firstWhere((b) => b.name == 'replicate');
    expect(replicate.term.toString(), contains('MyVec'));
    final grow = env.bindings.firstWhere((b) => b.name == 'grow');
    expect(grow.term.toString(), contains('BoxS'));
    expect(env.bindings.any((b) => b.name == 'grow_two'), isTrue);
  });

  test('a dependent parameter telescope checks and computes', () {
    final depTel = env.bindings.firstWhere((b) => b.name == 'depTel');
    expect(depTel.terminationEncoding, 'well-founded');
    expect(depTel.recDecreasingArg, isNull);
    expect(env.bindings.any((b) => b.name == 'depTel_two'), isTrue);
  });

  test('type- and level-parameterized relations encode with explicit args', () {
    for (final name in ['poly', 'lvl', 'shadow']) {
      final binding = env.bindings.firstWhere((b) => b.name == name);
      expect(binding.terminationEncoding, 'well-founded', reason: name);
      expect(binding.recDecreasingArg, isNull, reason: name);
      expect(binding.recArity, isNull, reason: name);
      expect(_termHead(binding.term), const TTop('Acc.rect'), reason: name);
    }
  });

  test('a missing general-relation obligation names call_1 and binders', () {
    const bad = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
data No: Prop {}
data Color: Type { red: Color; blue: Color; }
fun colorRel(a: Color, b: Color): Prop := No
fun colorWf(x: Color): Acc Color colorRel x := match x {
  case red => accIntro red ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
  case blue => accIntro blue ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
}
fun downColor(c: Color, h: No): Color
  decreases (c)
  using (colorRel, colorWf) := match c {
    case red => red
    case blue => downColor red h
  }
''';
    expect(
      () => _elabSource(bad),
      throwsA(
        isA<DecreasesProofFailed>()
            .having((e) => e.obligation, 'obligation', contains('call_1:'))
            .having(
              (e) => e.obligation,
              'obligation',
              contains('colorRel red blue'),
            )
            .having((e) => e.binders, 'binders', containsAll(['c', 'h'])),
      ),
    );
  });

  test(
    'named general-relation arms validate wrong, missing, and extra labels',
    () {
      const base = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
data No: Prop {}
data Color: Type { red: Color; blue: Color; }
fun colorRel(a: Color, b: Color): Prop := No
fun colorWf(x: Color): Acc Color colorRel x := match x {
  case red => accIntro red ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
  case blue => accIntro blue ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
}
''';
      const body = '''
fun two(c: Color, h: No): Color
  decreases (c)
  using (colorRel, colorWf)
  decreasing_by { ARMS } := match c {
    case red => two blue h
    case blue => two red h
  }
''';
      expect(
        () => _elabSource(
          base +
              body.replaceFirst(
                'ARMS',
                'call_1 => exact h | call_2 => exact zero',
              ),
        ),
        throwsA(
          isA<DecreasesProofFailed>()
              .having((e) => e.obligation, 'obligation', contains('call_2:'))
              .having(
                (e) => e.obligation,
                'obligation',
                contains('colorRel red blue'),
              )
              .having((e) => e.binders, 'binders', containsAll(['c', 'h'])),
        ),
      );
      expect(
        () =>
            _elabSource(base + body.replaceFirst('ARMS', 'call_1 => exact h')),
        throwsA(
          isA<DecreasesBadParams>().having(
            (e) => e.reason,
            'reason',
            contains('missing an arm for call_2'),
          ),
        ),
      );
      expect(
        () => _elabSource(
          base +
              body.replaceFirst(
                'ARMS',
                'call_1 => exact h | call_2 => exact h | call_3 => exact h',
              ),
        ),
        throwsA(
          isA<DecreasesBadParams>().having(
            (e) => e.reason,
            'reason',
            contains('does not match a recursive call site'),
          ),
        ),
      );
    },
  );

  test('Prop-sorted result with using is rejected with a named diagnostic', () {
    const src = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
data No: Prop {}
fun rel(a: Nat, b: Nat): Prop := No
fun wf(x: Nat): Acc Nat rel x :=
  accIntro x ((y: Nat) => (h: No) =>
    No.rec ((_: No) => Acc Nat rel y) h)
fun propDown(n: Nat, h: No): Eq Nat zero zero
  decreases (n)
  using (rel, wf)
  decreasing_by { exact h } := match n {
    case zero => refl zero
    case succ n_ => propDown n_ h
  }
''';
    expect(() => _elabSource(src), throwsA(isA<DecreasesUnsupportedMeasure>()));
  });
  test('binder-bearing measure substitution avoids capture', () {
    const captured = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun f(z: Nat, y: Nat, h: Lt (succ zero) y, k: Lt (succ zero) (succ z)): Nat
  decreases (((z: Nat) => plus z y) zero)
  decreasing_by { exact h } := f z (succ z) k k
''';
    expect(
      () => _elabSource(captured),
      throwsA(
        isA<DecreasesProofFailed>()
            .having((e) => e.obligation, 'obligation', contains('plus z y'))
            .having(
              (e) => e.obligation,
              'obligation',
              isNot(contains('plus z (succ z)')),
            )
            .having(
              (e) => e.obligation,
              'obligation',
              isNot(contains('SExpr(')),
            )
            .having(
              (e) => e.obligation,
              'obligation',
              isNot(contains('DoxaSpan(')),
            )
            .having(
              (e) => e.binders,
              'binders',
              containsAll(['h', 'k', 'y', 'z']),
            ),
      ),
    );

    const succeeds = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun f(z: Nat, y: Nat, h: (w: Nat) -> Lt (succ z) w,
    k: Lt (succ zero) (succ z)): Nat
  decreases (((z: Nat) => plus z y) zero)
  decreasing_by { exact h y } := f z (succ z) h k
''';
    final env = _elabSource(succeeds);
    final f = env.bindings.firstWhere((b) => b.name == 'f');
    expect(f.terminationEncoding, 'well-founded');
    expect(f.recDecreasingArg, isNull);
  });

  test('a level-parameterized relation obligation renders readable syntax', () {
    const src = '''
data No: Prop {}
data BoolT: Type { tt: BoolT; ff: BoolT; }
fun lrel.{u}(a: BoolT, b: BoolT): Prop := No
fun lwf.{u}(x: BoolT): Acc BoolT (lrel.{u}) x := match x {
  case tt => accIntro tt ((y: BoolT) => (h: No) =>
    No.rec ((_: No) => Acc BoolT (lrel.{u}) y) h)
  case ff => accIntro ff ((y: BoolT) => (h: No) =>
    No.rec ((_: No) => Acc BoolT (lrel.{u}) y) h)
}
fun lvl.{u}[A: Type (u)](x: BoolT, h: No): BoolT
  decreases (x)
  using (lrel.{u}, lwf.{u})
  decreasing_by { exact ((n: No) => n) } := match x {
    case tt => lvl.{u}[A] ff h
    case ff => ff
  }
''';
    expect(
      () => _elabSource(src),
      throwsA(
        isA<DecreasesProofFailed>()
            .having(
              (e) => e.obligation,
              'obligation',
              contains('lrel.{u} ff tt'),
            )
            .having(
              (e) => e.obligation,
              'obligation',
              isNot(contains('SExpr(')),
            )
            .having(
              (e) => e.obligation,
              'obligation',
              isNot(contains('DoxaSpan(')),
            ),
      ),
    );
  });

  test('an unsupported carrier term form is rejected with a named error', () {
    const src = '''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
data No: Prop {}
data BoxRec: Type 1 { T: Type; elem: T; }
opaque val packed: BoxRec := BoxRec.mk Nat zero
fun recRel(a: packed.T, b: packed.T): Prop := No
fun recWf(x: packed.T): Acc (packed.T) (recRel) x :=
  accIntro x ((y: packed.T) => (h: No) =>
    No.rec ((_: No) => Acc (packed.T) (recRel) y) h)
fun f(z: Nat, h: No): Nat
  decreases (packed.elem)
  using (recRel, recWf)
  decreasing_by { exact h } := f z h
''';
    expect(
      () => _elabSource(src),
      throwsA(
        isA<DecreasesUnsupportedMeasure>()
            .having(
              (e) => e.reason,
              'reason',
              contains('carrier type of measure component 1'),
            )
            .having((e) => e.reason, 'reason', contains('projection')),
      ),
    );
  });
  test('nested recursive call labels follow source order', () {
    const header = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
''';
    const arms = '''
  decreasing_by {
    call_1 => exact ltSucc (succ m__)
    | call_2 => exact ltTrans m__ (succ m__) (succ (succ m__)) (ltSucc m__) (ltSucc (succ m__))
  }''';
    const vals = '''
val zN: Nat := zero
val oneN: Nat := succ zN
val twoN: Nat := succ oneN
val threeN: Nat := succ twoN
val fiveN: Nat := succ (succ threeN)
val f_three_five: Eq Nat (f threeN fiveN) fiveN := refl fiveN
val f_five_three: Eq Nat (f fiveN threeN) threeN := refl threeN
''';
    String nestedSource({required bool using, required String armText}) => '''
${header}fun f(m: Nat, x: Nat): Nat
  decreases (m)
${using ? '  using (ltRel, natWf)\n' : ''}$armText := match m {
    case zero => x
    case succ m_ => match m_ {
      case zero => x
      case succ m__ => f m_ (f m__ x)
    }
  }
$vals''';

    final general = _elabSource(nestedSource(using: true, armText: arms));
    final f = general.bindings.firstWhere((b) => b.name == 'f');
    expect(f.terminationEncoding, 'well-founded');
    expect(f.recDecreasingArg, isNull);
    expect(general.bindings.any((b) => b.name == 'f_three_five'), isTrue);

    final single = _elabSource(nestedSource(using: false, armText: arms));
    final singleF = single.bindings.firstWhere((b) => b.name == 'f');
    expect(singleF.terminationEncoding, 'acc-rect');
    expect(single.bindings.any((b) => b.name == 'f_three_five'), isTrue);

    const wrongOuter =
        '\n  decreasing_by {\n'
        '    call_1 => exact ltSucc zero\n'
        '    | call_2 => exact ltTrans m__ (succ m__) (succ (succ m__)) '
        '(ltSucc m__) (ltSucc (succ m__))\n'
        '  }';
    expect(
      () => _elabSource(nestedSource(using: true, armText: wrongOuter)),
      throwsA(
        isA<DecreasesProofFailed>()
            .having(
              (e) => e.obligation,
              'obligation',
              contains('call_1: Lt (succ m__) (succ (succ m__))'),
            )
            .having(
              (e) => e.obligation,
              'obligation',
              isNot(contains('call_2:')),
            ),
      ),
    );
    const wrongInner =
        '\n  decreasing_by {\n'
        '    call_1 => exact ltSucc (succ m__)\n'
        '    | call_2 => exact ltSucc zero\n'
        '  }';
    expect(
      () => _elabSource(nestedSource(using: true, armText: wrongInner)),
      throwsA(
        isA<DecreasesProofFailed>()
            .having(
              (e) => e.obligation,
              'obligation',
              contains('call_2: Lt m__ (succ (succ m__))'),
            )
            .having(
              (e) => e.obligation,
              'obligation',
              isNot(contains('call_1:')),
            ),
      ),
    );

    const shallow = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun g(m: Nat, x: Nat): Nat
  decreases (m)
  using (ltRel, natWf)''';
    const shallowSource = '''
$shallow$arms := match m {
    case zero => x
    case succ m_ => match m_ {
      case zero => x
      case succ m__ => plus (g m_ x) (g m__ x)
    }
  }
''';
    final shallowEnv = _elabSource(shallowSource);
    final g = shallowEnv.bindings.firstWhere((b) => b.name == 'g');
    expect(g.terminationEncoding, 'well-founded');
    expect(g.recDecreasingArg, isNull);
  });

  group('instance methods with a single measured component', () {
    test('impl binders and reduction survive the shared encoding', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass C[A: Type] {
  fun f(x: A, n: Nat): A;
}
impl [A: Type] C[List A] {
  fun f(xs: List A, n: Nat): List A
    decreases (n)
    using (ltRel, natWf)
    decreasing_by { exact ltSucc n_ } := match n {
    case zero => xs
    case succ n_ => C.f xs n_
  };
}
val r : Eq (List Nat)
    (C.f (cons zero nil) (succ zero)) (cons zero nil) :=
  refl (cons zero nil)
''');

      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'well-founded');
      expect(helper.recDecreasingArg, isNull);
      expect(helper.recArity, isNull);
      expect(helper.type, isA<TPi>());
      expect((helper.type as TPi).name, 'A');
      expect(helper.term, isA<TLam>());
      expect((helper.term as TLam).name, 'A');
      expect(env.bindings.any((binding) => binding.name == 'r'), isTrue);
    });

    test(
      'recorded resolution distinguishes the method from a top-level name',
      () {
        final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun f(x: Nat): Nat := x
typeclass C[A: Type] {
  fun f(x: A, n: Nat): A;
}
impl C[Nat] {
  fun f(x: Nat, n: Nat): Nat
    decreases (n)
    using (ltRel, natWf)
    decreasing_by { exact ltSucc (f n_) } := match n {
    case zero => x
    case succ n_ => C.f (f x) n_
  };
}
val r : Eq Nat (C.f zero (succ zero)) zero := refl zero
''');

        final helper = env.bindings.firstWhere(
          (binding) => binding.instanceHelperMethod == 'f',
        );
        expect(helper.terminationEncoding, 'well-founded');
        expect(env.bindings.any((binding) => binding.name == 'r'), isTrue);
      },
    );

    test('a local dictionary occurrence stays non-recursive', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/list.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass C[A: Type, B: Type] {
  fun f(x: A, y: B, n: Nat): Nat;
}
impl C[Nat, Nat] {
  fun f(x: Nat, y: Nat, n: Nat): Nat := zero;
}
impl [A: Type, B: C[B]] C[List A, B] {
  fun f(xs: List A, y: B, n: Nat): Nat
    decreases (n)
    using (ltRel, natWf)
    decreasing_by { exact ltSucc n_ } := match n {
    case zero => f y y zero
    case succ n_ => C.f xs y n_
  };
}
''');
      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'well-founded');
    });

    test('an earlier method occurrence stays non-recursive', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass C[A: Type] {
  fun f(x: A, n: Nat): Nat;
  fun g(x: A, n: Nat): Nat;
}
impl C[Nat] {
  fun f(x: Nat, n: Nat): Nat := zero;
  fun g(x: Nat, n: Nat): Nat
    decreases (n)
    using (ltRel, natWf)
    decreasing_by { exact ltSucc n_ } := match n {
    case zero => f x zero
    case succ n_ => C.g x n_
  };
}
''');
      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'g',
      );
      expect(helper.terminationEncoding, 'well-founded');
    });

    test('a parent method occurrence stays non-recursive', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass P[A: Type] {
  fun m(x: A, n: Nat): Nat;
}
typeclass C[A: Type]: P[A] {
  fun f(x: A, n: Nat): Nat;
  fun m(x: A, n: Nat): Nat;
}
impl P[Nat] {
  fun m(x: Nat, n: Nat): Nat := succ zero;
}
impl C[Nat] {
  fun f(x: Nat, n: Nat): Nat
    decreases (n)
    using (ltRel, natWf)
    decreasing_by { exact ltSucc n_ } := match n {
    case zero => m x zero
    case succ n_ => C.f x n_
  };
  fun m(x: Nat, n: Nat): Nat := zero;
}
''');
      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'well-founded');
    });

    test('another instance method occurrence stays non-recursive', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass C[A: Type] {
  fun f(x: A, n: Nat): Nat;
}
typeclass D[A: Type] {
  fun f(x: A, n: Nat): Nat;
}
impl D[Nat] {
  fun f(x: Nat, n: Nat): Nat := zero;
}
impl C[Nat] {
  fun f(x: Nat, n: Nat): Nat
    decreases (n)
    using (ltRel, natWf)
    decreasing_by { exact ltSucc n_ } := match n {
    case zero => D.f x zero
    case succ n_ => C.f x n_
  };
}
''');
      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'well-founded');
    });

    test('instance type and dictionary binders reach clauses and helper '
        'telescopes', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
data No: Prop {}
fun rel[A: Type](x: Nat, y: Nat): Prop := No
typeclass D[A: Type] {
  fun wf(x: Nat): Acc Nat (rel[A]) x;
}
typeclass C[A: Type] {
  fun f(x: A, n: Nat, h: No): A;
}
impl [B: D] C[B] {
  fun f(x: B, n: Nat, h: No): B
    decreases (n)
    using (rel[B], ((x: Nat) => wf x))
    decreasing_by { exact h } := match n {
    case zero => x
    case succ n_ => C.f x n_ h
  };
}
''');
      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'well-founded');
      expect(helper.type, isA<TPi>());
      final typePi = helper.type as TPi;
      expect(typePi.name, 'B');
      expect(typePi.codomain, isA<TPi>());
      expect((typePi.codomain as TPi).name, startsWith('inst_B_'));
      expect(helper.term, isA<TLam>());
      final termLam = helper.term as TLam;
      expect(termLam.name, 'B');
      expect(termLam.body, isA<TLam>());
      expect((termLam.body as TLam).name, startsWith('inst_B_'));
    });

    test('instance result sorts and carrier projections keep named '
        'diagnostics', () {
      expect(
        () => _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
data No: Prop {}
fun rel(a: Nat, b: Nat): Prop := No
fun wf(x: Nat): Acc Nat rel x :=
  accIntro x ((y: Nat) => (h: No) =>
    No.rec ((_: No) => Acc Nat rel y) h)
typeclass C[A: Type] {
  fun f(x: A, n: Nat, h: No): Eq Nat zero zero;
}
impl C[Nat] {
  fun f(x: Nat, n: Nat, h: No): Eq Nat zero zero
    decreases (n)
    using (rel, wf)
    decreasing_by { exact h } := match n {
    case zero => refl zero
    case succ n_ => C.f x n_ h
  };
}
'''),
        throwsA(
          isA<DecreasesUnsupportedMeasure>().having(
            (e) => e.reason,
            'reason',
            contains('result types that fit the Type 0'),
          ),
        ),
      );
      expect(
        () => _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
data No: Prop {}
data BoxRec: Type 1 { T: Type; elem: T; }
opaque val packed: BoxRec := BoxRec.mk Nat zero
fun recRel(a: packed.T, b: packed.T): Prop := No
fun recWf(x: packed.T): Acc (packed.T) (recRel) x :=
  accIntro x ((y: packed.T) => (h: No) =>
    No.rec ((_: No) => Acc (packed.T) (recRel) y) h)
typeclass C[A: Type] {
  fun f(x: A, h: No): A;
}
impl C[Nat] {
  fun f(x: Nat, h: No): Nat
    decreases (packed.elem)
    using (recRel, recWf)
    decreasing_by { exact h } := C.f x h;
}
'''),
        throwsA(
          isA<DecreasesUnsupportedMeasure>().having(
            (e) => e.reason,
            'reason',
            contains('carrier term contains a projection'),
          ),
        ),
      );
    });

    test(
      'explicit single-component instance failures keep shared diagnostics',
      () {
        expect(
          () => _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass C[A: Type] {
  fun f(n: A): A;
}
impl C[Nat] {
  fun f(n: Nat): Nat
    decreases (n)
    decreasing_by { exact zero } := match n {
    case zero => zero
    case succ n_ => C.f n_
  };
}
'''),
          throwsA(
            isA<DecreasesProofFailed>().having(
              (e) => e.obligation,
              'obligation',
              contains('Lt n_ (succ n_)'),
            ),
          ),
        );
        expect(
          () => _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass C[A: Type] {
  fun f(x: A, n: Nat): Eq Nat zero zero;
}
impl C[Nat] {
  fun f(x: Nat, n: Nat): Eq Nat zero zero
    decreases (n) decreasing_by { exact ltSucc n_ } := match n {
    case zero => refl zero
    case succ n_ => C.f x n_
  };
}
'''),
          throwsA(
            isA<DecreasesUnsupportedMeasure>().having(
              (e) => e.reason,
              'reason',
              contains('result types that fit the Type 0'),
            ),
          ),
        );
      },
    );

    test('non-Nat carriers and labelled call arms use named obligations', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
data No: Prop {}
data Color: Type { red: Color; blue: Color; }
fun colorRel(a: Color, b: Color): Prop := No
fun colorWf(x: Color): Acc Color colorRel x := match x {
  case red => accIntro red ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
  case blue => accIntro blue ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
}
typeclass C[A: Type] {
  fun f(x: A, h: No): A;
}
impl C[Color] {
  fun f(c: Color, h: No): Color
    decreases (c)
    using (colorRel, colorWf)
    decreasing_by {
      call_1 => exact h
      | call_2 => exact h
    } := match c {
    case red => C.f blue h
    case blue => C.f red h
  };
}
''');

      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'well-founded');
      expect(helper.recDecreasingArg, isNull);
      expect(helper.recArity, isNull);
    });
  });

  group('instance tuple and lexicographic measures', () {
    test('a plain two-parameter tuple uses the lexicographic encoder', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass Lex[A: Type] {
  fun f(m: Nat, n: Nat): Nat;
}
impl Lex[Nat] {
  fun f(m: Nat, n: Nat): Nat decreases (m, n) := match m {
    case zero => match n {
      case zero => zero
      case succ n_ => Lex.f m n_
    }
    case succ m_ => Lex.f m_ n
  };
}
fun via[A: Lex](m: Nat, n: Nat): Nat := f m n
val r : Eq Nat (via Nat zero (succ zero)) zero := refl zero
''');

      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'lexicographic-tuple');
      expect(helper.recDecreasingArg, isNull);
      expect(helper.recArity, isNull);
      expect(env.bindings.any((binding) => binding.name == 'r'), isTrue);
    });

    test('reordered, later, and three-component tuples use the general '
        'lexicographic encoder', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass Reorder[A: Type] {
  fun f(x: A, n: Nat, m: Nat): A;
}
impl Reorder[Nat] {
  fun f(x: Nat, n: Nat, m: Nat): Nat decreases (n, m) := match m {
    case zero => x
    case succ m_ => Reorder.f x n m_
  };
}
val rr : Eq Nat (Reorder.f zero zero (succ zero)) zero := refl zero

typeclass Later[A: Type] {
  fun f(x: A, m: Nat, n: Nat): A;
}
impl Later[Nat] {
  fun f(x: Nat, m: Nat, n: Nat): Nat decreases (m, n) := match n {
    case zero => x
    case succ n_ => Later.f x m n_
  };
}
val rl : Eq Nat (Later.f zero zero (succ zero)) zero := refl zero

typeclass Three[A: Type] {
  fun f(x: A, m: Nat, n: Nat, p: Nat): A;
}
impl Three[Nat] {
  fun f(x: Nat, m: Nat, n: Nat, p: Nat): Nat decreases (m, n, p) := match m {
    case zero => match n {
      case zero => match p {
        case zero => x
        case succ p_ => Three.f x m n p_
      }
      case succ n_ => Three.f x m n_ p
    }
    case succ m_ => Three.f x m_ n p
  };
}
val rt1 : Eq Nat (Three.f zero zero zero (succ zero)) zero := refl zero
val rt2 : Eq Nat (Three.f zero zero (succ zero) zero) zero := refl zero
val rt3 : Eq Nat (Three.f zero (succ zero) zero zero) zero := refl zero
''');

      final helpers =
          env.bindings
              .where((binding) => binding.instanceHelperMethod == 'f')
              .toList();
      expect(helpers, hasLength(3));
      for (final helper in helpers) {
        expect(helper.terminationEncoding, 'well-founded');
        expect(helper.recDecreasingArg, isNull);
        expect(helper.recArity, isNull);
      }
      for (final name in ['rr', 'rl', 'rt1', 'rt2', 'rt3']) {
        expect(env.bindings.any((binding) => binding.name == name), isTrue);
      }
    });

    test('explicit mixed-carrier tuples reduce through the shared encoder', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
data No: Prop {}
data Color: Type { red: Color; blue: Color; }
fun colorRel(a: Color, b: Color): Prop := No
fun colorWf(x: Color): Acc Color colorRel x := match x {
  case red => accIntro red ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
  case blue => accIntro blue ((y: Color) => (h: No) =>
    No.rec ((_: No) => Acc Color colorRel y) h)
}
typeclass Mixed[A: Type] {
  fun f(c: Color, n: Nat): A;
}
impl Mixed[Color] {
  fun f(c: Color, n: Nat): Color
    decreases (c, n)
    using (colorRel, colorWf), (ltRel, natWf) := match n {
    case zero => c
    case succ n_ => Mixed.f c n_
  };
}
fun viaMixed[A: Mixed](c: Color, n: Nat): A := f c n
val r : Eq Color (viaMixed Color red (succ zero)) red := refl red
''');

      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'well-founded');
      expect(helper.recDecreasingArg, isNull);
      expect(helper.recArity, isNull);
      expect(env.bindings.any((binding) => binding.name == 'r'), isTrue);
    });

    test('named tuple arms cover first, middle, and last decreases', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass Named[A: Type] {
  fun f(x: A, m: Nat, n: Nat, p: Nat): A;
}
impl Named[Nat] {
  fun f(x: Nat, m: Nat, n: Nat, p: Nat): Nat
    decreases (m, n, p)
    decreasing_by {
      call_1 => exact ltSucc p_
      | call_2 => exact ltSucc n_
      | call_3 => exact ltSucc m_
    } := match m {
    case zero => match n {
      case zero => match p {
        case zero => x
        case succ p_ => Named.f x m n p_
      }
      case succ n_ => Named.f x m n_ p
    }
    case succ m_ => Named.f x m_ n p
  };
}
val r1 : Eq Nat (Named.f zero zero zero (succ zero)) zero := refl zero
val r2 : Eq Nat (Named.f zero zero (succ zero) zero) zero := refl zero
val r3 : Eq Nat (Named.f zero (succ zero) zero zero) zero := refl zero
''');

      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'well-founded');
      expect(helper.recDecreasingArg, isNull);
      expect(helper.recArity, isNull);
      for (final name in ['r1', 'r2', 'r3']) {
        expect(env.bindings.any((binding) => binding.name == name), isTrue);
      }
    });

    test('instance binders and fresh names reach tuple clauses', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
data No: Prop {}
fun rel[A: Type](x: Nat, y: Nat): Prop := No
typeclass D[A: Type] {
  fun wf(x: Nat): Acc Nat (rel[A]) x;
}
typeclass C[A: Type] {
  fun f(x: A, m: Nat, n: Nat, h: No): A;
}
impl [__wf_x: D] C[__wf_x] {
  fun f(x: __wf_x, m: Nat, n: Nat, h: No): __wf_x
    decreases (m, n)
    using (rel[__wf_x], ((x: Nat) => wf x)), (ltRel, natWf)
    decreasing_by { exact h } := match m {
    case zero => x
    case succ m_ => C.f x m_ n h
  };
}
''');

      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'well-founded');
      expect(helper.type, isA<TPi>());
      expect((helper.type as TPi).name, '__wf_x');
      expect((helper.type as TPi).codomain, isA<TPi>());
      expect(((helper.type as TPi).codomain as TPi).name, startsWith('inst_'));
      expect(helper.term, isA<TLam>());
      expect((helper.term as TLam).name, '__wf_x');
    });

    test('a same-named top-level measure occurrence stays non-recursive', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun f(x: Nat): Nat := x
typeclass C[A: Type] {
  fun f(x: A, m: Nat, n: Nat): A;
}
impl C[Nat] {
  fun f(x: Nat, m: Nat, n: Nat): Nat
    decreases (m, f n)
    using (ltRel, natWf), (ltRel, natWf)
    decreasing_by { exact ltSucc n_ } := match n {
    case zero => x
    case succ n_ => C.f (f x) m n_
  };
}
val r : Eq Nat (C.f zero zero (succ zero)) zero := refl zero
''');

      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'well-founded');
      expect(env.bindings.any((binding) => binding.name == 'r'), isTrue);
    });

    test('a same-named top-level relation stays outside tuple obligations', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
data No: Prop {}
fun f(a: Nat, b: Nat): Prop := No
fun fWf(x: Nat): Acc Nat f x := match x {
  case zero => accIntro zero ((y: Nat) => (h: No) =>
    No.rec ((_: No) => Acc Nat f y) h)
  case succ n => accIntro (succ n) ((y: Nat) => (h: No) =>
    No.rec ((_: No) => Acc Nat f y) h)
}
typeclass C[A: Type] {
  fun f(x: A, m: Nat, n: Nat): A;
}
impl C[Nat] {
  fun f(x: Nat, m: Nat, n: Nat): Nat
    decreases (m, n)
    using (f, fWf), (ltRel, natWf)
    decreasing_by { exact ltSucc n_ } := match n {
    case zero => x
    case succ n_ => C.f x m n_
  };
}
val r : Eq Nat (C.f zero zero (succ zero)) zero := refl zero
''');

      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'well-founded');
      expect(env.bindings.any((binding) => binding.name == 'r'), isTrue);
    });

    test('a same-named top-level proof stays outside tuple obligations', () {
      final env = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun f(n: Nat): Lt n (succ n) := ltSucc n
typeclass C[A: Type] {
  fun f(x: A, m: Nat, n: Nat): A;
}
impl C[Nat] {
  fun f(x: Nat, m: Nat, n: Nat): Nat
    decreases (m, n)
    decreasing_by { exact f n_ } := match n {
    case zero => x
    case succ n_ => C.f x m n_
  };
}
val r : Eq Nat (C.f zero zero (succ zero)) zero := refl zero
''');

      final helper = env.bindings.firstWhere(
        (binding) => binding.instanceHelperMethod == 'f',
      );
      expect(helper.terminationEncoding, 'well-founded');
      expect(env.bindings.any((binding) => binding.name == 'r'), isTrue);
    });

    test('plain tuple encoders distinguish same-named non-self calls', () {
      final inOrder = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun f(x: Nat): Nat := x
typeclass Lex[A: Type] {
  fun f(m: Nat, n: Nat): Nat;
}
impl Lex[Nat] {
  fun f(m: Nat, n: Nat): Nat decreases (m, n) := match n {
    case zero => f m
    case succ n_ => Lex.f m n_
  };
}
fun via[A: Lex](m: Nat, n: Nat): Nat := Lex.f m n
val r : Eq Nat (via Nat zero (succ zero)) zero := refl zero
''');
      final general = _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun f(x: Nat): Nat := x
typeclass C[A: Type] {
  fun f(x: A, m: Nat, n: Nat): A;
}
impl C[Nat] {
  fun f(x: Nat, m: Nat, n: Nat): Nat decreases (m, n) := match n {
    case zero => f x
    case succ n_ => C.f (f x) m n_
  };
}
val r : Eq Nat (C.f zero zero (succ zero)) zero := refl zero
''');
      for (final env in [inOrder, general]) {
        final helper = env.bindings.firstWhere(
          (binding) => binding.instanceHelperMethod == 'f',
        );
        expect(helper.recDecreasingArg, isNull);
        expect(helper.recArity, isNull);
        expect(env.bindings.any((binding) => binding.name == 'r'), isTrue);
      }
    });

    test('a self-reference in a tuple measure keeps a named diagnostic', () {
      expect(
        () => _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass C[A: Type] {
  fun f(x: A, m: Nat, n: Nat): A;
}
impl C[Nat] {
  fun f(x: Nat, m: Nat, n: Nat): Nat
    decreases (C.f x m n, n)
    using (ltRel, natWf), (ltRel, natWf) := x;
}
'''),
        throwsA(
          isA<DecreasesUnsupportedMeasure>().having(
            (e) => e.reason,
            'reason',
            contains('references block member'),
          ),
        ),
      );
    });
  });
}
