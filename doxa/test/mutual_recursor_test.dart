/// Kernel-level mutual recursor: term, type synthesis, and ι-reduction.
///
/// Combined block heads exist and are emitted now; these tests construct
/// `TMutualRec` terms directly to pin kernel behavior. Surface emission,
/// export, and independent-checker coverage are delivered in later increments.
/// They pin the synthesized Even/Odd, Tree/Forest, and Pi-chain types,
/// the cross-member induction hypothesis, every constructor's ι rule,
/// stack safety, and the unchanged per-member recursor path.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/pretty.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

SProgram _parse(String src) {
  final r = parseProgram(src);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

/// Elaborate and declaration-check [src] the way the CLI does.
TopEnv _elabAndCheck(String src) {
  final program = _parse(src);
  var bindings = <TopBinding>[];
  var dataDecls = <DataDecl>[];
  var classRegistry = <String, ClassInfo>{};
  var namespaceBindings = <String, Set<String>>{};
  for (final decl in program.decls) {
    final produced = elabDecl(
      TopEnv(bindings, dataDecls, classRegistry, namespaceBindings),
      decl,
    );
    dataDecls = <DataDecl>[...dataDecls, ...produced.dataDecls];
    bindings = <TopBinding>[
      ...bindings,
      ...checkDeclResult(
        TopEnv(bindings, dataDecls, classRegistry, namespaceBindings),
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

TopBinding _binding(TopEnv env, String name) =>
    env.bindings.firstWhere((b) => b.name == name);

Term _apps(Term head, List<Term> args) {
  var t = head;
  for (final a in args) {
    t = TApp(t, a);
  }
  return t;
}

/// The program used by every group. The three blocks exercise a direct
/// sibling hypothesis (Even/Odd), two hypotheses in one constructor
/// (Tree/Forest), and a function-typed recursive argument (D/E).
const _program = '''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data Eq[A: Type] : A -> A -> Prop {
  refl : (x: A) -> Eq A x x;
}
data Even : Type {
  ezero : Even;
  esucc : Odd -> Even;
}
and data Odd : Type {
  osucc : Even -> Odd;
}
data Tree : Type {
  leaf : Tree;
  node : Forest -> Forest -> Tree;
}
and data Forest : Type {
  fnil : Forest;
  fcons : Tree -> Forest -> Forest;
}
data D : Type {
  dmk : ((y: Nat) -> E) -> D;
}
and data E : Type {
  emk : Nat -> E;
}
''';

// Block heads for the three blocks. `branches` lists every constructor
// in block order, exactly as the elaborator emits.
const _evenOddBranches = <String>['ezero', 'esucc', 'osucc'];
const _treeForestBranches = <String>['leaf', 'node', 'fnil', 'fcons'];
const _deBranches = <String>['dmk', 'emk'];

const _headEven = TMutualRec(
  <String>['Even', 'Odd'],
  'Even',
  <Term?>[null, null],
  _evenOddBranches,
);
const _headOdd = TMutualRec(
  <String>['Even', 'Odd'],
  'Odd',
  <Term?>[null, null],
  _evenOddBranches,
);
const _headEvenInd = TMutualRec(
  <String>['Even', 'Odd'],
  'Even',
  <Term?>[TProp(), TProp()],
  _evenOddBranches,
);
const _headTree = TMutualRec(
  <String>['Tree', 'Forest'],
  'Tree',
  <Term?>[null, null],
  _treeForestBranches,
);
const _headForest = TMutualRec(
  <String>['Tree', 'Forest'],
  'Forest',
  <Term?>[null, null],
  _treeForestBranches,
);
const _headD = TMutualRec(
  <String>['D', 'E'],
  'D',
  <Term?>[null, null],
  _deBranches,
);

// Closed data-type terms used by the hand-built motives and methods.
const _natT = TData('Nat', <Term>[]);
const _evenT = TData('Even', <Term>[]);
const _oddT = TData('Odd', <Term>[]);
const _treeT = TData('Tree', <Term>[]);
const _forestT = TData('Forest', <Term>[]);
const _dT = TData('D', <Term>[]);
const _eT = TData('E', <Term>[]);

const _zeroNat = TConstr('Nat', 'zero', <Term>[]);
Term _succ(Term t) => TConstr('Nat', 'succ', <Term>[t]);
Term _ezero() => const TConstr('Even', 'ezero', <Term>[]);
Term _esucc(Term o) => TConstr('Even', 'esucc', <Term>[o]);
Term _osucc(Term e) => TConstr('Odd', 'osucc', <Term>[e]);

/// Count a quoted `Nat` numeral. Iterative so a deep normal form does
/// not consume Dart call frames in the assertion.
int _natCount(Term term) {
  var count = 0;
  var current = term;
  while (current is TConstr &&
      current.dataName == 'Nat' &&
      current.ctorName == 'succ') {
    count++;
    current = current.args.single;
  }
  expect(current, _zeroNat);
  return count;
}

void main() {
  final env = _elabAndCheck(_program);
  final ctx = env.toCtx();
  final even = env.lookupData('Even')!;
  final odd = env.lookupData('Odd')!;
  final tree = env.lookupData('Tree')!;
  final forest = env.lookupData('Forest')!;
  final d = env.lookupData('D')!;
  final e = env.lookupData('E')!;
  final evenBlock = <DataDecl>[even, odd];
  final treeBlock = <DataDecl>[tree, forest];
  final deBlock = <DataDecl>[d, e];

  // Constant motives P e = Nat, Q o = Nat.
  const pEvenNat = TLam(_evenT, _natT, name: 'e');
  const pOddNat = TLam(_oddT, _natT, name: 'o');
  const pTreeNat = TLam(_treeT, _natT, name: 'x');
  const pForestNat = TLam(_forestT, _natT, name: 'x');
  const pDNat = TLam(_dT, _natT, name: 'x');
  const pENat = TLam(_eT, _natT, name: 'x');

  group('Even/Odd block type', () {
    test('Even head has one motive per member and a cross hypothesis', () {
      expect(
        prettyTerm(
          synthMutualRecursorType(evenBlock, 'Even', const [null, null]),
        ),
        '(P: Even -> Type) -> (Q: Odd -> Type) -> P ezero -> '
        '((_a: Odd) -> Q _a -> P (esucc _a)) -> '
        '((_b: Even) -> P _b -> Q (osucc _b)) -> '
        '(_c: Even) -> P _c',
      );
    });

    test('Odd head shares the prefix and changes the final Pi', () {
      expect(
        prettyTerm(
          synthMutualRecursorType(evenBlock, 'Odd', const [null, null]),
        ),
        '(P: Even -> Type) -> (Q: Odd -> Type) -> P ezero -> '
        '((_a: Odd) -> Q _a -> P (esucc _a)) -> '
        '((_b: Even) -> P _b -> Q (osucc _b)) -> '
        '(_c: Odd) -> Q _c',
      );
    });

    test('motive-sort overrides give the Prop-sorted block head', () {
      expect(
        prettyTerm(
          synthMutualRecursorType(evenBlock, 'Even', const [TProp(), TProp()]),
        ),
        '(P: Even -> Prop) -> (Q: Odd -> Prop) -> P ezero -> '
        '((_a: Odd) -> Q _a -> P (esucc _a)) -> '
        '((_b: Even) -> P _b -> Q (osucc _b)) -> '
        '(_c: Even) -> P _c',
      );
    });

    test('kernel infer accepts the head and reproduces the type', () {
      expect(
        prettyTerm(quote(0, infer(ctx, _headEven))),
        prettyTerm(
          synthMutualRecursorType(evenBlock, 'Even', const [null, null]),
        ),
      );
      expect(
        () => check(
          ctx,
          _headEven,
          eval(
            synthMutualRecursorType(evenBlock, 'Even', const [null, null]),
            ctx.env,
          ),
        ),
        returnsNormally,
      );
    });
  });

  group('Tree/Forest block type', () {
    test('node takes two Q hypotheses and fcons one P hypothesis', () {
      expect(
        prettyTerm(
          synthMutualRecursorType(treeBlock, 'Tree', const [null, null]),
        ),
        '(P: Tree -> Type) -> (Q: Forest -> Type) -> P leaf -> '
        '((_a: Forest) -> (_b: Forest) -> Q _a -> Q _b -> '
        'P (node _a _b)) -> Q fnil -> '
        '((_c: Tree) -> (_d: Forest) -> P _c -> Q _d -> '
        'Q (fcons _c _d)) -> (_e: Tree) -> P _e',
      );
    });

    test('kernel infer accepts the Tree head', () {
      expect(
        prettyTerm(quote(0, infer(ctx, _headTree))),
        prettyTerm(
          synthMutualRecursorType(treeBlock, 'Tree', const [null, null]),
        ),
      );
    });
  });

  group('function-typed recursive argument', () {
    test('the D/E type repeats the Pi chain in the IH', () {
      expect(
        prettyTerm(synthMutualRecursorType(deBlock, 'D', const [null, null])),
        '(P: D -> Type) -> (Q: E -> Type) -> '
        '((_a: (y: Nat) -> E) -> ((y: Nat) -> Q (_a y)) -> '
        'P (dmk _a)) -> ((_b: Nat) -> Q (emk _b)) -> '
        '(_c: D) -> P _c',
      );
    });

    test('the Pi-chain IH is the recursive call on the applied function', () {
      // dmk's method applies the hypothesis at zero. With
      // f = (y) => emk (succ y), Q (emk n) = n, so the result is 2.
      final dmkMethod = TLam(
        const TPi(_natT, _eT, name: 'y'),
        TLam(
          const TPi(_natT, _natT, name: 'y'),
          _succ(const TApp(TBound(0), _zeroNat)),
          name: 'ih',
        ),
        name: 'f',
      );
      const emkMethod = TLam(_natT, TBound(0), name: 'n');
      final dCount = _apps(_headD, [pDNat, pENat, dmkMethod, emkMethod]);
      final fTerm = TLam(
        _natT,
        TConstr('E', 'emk', <Term>[_succ(const TBound(0))]),
        name: 'y',
      );
      final scrutinee = TConstr('D', 'dmk', <Term>[fTerm]);
      final application = _apps(dCount, [scrutinee]);

      expect(prettyTerm(quote(0, infer(ctx, application))), 'Nat');
      final nf = quote(0, eval(application, ctx.env));
      expect(_natCount(nf), 2);
    });
  });

  group('Even/Odd iota', () {
    // evenToNat/oddToNat: P and Q are constant Nat, and each method
    // consumes the cross hypothesis with succ.
    final evenToNat = _apps(_headEven, [
      pEvenNat,
      pOddNat,
      _zeroNat,
      TLam(_oddT, TLam(_natT, _succ(const TBound(0)), name: 'ih'), name: 'o'),
      TLam(_evenT, TLam(_natT, _succ(const TBound(0)), name: 'ih'), name: 'e'),
    ]);
    final oddToNat = _apps(_headOdd, [
      pEvenNat,
      pOddNat,
      _zeroNat,
      TLam(_oddT, TLam(_natT, _succ(const TBound(0)), name: 'ih'), name: 'o'),
      TLam(_evenT, TLam(_natT, _succ(const TBound(0)), name: 'ih'), name: 'e'),
    ]);

    test('ezero, esucc, and osucc reduce to the expected numerals', () {
      expect(
        _natCount(quote(0, eval(_apps(evenToNat, [_ezero()]), ctx.env))),
        0,
      );
      final evenScrutinee = _esucc(_osucc(_ezero()));
      expect(
        _natCount(quote(0, eval(_apps(evenToNat, [evenScrutinee]), ctx.env))),
        2,
      );
      final oddScrutinee = _osucc(_esucc(_osucc(_ezero())));
      expect(
        _natCount(quote(0, eval(_apps(oddToNat, [oddScrutinee]), ctx.env))),
        3,
      );
    });

    test('the cross IH is the sibling block head with the sibling motive', () {
      // The scrutinee is canonical (esucc of a neutral Odd), so iota
      // fires and leaves the sibling head applied to the neutral.
      final ctxWithOdd = ctx.extend(eval(_oddT, ctx.env));
      final application = _apps(evenToNat, [_esucc(const TBound(0))]);
      final nf = eval(application, ctxWithOdd.env);
      expect(nf, isA<VConstr>());
      final ih = (nf as VConstr).args.single;
      expect(ih, isA<VMutualRec>());
      final mutual = ih as VMutualRec;
      expect(mutual.memberIndex, 1);
      expect(mutual.block.map((m) => m.name).toList(), ['Even', 'Odd']);
      expect(mutual.spine, hasLength(6));

      // The quoted hypothesis is the Odd.Even.rec head at the neutral,
      // and its type is the sibling motive Q o.
      final ihTerm = quote(1, mutual);
      expect(
        prettyTerm(ihTerm, outerDepth: 1, outerNames: const ['o']),
        startsWith('Odd.Even.rec '),
      );
      expect(prettyTerm(quote(1, infer(ctxWithOdd, ihTerm))), 'Nat');
    });
  });

  group('dependent motive', () {
    // P e = Eq Even e e, Q o = Eq Odd o o, with the Prop-sorted block
    // head. The inferred result type mentions the scrutinee twice.
    Term eqEven(Term x) =>
        TData('Eq', <Term>[_evenT, x, x], levels: const [LLevel(0)]);
    Term eqOdd(Term x) =>
        TData('Eq', <Term>[_oddT, x, x], levels: const [LLevel(0)]);
    Term reflEven(Term x) =>
        TConstr('Eq', 'refl', <Term>[_evenT, x], levels: const [LLevel(0)]);
    Term reflOdd(Term x) =>
        TConstr('Eq', 'refl', <Term>[_oddT, x], levels: const [LLevel(0)]);

    final pDep = TLam(_evenT, eqEven(const TBound(0)), name: 'e');
    final qDep = TLam(_oddT, eqOdd(const TBound(0)), name: 'o');
    final mZeroDep = reflEven(_ezero());
    final mEsuccDep = TLam(
      _oddT,
      TLam(
        eqOdd(const TBound(0)),
        reflEven(_esucc(const TBound(1))),
        name: 'ih',
      ),
      name: 'o',
    );
    final mOsuccDep = TLam(
      _evenT,
      TLam(
        eqEven(const TBound(0)),
        reflOdd(_osucc(const TBound(1))),
        name: 'ih',
      ),
      name: 'e',
    );
    final application = _apps(_headEvenInd, [
      pDep,
      qDep,
      mZeroDep,
      mEsuccDep,
      mOsuccDep,
      _esucc(_osucc(_ezero())),
    ]);

    test('the inferred type is the motive at the scrutinee', () {
      expect(
        prettyTerm(quote(0, infer(ctx, application))),
        'Eq Even (esucc (osucc ezero)) (esucc (osucc ezero))',
      );
    });

    test('the head reduces to the method result', () {
      expect(
        prettyTerm(quote(0, eval(application, ctx.env))),
        'refl Even (esucc (osucc ezero))',
      );
    });

    test('the method type carries the cross hypothesis at Q', () {
      // Inferring the head in the Prop variant checks P and Q are both
      // accepted at the member sorts; the printed type names the sibling
      // hypothesis in the esucc method.
      expect(
        prettyTerm(quote(0, infer(ctx, _headEvenInd))),
        contains('((_a: Odd) -> Q _a -> P (esucc _a))'),
      );
    });
  });

  group('Tree/Forest iota', () {
    const leafMethod = _zeroNat;
    final nodeMethod = TLam(
      _forestT,
      TLam(
        _forestT,
        TLam(
          _natT,
          TLam(_natT, _succ(const TBound(1)), name: 'ih2'),
          name: 'ih1',
        ),
        name: 'f2',
      ),
      name: 'f1',
    );
    const fnilMethod = _zeroNat;
    final fconsMethod = TLam(
      _treeT,
      TLam(
        _forestT,
        TLam(
          _natT,
          TLam(_natT, _succ(const TBound(1)), name: 'ihf'),
          name: 'iht',
        ),
        name: 'f',
      ),
      name: 't',
    );
    final treeSize = _apps(_headTree, [
      pTreeNat,
      pForestNat,
      leafMethod,
      nodeMethod,
      fnilMethod,
      fconsMethod,
    ]);
    final forestSize = _apps(_headForest, [
      pTreeNat,
      pForestNat,
      leafMethod,
      nodeMethod,
      fnilMethod,
      fconsMethod,
    ]);
    const leaf = TConstr('Tree', 'leaf', <Term>[]);
    const fnil = TConstr('Forest', 'fnil', <Term>[]);
    Term fcons(Term t, Term f) => TConstr('Forest', 'fcons', <Term>[t, f]);
    Term node(Term f1, Term f2) => TConstr('Tree', 'node', <Term>[f1, f2]);

    test('leaf and fnil select their methods', () {
      expect(_natCount(quote(0, eval(_apps(treeSize, [leaf]), ctx.env))), 0);
      expect(_natCount(quote(0, eval(_apps(forestSize, [fnil]), ctx.env))), 0);
    });

    test('node consumes its first Q hypothesis, fcons its P hypothesis', () {
      // node(fcons leaf fnil, fnil): ih1 = forestSize (fcons leaf fnil)
      // = succ 0, so the node method returns succ (succ 0).
      final t1 = node(fcons(leaf, fnil), fnil);
      expect(_natCount(quote(0, eval(_apps(treeSize, [t1]), ctx.env))), 2);
      // node(fnil, fcons leaf fnil): ih1 = forestSize fnil = 0, so the
      // same method returns succ 0. The two cases pin the IH order.
      final t2 = node(fnil, fcons(leaf, fnil));
      expect(_natCount(quote(0, eval(_apps(treeSize, [t2]), ctx.env))), 1);
      // fcons(leaf, fnil): iht = treeSize leaf = 0.
      expect(
        _natCount(
          quote(0, eval(_apps(forestSize, [fcons(leaf, fnil)]), ctx.env)),
        ),
        1,
      );
      expect(prettyTerm(quote(0, infer(ctx, _apps(treeSize, [t1])))), 'Nat');
    });
  });

  group('stack safety', () {
    test('a 20,000-deep alternating tower completes without overflow', () {
      const depth = 20000;
      Term tower = _ezero();
      for (var i = 0; i < depth; i++) {
        tower = i.isEven ? _osucc(tower) : _esucc(tower);
      }
      final evenToNat = _apps(_headEven, [
        pEvenNat,
        pOddNat,
        _zeroNat,
        TLam(_oddT, TLam(_natT, _succ(const TBound(0)), name: 'ih'), name: 'o'),
        TLam(
          _evenT,
          TLam(_natT, _succ(const TBound(0)), name: 'ih'),
          name: 'e',
        ),
      ]);
      final nf = quote(0, eval(_apps(evenToNat, [tower]), ctx.env));
      expect(_natCount(nf), depth);
    });
  });

  group('conversion', () {
    // A neutral Even scrutinee leaves both heads stuck at full arity.
    test('two block heads convert, a block head never converts with VRec', () {
      final ctxWithEven = ctx.extend(eval(_evenT, ctx.env));
      const stuck = TBound(0);
      final vrec = eval(
        _apps(const TRec('Even'), [
          pEvenNat,
          _zeroNat,
          const TLam(_oddT, _zeroNat, name: 'o'),
          stuck,
        ]),
        ctxWithEven.env,
      );
      final mutualArgs = <Term>[
        pEvenNat,
        pOddNat,
        _zeroNat,
        const TLam(_oddT, _zeroNat, name: 'o'),
        const TLam(_evenT, _zeroNat, name: 'e'),
        stuck,
      ];
      final vm = eval(_apps(_headEven, mutualArgs), ctxWithEven.env);
      final vmAgain = eval(_apps(_headEven, mutualArgs), ctxWithEven.env);
      expect(vm, isA<VMutualRec>());
      expect(vrec, isA<VRec>());
      expect(conv(1, vm, vmAgain).isOk, isTrue);
      expect(conv(1, vm, vrec).isOk, isFalse);
      expect(conv(1, vrec, vm).isOk, isFalse);
      // A different eliminated member is a distinct head.
      final vmOdd = eval(_apps(_headOdd, mutualArgs), ctxWithEven.env);
      expect(conv(1, vm, vmOdd).isOk, isFalse);
      // The stuck head quotes under the derived surface name.
      expect(prettyTerm(quote(1, vm)), startsWith('Even.Odd.rec '));
      expect(prettyTerm(quote(1, vmOdd)), startsWith('Odd.Even.rec '));
    });
  });

  group('term invariant', () {
    test('a wrong branch list is rejected by eval and infer', () {
      // The branches field is denormalized. A hand-built term with the
      // right members and a permuted constructor list must not evaluate
      // or type, because the method index is positional.
      const wrong = TMutualRec(
        <String>['Even', 'Odd'],
        'Even',
        <Term?>[null, null],
        <String>['ezero', 'osucc', 'esucc'],
      );
      final message = allOf(
        contains('TMutualRec(Even, Odd, Even)'),
        contains('branches [ezero, osucc, esucc]'),
        contains('block constructors are [ezero, esucc, osucc]'),
      );
      expect(
        () => infer(ctx, wrong),
        throwsA(isA<StateError>().having((e) => e.message, 'message', message)),
      );
      expect(
        () => eval(wrong, ctx.env),
        throwsA(isA<StateError>().having((e) => e.message, 'message', message)),
      );
    });
  });

  group('per-member recursors unchanged', () {
    test('Even/Odd recursor types are the pre-change types', () {
      expect(
        prettyTerm(_binding(env, 'Even.rec').type),
        '(P: Even -> Type) -> P ezero -> '
        '((_a: Odd) -> P (esucc _a)) -> (_b: Even) -> P _b',
      );
      expect(
        prettyTerm(_binding(env, 'Even.ind').type),
        '(P: Even -> Prop) -> P ezero -> '
        '((_a: Odd) -> P (esucc _a)) -> (_b: Even) -> P _b',
      );
      expect(
        prettyTerm(_binding(env, 'Odd.rec').type),
        '(P: Odd -> Type) -> '
        '((_a: Even) -> P (osucc _a)) -> (_b: Odd) -> P _b',
      );
      expect(
        prettyTerm(_binding(env, 'Odd.ind').type),
        '(P: Odd -> Prop) -> '
        '((_a: Even) -> P (osucc _a)) -> (_b: Odd) -> P _b',
      );
    });

    test('the stored terms are the per-member TRec heads', () {
      expect(_binding(env, 'Even.rec').term, const TRec('Even'));
      expect(
        _binding(env, 'Even.ind').term,
        const TRec('Even', motiveSort: TProp()),
      );
      expect(_binding(env, 'Odd.rec').term, const TRec('Odd'));
      expect(
        _binding(env, 'Odd.ind').term,
        const TRec('Odd', motiveSort: TProp()),
      );
    });

    test('per-member iota is unchanged', () {
      final evenApplication = _apps(const TRec('Even'), [
        pEvenNat,
        _zeroNat,
        const TLam(_oddT, _zeroNat, name: 'o'),
        _esucc(_osucc(_ezero())),
      ]);
      expect(prettyTerm(quote(0, eval(evenApplication, ctx.env))), 'zero');
      final oddApplication = _apps(const TRec('Odd'), [
        pOddNat,
        TLam(_evenT, _succ(_zeroNat), name: 'e'),
        _osucc(_esucc(_osucc(_ezero()))),
      ]);
      expect(prettyTerm(quote(0, eval(oddApplication, ctx.env))), 'succ zero');
    });
  });
  group('extended block shapes', () {
    const program = '''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data EvenI : Nat -> Type {
  ezeroI : EvenI zero;
  esuccI : (n: Nat) -> OddI n -> EvenI (succ n);
}
and data OddI : Nat -> Type {
  osuccI : (n: Nat) -> EvenI n -> OddI (succ n);
}
data TreeP[A: Type] : Type {
  pleaf : TreeP A;
  pnode : ForestP A -> ForestP A -> TreeP A;
}
and data ForestP[A: Type] : Type {
  pfnil : ForestP A;
  pfcons : TreeP A -> ForestP A -> ForestP A;
}
data A : Type {
  a0 : A;
  ca : B -> A;
}
and data B : Type {
  b0 : B;
  cb : C -> B;
}
and data C : Type {
  c0 : C;
  cc : A -> C;
}
data D2 : Nat -> Type {
  dmk2 : (n: Nat) -> ((y: Nat) -> E2 y) -> D2 n;
}
and data E2 : Nat -> Type {
  emk2 : (n: Nat) -> E2 n;
}
''';

    test('an indexed two-member block types and reduces', () {
      final env = _elabAndCheck(program);
      final ctx = env.toCtx();
      final evenI = env.lookupData('EvenI')!;
      final oddI = env.lookupData('OddI')!;
      expect(
        prettyTerm(
          synthMutualRecursorType([evenI, oddI], 'EvenI', const [null, null]),
        ),
        '(P: (_a: Nat) -> EvenI _a -> Type) -> '
        '(Q: (_b: Nat) -> OddI _b -> Type) -> (_c: Nat) -> '
        'P zero ezeroI -> '
        '((n: Nat) -> (_d: OddI n) -> Q n _d -> '
        'P (succ n) (esuccI n _d)) -> '
        '((n: Nat) -> (_e: EvenI n) -> P n _e -> '
        'Q (succ n) (osuccI n _e)) -> '
        '(_f: EvenI _c) -> P _c _f',
      );

      const natT = TData('Nat', <Term>[]);
      const evenIN = TData('EvenI', <Term>[TBound(0)]);
      const oddIN = TData('OddI', <Term>[TBound(0)]);
      const pI = TLam(natT, TLam(evenIN, natT), name: 'n');
      const qI = TLam(natT, TLam(oddIN, natT), name: 'n');
      const mZeroI = _zeroNat;
      final mEsuccI = TLam(
        natT,
        TLam(oddIN, TLam(natT, _succ(const TBound(0)), name: 'ih'), name: 'o'),
        name: 'n',
      );
      final mOsuccI = TLam(
        natT,
        TLam(evenIN, TLam(natT, _succ(const TBound(0)), name: 'ih'), name: 'e'),
        name: 'n',
      );
      const headEvenI = TMutualRec(['EvenI', 'OddI'], 'EvenI', [null, null], [
        'ezeroI',
        'esuccI',
        'osuccI',
      ]);
      const o1 = TConstr('OddI', 'osuccI', <Term>[
        _zeroNat,
        TConstr('EvenI', 'ezeroI', <Term>[]),
      ]);
      final e2 = TConstr('EvenI', 'esuccI', <Term>[_succ(_zeroNat), o1]);
      final application = _apps(headEvenI, [
        pI,
        qI,
        _succ(_succ(_zeroNat)),
        mZeroI,
        mEsuccI,
        mOsuccI,
        e2,
      ]);
      expect(prettyTerm(quote(0, infer(ctx, application))), 'Nat');
      expect(_natCount(quote(0, eval(application, ctx.env))), 2);
    });

    test('a shared-parameter block types and reduces', () {
      final env = _elabAndCheck(program);
      final ctx = env.toCtx();
      final treeP = env.lookupData('TreeP')!;
      final forestP = env.lookupData('ForestP')!;
      expect(
        prettyTerm(
          synthMutualRecursorType(
            [treeP, forestP],
            'TreeP',
            const [null, null],
          ),
        ),
        '(A: Type) -> (P: TreeP A -> Type) -> (Q: ForestP A -> Type) -> '
        'P (pleaf A) -> '
        '((_a: ForestP A) -> (_b: ForestP A) -> Q _a -> Q _b -> '
        'P (pnode A _a _b)) -> Q (pfnil A) -> '
        '((_c: TreeP A) -> (_d: ForestP A) -> P _c -> Q _d -> '
        'Q (pfcons A _c _d)) -> (_e: TreeP A) -> P _e',
      );

      const natT = TData('Nat', <Term>[]);
      const treeNat = TData('TreeP', <Term>[natT]);
      const forestNat = TData('ForestP', <Term>[natT]);
      const pTree = TLam(treeNat, natT);
      const pForest = TLam(forestNat, natT);
      const leafM = _zeroNat;
      final nodeM = TLam(
        forestNat,
        TLam(
          forestNat,
          TLam(
            natT,
            TLam(natT, _succ(const TBound(1)), name: 'ih2'),
            name: 'ih1',
          ),
          name: 'f2',
        ),
        name: 'f1',
      );
      const fnilM = _zeroNat;
      final fconsM = TLam(
        treeNat,
        TLam(
          forestNat,
          TLam(
            natT,
            TLam(natT, _succ(const TBound(1)), name: 'ihf'),
            name: 'iht',
          ),
          name: 'f',
        ),
        name: 't',
      );
      const headTree = TMutualRec(['TreeP', 'ForestP'], 'TreeP', [null, null], [
        'pleaf',
        'pnode',
        'pfnil',
        'pfcons',
      ]);
      final treeSize = _apps(headTree, [
        natT,
        pTree,
        pForest,
        leafM,
        nodeM,
        fnilM,
        fconsM,
      ]);
      const pleaf = TConstr('TreeP', 'pleaf', <Term>[natT]);
      const pfnil = TConstr('ForestP', 'pfnil', <Term>[natT]);
      const t1 = TConstr('TreeP', 'pnode', <Term>[
        natT,
        TConstr('ForestP', 'pfcons', <Term>[natT, pleaf, pfnil]),
        pfnil,
      ]);
      final application = _apps(treeSize, [t1]);
      expect(prettyTerm(quote(0, infer(ctx, application))), 'Nat');
      expect(_natCount(quote(0, eval(application, ctx.env))), 2);
    });

    test('a three-member block emits a head per member and reduces', () {
      final env = _elabAndCheck(program);
      final ctx = env.toCtx();
      final a = env.lookupData('A')!;
      final b = env.lookupData('B')!;
      final c = env.lookupData('C')!;
      expect(
        prettyTerm(
          synthMutualRecursorType([a, b, c], 'A', const [null, null, null]),
        ),
        '(P: A -> Type) -> (Q: B -> Type) -> (R: C -> Type) -> '
        'P a0 -> ((_a: B) -> Q _a -> P (ca _a)) -> Q b0 -> '
        '((_b: C) -> R _b -> Q (cb _b)) -> R c0 -> '
        '((_c: A) -> P _c -> R (cc _c)) -> (_d: A) -> P _d',
      );

      const natT = TData('Nat', <Term>[]);
      const aT = TData('A', <Term>[]);
      const bT = TData('B', <Term>[]);
      const cT = TData('C', <Term>[]);
      const pa = TLam(aT, natT);
      const qb = TLam(bT, natT);
      const rc = TLam(cT, natT);
      const aZero = _zeroNat;
      final caM = TLam(
        bT,
        TLam(natT, _succ(const TBound(0)), name: 'ih'),
        name: 'b',
      );
      const bZero = _zeroNat;
      final cbM = TLam(
        cT,
        TLam(natT, _succ(const TBound(0)), name: 'ih'),
        name: 'c',
      );
      const cZero = _zeroNat;
      final ccM = TLam(
        aT,
        TLam(natT, _succ(const TBound(0)), name: 'ih'),
        name: 'a',
      );
      final methods = [aZero, caM, bZero, cbM, cZero, ccM];
      final branches = ['a0', 'ca', 'b0', 'cb', 'c0', 'cc'];
      final headA = TMutualRec(
        ['A', 'B', 'C'],
        'A',
        const [null, null, null],
        branches,
      );
      final headB = TMutualRec(
        ['A', 'B', 'C'],
        'B',
        const [null, null, null],
        branches,
      );
      final headC = TMutualRec(
        ['A', 'B', 'C'],
        'C',
        const [null, null, null],
        branches,
      );
      final aSize = _apps(headA, [pa, qb, rc, ...methods]);
      final bSize = _apps(headB, [pa, qb, rc, ...methods]);
      final cSize = _apps(headC, [pa, qb, rc, ...methods]);
      const a0 = TConstr('A', 'a0', <Term>[]);
      const b0 = TConstr('B', 'b0', <Term>[]);
      const c0 = TConstr('C', 'c0', <Term>[]);
      Term ca(Term x) => TConstr('A', 'ca', <Term>[x]);
      Term cb(Term x) => TConstr('B', 'cb', <Term>[x]);
      Term cc(Term x) => TConstr('C', 'cc', <Term>[x]);
      final aplic = _apps(aSize, [ca(cb(cc(a0)))]);
      final bplic = _apps(bSize, [cb(cc(ca(b0)))]);
      final cplic = _apps(cSize, [cc(ca(cb(c0)))]);
      expect(_natCount(quote(0, eval(aplic, ctx.env))), 3);
      expect(_natCount(quote(0, eval(bplic, ctx.env))), 3);
      expect(_natCount(quote(0, eval(cplic, ctx.env))), 3);
      expect(prettyTerm(quote(0, infer(ctx, aplic))), 'Nat');
      expect(prettyTerm(quote(0, infer(ctx, bplic))), 'Nat');
      expect(prettyTerm(quote(0, infer(ctx, cplic))), 'Nat');
    });

    test('an indexed Pi-chain argument types and reduces', () {
      final env = _elabAndCheck(program);
      final ctx = env.toCtx();
      final d2 = env.lookupData('D2')!;
      final e2 = env.lookupData('E2')!;
      expect(
        prettyTerm(synthMutualRecursorType([d2, e2], 'D2', const [null, null])),
        '(P: (_a: Nat) -> D2 _a -> Type) -> '
        '(Q: (_b: Nat) -> E2 _b -> Type) -> (_c: Nat) -> '
        '((n: Nat) -> (_d: (y: Nat) -> E2 y) -> '
        '((y: Nat) -> Q y (_d y)) -> P n (dmk2 n _d)) -> '
        '((n: Nat) -> Q n (emk2 n)) -> (_e: D2 _c) -> P _c _e',
      );

      const natT = TData('Nat', <Term>[]);
      const dN = TData('D2', <Term>[TBound(0)]);
      const eY = TData('E2', <Term>[TBound(0)]);
      const pD = TLam(natT, TLam(dN, natT), name: 'n');
      const pE = TLam(natT, TLam(eY, natT), name: 'n');
      final dmkM = TLam(
        natT,
        TLam(
          const TPi(natT, eY, name: 'y'),
          TLam(
            const TPi(natT, natT, name: 'y'),
            _succ(const TApp(TBound(0), _zeroNat)),
            name: 'ih',
          ),
          name: 'f',
        ),
        name: 'n',
      );
      final emkM = TLam(natT, _succ(const TBound(0)), name: 'n');
      const headD2 = TMutualRec(['D2', 'E2'], 'D2', [null, null], [
        'dmk2',
        'emk2',
      ]);
      final dCount = _apps(headD2, [pD, pE, _zeroNat, dmkM, emkM]);
      const f = TLam(natT, TConstr('E2', 'emk2', <Term>[TBound(0)]), name: 'y');
      const dmk = TConstr('D2', 'dmk2', <Term>[_zeroNat, f]);
      final application = _apps(dCount, [dmk]);
      expect(prettyTerm(quote(0, infer(ctx, application))), 'Nat');
      expect(_natCount(quote(0, eval(application, ctx.env))), 2);
    });
  });

  group('per-member parameter form', () {
    // Surface emission and resolution are covered in
    // `doxa_tooling/test/mutual_data_test.dart`. Export records and
    // independent-checker behavior are delivered in later increments. These
    // tests build `TMutualRec` directly and do not add skipped tests.
    const basicProgram = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data T[A: Type] : Type {
  tbase : T A;
  tsibling : F zero -> T A;
}
and data F[B: Nat] : Type {
  fbase : F B;
  fsibling : T Nat -> F B;
}
''';

    const natT = TData('Nat', <Term>[]);
    const type0 = TType(LLevel(0));
    const zeroNat = TConstr('Nat', 'zero', <Term>[]);
    final headT = TMutualRec(
      <String>['T', 'F'],
      'T',
      <Term?>[null, null],
      <String>['tbase', 'tsibling', 'fbase', 'fsibling'],
    );
    final headF = TMutualRec(
      <String>['T', 'F'],
      'F',
      <Term?>[null, null],
      <String>['tbase', 'tsibling', 'fbase', 'fsibling'],
    );

    Term tData(Term a) => TData('T', <Term>[a]);
    Term fData(Term b) => TData('F', <Term>[b]);
    Term tBase(Term a) => TConstr('T', 'tbase', <Term>[a]);
    Term fBase(Term b) => TConstr('F', 'fbase', <Term>[b]);
    Term tSibling(Term a, Term f) => TConstr('T', 'tsibling', <Term>[a, f]);
    Term fSibling(Term b, Term t) => TConstr('F', 'fsibling', <Term>[b, t]);

    final pT = TLam(type0, TLam(tData(const TBound(0)), natT), name: 'A');
    final pF = TLam(natT, TLam(fData(const TBound(0)), natT), name: 'B');
    final tBaseMethod = TLam(type0, _zeroNat, name: 'A');
    final tSiblingMethod = TLam(
      type0,
      TLam(
        fData(zeroNat),
        TLam(natT, _succ(const TBound(0)), name: 'ih'),
        name: 'x',
      ),
      name: 'A',
    );
    final fBaseMethod = TLam(natT, _zeroNat, name: 'B');
    final fSiblingMethod = TLam(
      natT,
      TLam(
        tData(natT),
        TLam(natT, _succ(const TBound(0)), name: 'ih'),
        name: 'x',
      ),
      name: 'B',
    );
    final basicPrefix = <Term>[
      pT,
      pF,
      tBaseMethod,
      tSiblingMethod,
      fBaseMethod,
      fSiblingMethod,
    ];

    List<Term> leadingDomains(Term term, int count) {
      final domains = <Term>[];
      for (var i = 0; i < count; i++) {
        expect(term, isA<TPi>());
        final pi = term as TPi;
        domains.add(pi.domain);
        term = pi.codomain;
      }
      return domains;
    }

    test(
      'differing telescopes pin motives, methods, and eliminated suffix',
      () {
        final env = _elabAndCheck(basicProgram);
        final ctx = env.toCtx();
        final block = <DataDecl>[env.lookupData('T')!, env.lookupData('F')!];
        final typeT = synthMutualRecursorType(block, 'T', const [null, null]);
        final typeF = synthMutualRecursorType(block, 'F', const [null, null]);
        const commonPrefix =
            '(P: (A: Type) -> T A -> Type) -> (Q: (B: Nat) -> F B -> Type) -> '
            '((A: Type) -> P A (tbase A)) -> '
            '((A: Type) -> (_a: F zero) -> Q zero _a -> '
            'P A (tsibling A _a)) -> ((B: Nat) -> Q B (fbase B)) -> '
            '((B: Nat) -> (_b: T Nat) -> P Nat _b -> '
            'Q B (fsibling B _b)) -> ';
        expect(
          prettyTerm(typeT),
          '$commonPrefix(A: Type) -> (_c: T A) -> P A _c',
        );
        expect(
          prettyTerm(typeF),
          '$commonPrefix(B: Nat) -> (_c: F B) -> Q B _c',
        );
        expect(leadingDomains(typeT, 6), leadingDomains(typeF, 6));

        expect(prettyTerm(quote(0, infer(ctx, headT))), prettyTerm(typeT));
        expect(prettyTerm(quote(0, infer(ctx, headF))), prettyTerm(typeF));
        expect(() => check(ctx, headT, eval(typeT, ctx.env)), returnsNormally);
        expect(() => check(ctx, headF, eval(typeF, ctx.env)), returnsNormally);
      },
    );

    test('concrete cross-member reduction and direct IH spine', () {
      final env = _elabAndCheck(basicProgram);
      final ctx = env.toCtx();
      final tCount = _apps(headT, <Term>[...basicPrefix, natT]);
      final fCount = _apps(headF, <Term>[...basicPrefix, zeroNat]);
      expect(
        _natCount(quote(0, eval(_apps(tCount, [tBase(natT)]), ctx.env))),
        0,
      );
      expect(
        _natCount(
          quote(
            0,
            eval(_apps(tCount, [tSibling(natT, fBase(zeroNat))]), ctx.env),
          ),
        ),
        1,
      );
      expect(
        _natCount(quote(0, eval(_apps(fCount, [fBase(zeroNat)]), ctx.env))),
        0,
      );
      expect(
        _natCount(
          quote(
            0,
            eval(_apps(fCount, [fSibling(zeroNat, tBase(natT))]), ctx.env),
          ),
        ),
        1,
      );
      expect(
        prettyTerm(quote(0, infer(ctx, _apps(tCount, [tBase(natT)])))),
        'Nat',
      );

      final ctxWithF = ctx.extend(eval(fData(zeroNat), ctx.env));
      final result = eval(
        _apps(tCount, [tSibling(natT, const TBound(0))]),
        ctxWithF.env,
      );
      expect(result, isA<VConstr>());
      final ih = (result as VConstr).args.single;
      expect(ih, isA<VMutualRec>());
      final mutual = ih as VMutualRec;
      expect(mutual.memberIndex, 1);
      expect(mutual.spine, hasLength(8));
      expect(quote(0, mutual.spine[6]), zeroNat);

      final prefixHead = eval(_apps(headT, basicPrefix), ctx.env) as VMutualRec;
      for (var i = 0; i < 6; i++) {
        expect(conv(0, mutual.spine[i], prefixHead.spine[i]).isOk, isTrue);
      }
      final ihTerm = quote(1, mutual);
      expect(
        prettyTerm(ihTerm, outerDepth: 1, outerNames: const ['b']),
        startsWith('F.T.rec '),
      );
      expect(prettyTerm(quote(1, infer(ctxWithF, ihTerm))), 'Nat');
    });

    test('partial and saturated arity use the eliminated member suffix', () {
      final env = _elabAndCheck(basicProgram);
      final ctx = env.toCtx();
      final partial = eval(_apps(headT, <Term>[...basicPrefix, natT]), ctx.env);
      expect(partial, isA<VMutualRec>());
      expect((partial as VMutualRec).spine, hasLength(7));

      final ctxWithT = ctx.extend(eval(tData(natT), ctx.env));
      final stuck = eval(
        _apps(headT, <Term>[...basicPrefix, natT, const TBound(0)]),
        ctxWithT.env,
      );
      expect(stuck, isA<VMutualRec>());
      final mutual = stuck as VMutualRec;
      expect(mutual.spine, hasLength(8));
      expect(prettyTerm(quote(1, mutual)), startsWith('T.F.rec '));
      expect(
        conv(0, mutual, VRec(env.lookupData('T')!, const <Value>[])).isOk,
        isFalse,
      );
      expect(
        conv(0, VRec(env.lookupData('T')!, const <Value>[]), mutual).isOk,
        isFalse,
      );
    });

    test('different binder names with equal parameter types stay shared', () {
      final env = _elabAndCheck('''
data Tree[X: Type] : Type {
  leaf : Tree X;
  node : Forest X -> Forest X -> Tree X;
}
and data Forest[Y: Type] : Type {
  fnil : Forest Y;
  fcons : Tree Y -> Forest Y -> Forest Y;
}
''');
      final block = <DataDecl>[
        env.lookupData('Tree')!,
        env.lookupData('Forest')!,
      ];
      expect(
        prettyTerm(synthMutualRecursorType(block, 'Tree', const [null, null])),
        '(X: Type) -> (P: Tree X -> Type) -> (Q: Forest X -> Type) -> '
        'P (leaf X) -> '
        '((_a: Forest X) -> (_b: Forest X) -> Q _a -> Q _b -> '
        'P (node X _a _b)) -> Q (fnil X) -> '
        '((_c: Tree X) -> (_d: Forest X) -> P _c -> Q _d -> '
        'Q (fcons X _c _d)) -> (_e: Tree X) -> P _e',
      );
    });

    test('three members reduce at every head with dependent parameters', () {
      final env = _elabAndCheck('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data A[X: Type] : Type {
  a0 : A X;
  a1 : B zero -> A X;
}
and data B[Y: Nat] : Type {
  b0 : B Y;
  b1 : C Nat ((x: Nat) => Nat) -> B Y;
}
and data C[X: Type, F: X -> Type] : Type {
  c0 : C X F;
  c1 : A Nat -> C X F;
}
''');
      final ctx = env.toCtx();
      final fn = TLam(natT, natT, name: 'x');
      final cfn = TData('C', <Term>[natT, fn]);
      final aNat = TData('A', <Term>[natT]);
      final bZero = TData('B', <Term>[zeroNat]);
      final a0 = TConstr('A', 'a0', <Term>[natT]);
      final b0 = TConstr('B', 'b0', <Term>[zeroNat]);
      final c0 = TConstr('C', 'c0', <Term>[natT, fn]);
      Term a1(Term b) => TConstr('A', 'a1', <Term>[natT, b]);
      Term b1(Term c) => TConstr('B', 'b1', <Term>[zeroNat, c]);
      Term c1(Term a) => TConstr('C', 'c1', <Term>[natT, fn, a]);

      final branches = <String>['a0', 'a1', 'b0', 'b1', 'c0', 'c1'];
      final headA = TMutualRec(
        <String>['A', 'B', 'C'],
        'A',
        const [null, null, null],
        branches,
      );
      final headB = TMutualRec(
        <String>['A', 'B', 'C'],
        'B',
        const [null, null, null],
        branches,
      );
      final headC = TMutualRec(
        <String>['A', 'B', 'C'],
        'C',
        const [null, null, null],
        branches,
      );
      final pA = TLam(
        type0,
        TLam(TData('A', <Term>[const TBound(0)]), natT),
        name: 'X',
      );
      final pB = TLam(
        natT,
        TLam(TData('B', <Term>[const TBound(0)]), natT),
        name: 'Y',
      );
      final pC = TLam(
        type0,
        TLam(
          TPi(const TBound(0), type0),
          TLam(TData('C', <Term>[const TBound(1), const TBound(0)]), natT),
        ),
        name: 'X',
      );
      final a0Method = TLam(type0, _zeroNat, name: 'X');
      final a1Method = TLam(
        type0,
        TLam(bZero, TLam(natT, _succ(const TBound(0)), name: 'ih'), name: 'b'),
        name: 'X',
      );
      final b0Method = TLam(natT, _zeroNat, name: 'Y');
      final b1Method = TLam(
        natT,
        TLam(cfn, TLam(natT, _succ(const TBound(0)), name: 'ih'), name: 'c'),
        name: 'Y',
      );
      final c0Method = TLam(
        type0,
        TLam(TPi(const TBound(0), type0), _zeroNat),
        name: 'X',
      );
      final c1Method = TLam(
        type0,
        TLam(
          TPi(const TBound(0), type0),
          TLam(aNat, TLam(natT, _succ(const TBound(0)), name: 'ih'), name: 'a'),
        ),
        name: 'X',
      );
      final prefix = <Term>[
        pA,
        pB,
        pC,
        a0Method,
        a1Method,
        b0Method,
        b1Method,
        c0Method,
        c1Method,
      ];
      final aCount = _apps(headA, <Term>[...prefix, natT]);
      final bCount = _apps(headB, <Term>[...prefix, zeroNat]);
      final cCount = _apps(headC, <Term>[...prefix, natT, fn]);

      final block = <DataDecl>[
        env.lookupData('A')!,
        env.lookupData('B')!,
        env.lookupData('C')!,
      ];
      final printed = prettyTerm(
        synthMutualRecursorType(block, 'A', const [null, null, null]),
      );
      expect(
        printed,
        contains('(R: (X: Type) -> (F: X -> Type) -> C X F -> Type)'),
      );
      expect(printed, contains('P Nat'));
      expect(printed, contains('R X F'));

      expect(_natCount(quote(0, eval(_apps(aCount, [a0]), ctx.env))), 0);
      expect(_natCount(quote(0, eval(_apps(bCount, [b0]), ctx.env))), 0);
      expect(_natCount(quote(0, eval(_apps(cCount, [c0]), ctx.env))), 0);
      final aApplication = _apps(aCount, [a1(b0)]);
      final bApplication = _apps(bCount, [b1(c0)]);
      final cApplication = _apps(cCount, [c1(a0)]);
      expect(_natCount(quote(0, eval(aApplication, ctx.env))), 1);
      expect(_natCount(quote(0, eval(bApplication, ctx.env))), 1);
      expect(_natCount(quote(0, eval(cApplication, ctx.env))), 1);
      expect(prettyTerm(quote(0, infer(ctx, aApplication))), 'Nat');
      expect(prettyTerm(quote(0, infer(ctx, bApplication))), 'Nat');
      expect(prettyTerm(quote(0, infer(ctx, cApplication))), 'Nat');

      expect((eval(aCount, ctx.env) as VMutualRec).spine, hasLength(10));
      expect((eval(bCount, ctx.env) as VMutualRec).spine, hasLength(10));
      expect((eval(cCount, ctx.env) as VMutualRec).spine, hasLength(11));
      final ctxWithA = ctx.extend(eval(aNat, ctx.env));
      final ctxWithB = ctx.extend(eval(bZero, ctx.env));
      final ctxWithC = ctx.extend(eval(cfn, ctx.env));
      expect(
        (eval(_apps(aCount, [const TBound(0)]), ctxWithA.env) as VMutualRec)
            .spine,
        hasLength(11),
      );
      expect(
        (eval(_apps(bCount, [const TBound(0)]), ctxWithB.env) as VMutualRec)
            .spine,
        hasLength(11),
      );
      expect(
        (eval(_apps(cCount, [const TBound(0)]), ctxWithC.env) as VMutualRec)
            .spine,
        hasLength(12),
      );
    });

    test('repeated base parameters use the sibling telescope', () {
      final env = _elabAndCheck('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data T[A: Type] : Type {
  tmk : (n: Nat) -> F n n -> T A;
}
and data F[B: Nat, C: Nat] : Type { fmk : F B C; }
''');
      final ctx = env.toCtx();
      final block = <DataDecl>[env.lookupData('T')!, env.lookupData('F')!];
      final typeT = synthMutualRecursorType(block, 'T', const [null, null]);
      expect(
        prettyTerm(typeT),
        '(P: (A: Type) -> T A -> Type) -> '
        '(Q: (B: Nat) -> (C: Nat) -> F B C -> Type) -> '
        '((A: Type) -> (n: Nat) -> (_a: F n n) -> Q n n _a -> '
        'P A (tmk A n _a)) -> ((B: Nat) -> (C: Nat) -> Q B C (fmk B C)) -> '
        '(A: Type) -> (_b: T A) -> P A _b',
      );

      final headT = TMutualRec(
        <String>['T', 'F'],
        'T',
        const [null, null],
        <String>['tmk', 'fmk'],
      );
      final headF = TMutualRec(
        <String>['T', 'F'],
        'F',
        const [null, null],
        <String>['tmk', 'fmk'],
      );
      final pT = TLam(
        type0,
        TLam(TData('T', <Term>[const TBound(0)]), natT),
        name: 'A',
      );
      final pF = TLam(
        natT,
        TLam(
          natT,
          TLam(TData('F', <Term>[const TBound(1), const TBound(0)]), natT),
        ),
        name: 'B',
      );
      final tmkMethod = TLam(
        type0,
        TLam(
          natT,
          TLam(
            TData('F', <Term>[const TBound(0), const TBound(0)]),
            TLam(natT, _succ(const TBound(0)), name: 'ih'),
            name: 'f',
          ),
          name: 'n',
        ),
        name: 'A',
      );
      final fmkMethod = TLam(natT, TLam(natT, _zeroNat));
      final prefix = <Term>[pT, pF, tmkMethod, fmkMethod];
      final tCount = _apps(headT, <Term>[...prefix, natT]);
      final fCount = _apps(headF, <Term>[...prefix, zeroNat, zeroNat]);
      final fmk = TConstr('F', 'fmk', <Term>[zeroNat, zeroNat]);
      final tmk = TConstr('T', 'tmk', <Term>[natT, zeroNat, fmk]);
      expect(_natCount(quote(0, eval(_apps(fCount, [fmk]), ctx.env))), 0);
      final application = _apps(tCount, [tmk]);
      expect(_natCount(quote(0, eval(application, ctx.env))), 1);
      expect(prettyTerm(quote(0, infer(ctx, application))), 'Nat');

      final ctxWithF = ctx.extend(
        eval(TData('F', <Term>[zeroNat, zeroNat]), ctx.env),
      );
      final neutralTmk = TConstr('T', 'tmk', <Term>[
        natT,
        zeroNat,
        const TBound(0),
      ]);
      final result = eval(_apps(tCount, [neutralTmk]), ctxWithF.env);
      final ih = (result as VConstr).args.single as VMutualRec;
      expect(ih.spine, hasLength(7));
      expect(quote(0, ih.spine[4]), zeroNat);
      expect(quote(0, ih.spine[5]), zeroNat);
      expect(prettyTerm(quote(1, infer(ctxWithF, quote(1, ih)))), 'Nat');
    });

    test(
      'indexed differing blocks pin suffixes and cross-member IH indices',
      () {
        final env = _elabAndCheck('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data T[A: Type] : A -> Type {
  tbase : (x: A) -> T A x;
  tsibling : (x: A) -> (n: Nat) -> F zero n -> T A x;
}
and data F[B: Nat] : Nat -> Type {
  fbase : (n: Nat) -> F B n;
  fsibling : (n: Nat) -> T Nat n -> F B n;
}
''');
        final ctx = env.toCtx();
        final block = <DataDecl>[env.lookupData('T')!, env.lookupData('F')!];
        final typeT = synthMutualRecursorType(block, 'T', const [null, null]);
        final typeF = synthMutualRecursorType(block, 'F', const [null, null]);
        const commonPrefix =
            '(P: (A: Type) -> (_a: A) -> T A _a -> Type) -> '
            '(Q: (B: Nat) -> (_b: Nat) -> F B _b -> Type) -> '
            '((A: Type) -> (x: A) -> P A x (tbase A x)) -> '
            '((A: Type) -> (x: A) -> (n: Nat) -> (_c: F zero n) -> '
            'Q zero n _c -> P A x (tsibling A x n _c)) -> '
            '((B: Nat) -> (n: Nat) -> Q B n (fbase B n)) -> '
            '((B: Nat) -> (n: Nat) -> (_d: T Nat n) -> P Nat n _d -> '
            'Q B n (fsibling B n _d)) -> ';
        expect(
          prettyTerm(typeT),
          '$commonPrefix(A: Type) -> (_e: A) -> (_f: T A _e) -> '
          'P A _e _f',
        );
        expect(
          prettyTerm(typeF),
          '$commonPrefix(B: Nat) -> (_e: Nat) -> (_f: F B _e) -> '
          'Q B _e _f',
        );
        expect(leadingDomains(typeT, 6), leadingDomains(typeF, 6));

        final headT = TMutualRec(
          <String>['T', 'F'],
          'T',
          const [null, null],
          <String>['tbase', 'tsibling', 'fbase', 'fsibling'],
        );
        final headF = TMutualRec(
          <String>['T', 'F'],
          'F',
          const [null, null],
          <String>['tbase', 'tsibling', 'fbase', 'fsibling'],
        );
        final pT = TLam(
          type0,
          TLam(
            TBound(0),
            TLam(TData('T', <Term>[const TBound(1), const TBound(0)]), natT),
          ),
          name: 'A',
        );
        final pF = TLam(
          natT,
          TLam(
            natT,
            TLam(TData('F', <Term>[const TBound(1), const TBound(0)]), natT),
          ),
          name: 'B',
        );
        final tbaseMethod = TLam(
          type0,
          TLam(const TBound(0), _zeroNat),
          name: 'A',
        );
        final tsiblingMethod = TLam(
          type0,
          TLam(
            const TBound(0),
            TLam(
              natT,
              TLam(
                TData('F', <Term>[zeroNat, const TBound(0)]),
                TLam(natT, _succ(const TBound(0)), name: 'ih'),
                name: 'f',
              ),
              name: 'n',
            ),
            name: 'x',
          ),
          name: 'A',
        );
        final fbaseMethod = TLam(natT, TLam(natT, _zeroNat));
        final fsiblingMethod = TLam(
          natT,
          TLam(
            natT,
            TLam(
              TData('T', <Term>[natT, const TBound(0)]),
              TLam(natT, _succ(const TBound(0)), name: 'ih'),
              name: 't',
            ),
            name: 'n',
          ),
          name: 'B',
        );
        final prefix = <Term>[
          pT,
          pF,
          tbaseMethod,
          tsiblingMethod,
          fbaseMethod,
          fsiblingMethod,
        ];
        final tCount = _apps(headT, <Term>[...prefix, natT, zeroNat]);
        final fCount = _apps(headF, <Term>[...prefix, zeroNat, zeroNat]);
        final tbase = TConstr('T', 'tbase', <Term>[natT, zeroNat]);
        final fbase = TConstr('F', 'fbase', <Term>[zeroNat, zeroNat]);
        final tsibling = TConstr('T', 'tsibling', <Term>[
          natT,
          zeroNat,
          zeroNat,
          fbase,
        ]);
        final fsibling = TConstr('F', 'fsibling', <Term>[
          zeroNat,
          zeroNat,
          tbase,
        ]);
        expect(_natCount(quote(0, eval(_apps(tCount, [tbase]), ctx.env))), 0);
        expect(_natCount(quote(0, eval(_apps(fCount, [fbase]), ctx.env))), 0);
        final tApplication = _apps(tCount, [tsibling]);
        final fApplication = _apps(fCount, [fsibling]);
        expect(_natCount(quote(0, eval(tApplication, ctx.env))), 1);
        expect(_natCount(quote(0, eval(fApplication, ctx.env))), 1);
        expect(prettyTerm(quote(0, infer(ctx, tApplication))), 'Nat');
        expect(prettyTerm(quote(0, infer(ctx, fApplication))), 'Nat');

        final ctxWithF = ctx.extend(
          eval(TData('F', <Term>[zeroNat, zeroNat]), ctx.env),
        );
        final neutralTsibling = TConstr('T', 'tsibling', <Term>[
          natT,
          zeroNat,
          zeroNat,
          const TBound(0),
        ]);
        final result = eval(_apps(tCount, [neutralTsibling]), ctxWithF.env);
        final ih = (result as VConstr).args.single as VMutualRec;
        expect(ih.spine, hasLength(9));
        expect(quote(0, ih.spine[6]), zeroNat);
        expect(quote(0, ih.spine[7]), zeroNat);
        expect(prettyTerm(quote(1, infer(ctxWithF, quote(1, ih)))), 'Nat');
      },
    );

    test('Pi-chain IH rebases sibling parameters and indices', () {
      final env = _elabAndCheck('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data D[A: Type] : Nat -> Type {
  dmk : (n: Nat) -> ((y: Nat) -> F n y) -> D A n;
}
and data F[B: Nat] : Nat -> Type {
  fmk : (n: Nat) -> F B n;
}
''');
      final ctx = env.toCtx();
      final block = <DataDecl>[env.lookupData('D')!, env.lookupData('F')!];
      final printed = prettyTerm(
        synthMutualRecursorType(block, 'D', const [null, null]),
      );
      expect(printed, contains('(y: Nat) -> F n y'));
      expect(printed, contains('(y: Nat) -> Q n y'));
      expect(printed, contains('P A n (dmk A n'));

      final headD = TMutualRec(
        <String>['D', 'F'],
        'D',
        const [null, null],
        <String>['dmk', 'fmk'],
      );
      final headF = TMutualRec(
        <String>['D', 'F'],
        'F',
        const [null, null],
        <String>['dmk', 'fmk'],
      );
      final pD = TLam(
        type0,
        TLam(
          natT,
          TLam(TData('D', <Term>[const TBound(1), const TBound(0)]), natT),
        ),
        name: 'A',
      );
      final pF = TLam(
        natT,
        TLam(
          natT,
          TLam(TData('F', <Term>[const TBound(1), const TBound(0)]), natT),
        ),
        name: 'B',
      );
      final fPi = TPi(
        natT,
        TData('F', <Term>[const TBound(1), const TBound(0)]),
        name: 'y',
      );
      final ihPi = TPi(natT, natT, name: 'y');
      final dmkMethod = TLam(
        type0,
        TLam(
          natT,
          TLam(
            fPi,
            TLam(ihPi, _succ(TApp(const TBound(0), zeroNat)), name: 'ih'),
            name: 'f',
          ),
          name: 'n',
        ),
        name: 'A',
      );
      final fmkMethod = TLam(
        natT,
        TLam(natT, _succ(const TBound(0))),
        name: 'B',
      );
      final prefix = <Term>[pD, pF, dmkMethod, fmkMethod];
      final dCount = _apps(headD, <Term>[...prefix, natT, zeroNat]);
      final fCount = _apps(headF, <Term>[...prefix, zeroNat, zeroNat]);
      final fTerm = TLam(
        natT,
        TConstr('F', 'fmk', <Term>[zeroNat, const TBound(0)]),
        name: 'y',
      );
      final dmk = TConstr('D', 'dmk', <Term>[natT, zeroNat, fTerm]);
      final fmk = TConstr('F', 'fmk', <Term>[zeroNat, zeroNat]);
      final application = _apps(dCount, [dmk]);
      expect(_natCount(quote(0, eval(application, ctx.env))), 2);
      expect(prettyTerm(quote(0, infer(ctx, application))), 'Nat');
      expect(_natCount(quote(0, eval(_apps(fCount, [fmk]), ctx.env))), 1);
      expect((eval(dCount, ctx.env) as VMutualRec).spine, hasLength(6));

      final closedFPi = TPi(
        natT,
        TData('F', <Term>[zeroNat, const TBound(0)]),
        name: 'y',
      );
      final ctxWithF = ctx.extend(eval(closedFPi, ctx.env));
      final neutralDmk = TConstr('D', 'dmk', <Term>[
        natT,
        zeroNat,
        const TBound(0),
      ]);
      final result = eval(_apps(dCount, [neutralDmk]), ctxWithF.env);
      final ih = (result as VConstr).args.single as VMutualRec;
      expect(ih.spine, hasLength(7));
      expect(quote(0, ih.spine[4]), zeroNat);
      expect(quote(0, ih.spine[5]), zeroNat);
      expect(prettyTerm(quote(1, infer(ctxWithF, quote(1, ih)))), 'Nat');
    });

    test('two recursive arguments keep first-IH-outermost order', () {
      final env = _elabAndCheck('''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data T[A: Type] : Type {
  tbase : T A;
  tpair : F zero -> F zero -> T A;
}
and data F[B: Nat] : Type {
  fbase : F B;
  fsibling : T Nat -> F B;
}
''');
      final ctx = env.toCtx();
      final branches = <String>['tbase', 'tpair', 'fbase', 'fsibling'];
      final headT = TMutualRec(
        <String>['T', 'F'],
        'T',
        const [null, null],
        branches,
      );
      final headF = TMutualRec(
        <String>['T', 'F'],
        'F',
        const [null, null],
        branches,
      );
      final pT = TLam(type0, TLam(tData(const TBound(0)), natT), name: 'A');
      final pF = TLam(natT, TLam(fData(const TBound(0)), natT), name: 'B');
      final tbaseMethod = TLam(type0, _zeroNat, name: 'A');
      final tpairMethod = TLam(
        type0,
        TLam(
          fData(zeroNat),
          TLam(
            fData(zeroNat),
            TLam(
              natT,
              TLam(natT, _succ(const TBound(0)), name: 'ih2'),
              name: 'ih1',
            ),
            name: 'f2',
          ),
          name: 'f1',
        ),
        name: 'A',
      );
      final fbaseMethod = TLam(natT, _zeroNat, name: 'B');
      final fSiblingMethod = TLam(
        natT,
        TLam(
          tData(natT),
          TLam(natT, _succ(const TBound(0)), name: 'ih'),
          name: 't',
        ),
        name: 'B',
      );
      final prefix = <Term>[
        pT,
        pF,
        tbaseMethod,
        tpairMethod,
        fbaseMethod,
        fSiblingMethod,
      ];
      final tCount = _apps(headT, <Term>[...prefix, natT]);
      final fCount = _apps(headF, <Term>[...prefix, zeroNat]);
      final tbase = tBase(natT);
      final fbase = fBase(zeroNat);
      Term tpair(Term f1, Term f2) =>
          TConstr('T', 'tpair', <Term>[natT, f1, f2]);
      Term fsibling(Term t) => fSibling(zeroNat, t);

      final f1 = fsibling(tbase);
      final t2 = tpair(fbase, f1);
      final f2 = fsibling(t2);
      final target = tpair(f1, f2);
      expect(_natCount(quote(0, eval(_apps(fCount, [f1]), ctx.env))), 1);
      expect(_natCount(quote(0, eval(_apps(tCount, [t2]), ctx.env))), 2);
      expect(_natCount(quote(0, eval(_apps(fCount, [f2]), ctx.env))), 3);
      final application = _apps(tCount, [target]);
      expect(_natCount(quote(0, eval(application, ctx.env))), 4);
      expect(prettyTerm(quote(0, infer(ctx, application))), 'Nat');
    });

    test('a 20,000-deep differing tower stays stack safe', () {
      final env = _elabAndCheck(basicProgram);
      final ctx = env.toCtx();
      const depth = 20000;
      Term tower = tBase(natT);
      for (var i = 0; i < depth; i++) {
        tower = i.isEven ? fSibling(zeroNat, tower) : tSibling(natT, tower);
      }
      final application = _apps(headT, <Term>[...basicPrefix, natT, tower]);
      expect(_natCount(quote(0, eval(application, ctx.env))), depth);
    });

    test('dependent motives produce the per-member equality result', () {
      final env = _elabAndCheck('''$basicProgram
data Eq[A: Type] : A -> A -> Prop {
  refl : (x: A) -> Eq A x x;
}
''');
      final ctx = env.toCtx();
      Term eq(Term carrier, Term value) =>
          TData('Eq', <Term>[carrier, value, value], levels: const [LLevel(0)]);
      Term refl(Term carrier, Term value) => TConstr(
        'Eq',
        'refl',
        <Term>[carrier, value],
        levels: const [LLevel(0)],
      );
      final branches = <String>['tbase', 'tsibling', 'fbase', 'fsibling'];
      final headT = TMutualRec(
        <String>['T', 'F'],
        'T',
        const <Term?>[TProp(), TProp()],
        branches,
      );
      final pT = TLam(
        type0,
        TLam(
          tData(const TBound(0)),
          eq(tData(const TBound(1)), const TBound(0)),
        ),
        name: 'A',
      );
      final pF = TLam(
        natT,
        TLam(
          fData(const TBound(0)),
          eq(fData(const TBound(1)), const TBound(0)),
        ),
        name: 'B',
      );
      final tbaseMethod = TLam(
        type0,
        refl(tData(const TBound(0)), tBase(const TBound(0))),
        name: 'A',
      );
      final tsiblingMethod = TLam(
        type0,
        TLam(
          fData(zeroNat),
          TLam(
            eq(fData(zeroNat), const TBound(0)),
            refl(
              tData(const TBound(2)),
              tSibling(const TBound(2), const TBound(1)),
            ),
            name: 'ih',
          ),
          name: 'x',
        ),
        name: 'A',
      );
      final fbaseMethod = TLam(
        natT,
        refl(fData(const TBound(0)), fBase(const TBound(0))),
        name: 'B',
      );
      final fsiblingMethod = TLam(
        natT,
        TLam(
          tData(natT),
          TLam(
            eq(tData(natT), const TBound(0)),
            refl(
              fData(const TBound(2)),
              fSibling(const TBound(2), const TBound(1)),
            ),
            name: 'ih',
          ),
          name: 't',
        ),
        name: 'B',
      );
      final prefix = <Term>[
        pT,
        pF,
        tbaseMethod,
        tsiblingMethod,
        fbaseMethod,
        fsiblingMethod,
      ];
      final value = tSibling(natT, fBase(zeroNat));
      final application = _apps(headT, <Term>[...prefix, natT, value]);
      final inferred = quote(0, infer(ctx, application)) as TData;
      expect(inferred.name, 'Eq');
      expect(inferred.args, hasLength(3));
      expect(prettyTerm(inferred.args[0]), 'T Nat');
      expect(prettyTerm(inferred.args[1]), prettyTerm(value));
      expect(prettyTerm(inferred.args[2]), prettyTerm(value));

      final reduced = quote(0, eval(application, ctx.env)) as TConstr;
      expect(reduced.dataName, 'Eq');
      expect(reduced.ctorName, 'refl');
      expect(reduced.args, hasLength(2));
      expect(prettyTerm(reduced.args[0]), 'T Nat');
      expect(prettyTerm(reduced.args[1]), prettyTerm(value));
    });

    test('differing blocks keep positivity and header-cycle diagnostics', () {
      expect(
        () => _elabAndCheck('''
data Nat : Type { zero : Nat; }
data T[A: Type] : Type {
  tbase : T A;
  bad : (F zero -> T A) -> T A;
}
and data F[B: Nat] : Type { fbase : F B; }
'''),
        throwsA(isA<PositivityViolation>()),
      );
      expect(
        () => _elabAndCheck('''
data Nat : Type { zero : Nat; }
data T[A: Type] : F zero -> Type {
  tmk : (x: F zero) -> T A x;
}
and data F[B: Nat] : T Nat -> Type {
  fmk : (x: T Nat) -> F B x;
}
'''),
        throwsA(isA<MutualHeaderCycle>()),
      );
    });

    test('valid differing blocks register data and emit combined heads', () {
      final env = _elabAndCheck('''
data Nat : Type { zero : Nat; }
data T[A: Type] : Type { tbase : T A; }
and data F[B: Nat] : Type { fbase : F B; }
''');
      expect(env.dataDecls.map((d) => d.name), ['Nat', 'T', 'F']);
      expect(env.bindings.map((b) => b.name), [
        'Nat.rec',
        'Nat.ind',
        'T.rec',
        'T.ind',
        'F.rec',
        'F.ind',
        'T.F.rec',
        'T.F.ind',
        'F.T.rec',
        'F.T.ind',
      ]);
      final block = <DataDecl>[env.lookupData('T')!, env.lookupData('F')!];
      final recSorts = <Term?>[null, null];
      final indSorts = <Term?>[const TProp(), const TProp()];
      for (final entry in [
        ('T.F.rec', 'T', recSorts),
        ('T.F.ind', 'T', indSorts),
        ('F.T.rec', 'F', recSorts),
        ('F.T.ind', 'F', indSorts),
      ]) {
        final binding = env.bindings.firstWhere((b) => b.name == entry.$1);
        expect(
          binding.type,
          synthMutualRecursorType(block, entry.$2, entry.$3),
        );
        expect(
          binding.term,
          TMutualRec(
            <String>['T', 'F'],
            entry.$2,
            entry.$3,
            <String>['tbase', 'fbase'],
          ),
        );
      }
    });
  });
}
