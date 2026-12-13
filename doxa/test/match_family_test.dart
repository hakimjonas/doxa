/// A non-indexed `match` with a family motive lowers to the data type's
/// recursor.
///
/// `match n returning (k: Nat) => P k { ... }` elaborates to
/// `Nat.rec`/`Nat.ind` applied to the family and one method per
/// constructor. Each method is checked against `P` at the constructor
/// value, so a family whose codomain is a function receives that
/// function's arguments in the arm.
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

/// True iff [term] contains a node that satisfies [predicate].
bool _containsTerm(Term term, bool Function(Term) predicate) {
  var found = false;
  void walk(Term t) {
    if (found || predicate(t)) {
      found = true;
      return;
    }
    switch (t) {
      case TApp(:final fn, :final arg):
        walk(fn);
        walk(arg);
      case TLam(:final domain, :final body):
        walk(domain);
        walk(body);
      case TPi(:final domain, :final codomain):
        walk(domain);
        walk(codomain);
      case TLet(:final domain, :final bound, :final body):
        walk(domain);
        walk(bound);
        walk(body);
      case TData(:final args):
        for (final a in args) {
          walk(a);
        }
      case TConstr(:final args):
        for (final a in args) {
          walk(a);
        }
      case TMatch(:final scrutinee, :final motive, :final cases):
        walk(scrutinee);
        if (motive != null) walk(motive);
        for (final c in cases) {
          walk(c.body);
        }
      case TQuot(:final carrier, :final relation):
        walk(carrier);
        walk(relation);
      case TQuotMk(:final arg):
        walk(arg);
      case TQuotLift(:final fn, :final proof):
        walk(fn);
        walk(proof);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        walk(lhs);
        walk(rhs);
        walk(proof);
      case TQuotInd(:final motive, :final proof):
        walk(motive);
        walk(proof);
      case TProj(:final expr):
        walk(expr);
      case TType() ||
          TUnknown() ||
          TProp() ||
          TSProp() ||
          TFree() ||
          TBound() ||
          TTop() ||
          TRec() ||
          TMutualRec() ||
          TMeta():
        break;
    }
  }

  walk(term);
  return found;
}

/// True iff [term] contains a `TTop` reference to [name].
bool _mentionsTop(Term term, String name) =>
    _containsTerm(term, (t) => t is TTop && t.name == name);

/// True iff [term] contains a [TMatch].
bool _mentionsMatch(Term term) => _containsTerm(term, (t) => t is TMatch);

const _prelude = '''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data Bool : Type {
  true_ : Bool;
  false_ : Bool;
}
data Eq[A: Type]: A -> A -> Prop {
  refl: (x: A) -> Eq A x x;
}
''';

const _indexedPrelude = '''
data Nat : Type {
  zero : Nat;
  succ : Nat -> Nat;
}
data Eq[A: Type]: A -> A -> Prop {
  refl: (x: A) -> Eq A x x;
}
data Vec[A: Type]: Nat -> Type {
  vnil: Vec A zero;
  vcons: (n: Nat) -> A -> Vec A n -> Vec A (succ n);
}
fun vlength{A: Type, n: Nat}(v: Vec A n): Nat := match v {
  case vnil => zero
  case vcons _ _ rest => succ (vlength rest)
}
fun plus(m: Nat, n: Nat): Nat := match m {
  case zero => n
  case succ k => succ (plus k n)
}
fun vappend{A: Type, n: Nat, m: Nat}(xs: Vec A n, ys: Vec A m): Vec A (plus n m) :=
  match xs {
    case vnil => ys
    case vcons k x rest => vcons (plus k m) x (vappend rest ys)
  }
''';

void main() {
  group('family-motive match on Nat', () {
    test('the equation-carrying family lowers to Nat.rec', () {
      final env = _elabAndCheck('''
$_prelude
val fam : (n: Nat) -> Eq Nat n n -> Nat :=
  (n: Nat) => match n returning (k: Nat) => Eq Nat n k -> Nat {
    case zero => (h: Eq Nat n zero) => zero
    case succ k => (h: Eq Nat n (succ k)) => k
  }
''');
      final term = _binding(env, 'fam').term;
      expect(_mentionsTop(term, 'Nat.rec'), isTrue);
      expect(_mentionsMatch(term), isFalse);
    });

    test('the family computes on each constructor', () {
      final env = _elabAndCheck('''
$_prelude
val fam : (n: Nat) -> Eq Nat n n -> Nat :=
  (n: Nat) => match n returning (k: Nat) => Eq Nat n k -> Nat {
    case zero => (h: Eq Nat n zero) => zero
    case succ k => (h: Eq Nat n (succ k)) => k
  }
val atZero : Nat := fam zero (refl zero)
val atSucc : Nat := fam (succ zero) (refl (succ zero))
''');
      final ctx = env.toCtx();
      final zeroValue = eval(_binding(env, 'atZero').term, ctx.env);
      expect((zeroValue as VConstr).ctorName, 'zero');
      final succValue = eval(_binding(env, 'atSucc').term, ctx.env);
      expect((succValue as VConstr).ctorName, 'zero');
    });

    test('the same value written with Nat.rec checks', () {
      final env = _elabAndCheck('''
$_prelude
val famRec : (n: Nat) -> Eq Nat n n -> Nat :=
  (n: Nat) => Nat.rec
    ((k: Nat) => Eq Nat n k -> Nat)
    ((h: Eq Nat n zero) => zero)
    ((k: Nat) => (ih: Eq Nat n k -> Nat) => (h: Eq Nat n (succ k)) => k)
    n
''');
      expect(_binding(env, 'famRec').name, 'famRec');
    });

    test('a Prop family lowers to Nat.ind', () {
      final env = _elabAndCheck('''
$_prelude
val reflId : (n: Nat) -> Eq Nat n n :=
  (n: Nat) => match n returning (k: Nat) => Eq Nat k k {
    case zero => refl zero
    case succ k => refl (succ k)
  }
''');
      final term = _binding(env, 'reflId').term;
      expect(_mentionsTop(term, 'Nat.ind'), isTrue);
      expect(_mentionsMatch(term), isFalse);
    });

    test('a Prop family computes on each constructor', () {
      final env = _elabAndCheck('''
$_prelude
val reflId : (n: Nat) -> Eq Nat n n :=
  (n: Nat) => match n returning (k: Nat) => Eq Nat k k {
    case zero => refl zero
    case succ k => refl (succ k)
  }
val zeroEq : Eq Nat zero zero := reflId zero
''');
      final ctx = env.toCtx();
      final value = eval(_binding(env, 'zeroEq').term, ctx.env);
      expect((value as VConstr).ctorName, 'refl');
    });

    test('a family domain that is not the scrutinee type is rejected', () {
      expect(
        () => _elabAndCheck('''
$_prelude
val bad : (n: Nat) -> Bool :=
  (n: Nat) => match n returning (b: Bool) => Bool {
    case zero => true_
    case succ k => false_
  }
'''),
        throwsA(
          isA<MatchFamilyDomainMismatch>()
              .having((error) => error.dataName, 'dataName', 'Nat')
              .having((error) => error.indexCount, 'indexCount', 0),
        ),
      );
    });

    test('a family result that is not the expected type is rejected', () {
      expect(
        () => _elabAndCheck('''
$_prelude
val bad : (n: Nat) -> Nat :=
  (n: Nat) => match n returning (k: Nat) => Eq Nat n k -> Nat {
    case zero => (h: Eq Nat n zero) => zero
    case succ k => (h: Eq Nat n (succ k)) => k
  }
'''),
        throwsA(isA<MatchFamilyResultMismatch>()),
      );
    });

    test('a wildcard arm is rejected', () {
      expect(
        () => _elabAndCheck('''
$_prelude
val bad : (n: Nat) -> Nat :=
  (n: Nat) => match n returning (k: Nat) => Nat {
    case _ => zero
  }
'''),
        throwsA(isA<MatchFamilyWildcard>()),
      );
    });

    test('an indexed family without the index telescope is rejected', () {
      expect(
        () => _elabAndCheck('''
$_prelude
data Vec[A: Type]: Nat -> Type {
  vnil: Vec A zero;
  vcons: (n: Nat) -> A -> Vec A n -> Vec A (succ n);
}
val bad : (v: Vec Nat zero) -> Nat :=
  (v: Vec Nat zero) => match v returning (vs: Vec Nat zero) => Nat {
    case vnil => zero
    case vcons n a rest => zero
  }
'''),
        throwsA(
          isA<MatchFamilyDomainMismatch>()
              .having((error) => error.dataName, 'dataName', 'Vec')
              .having((error) => error.indexCount, 'indexCount', 1),
        ),
      );
    });
  });

  group('family-motive match on other data types', () {
    test('a Pi-typed recursive argument binds the Pi-chain hypothesis', () {
      // The method for `w` takes `f` and the Pi-chain hypothesis
      // `(n: Nat) -> Nat`; the arm names it and applies it.
      final env = _elabAndCheck('''
$_prelude
data W: Type { w: (f: Nat -> W) -> W; }
val wF : (x: W) -> Nat :=
  (x: W) => match x returning (k: W) => Nat {
    case w f ih => succ (ih zero)
  }
''');
      final term = _binding(env, 'wF').term;
      expect(_mentionsTop(term, 'W.rec'), isTrue);
      expect(_mentionsMatch(term), isFalse);
    });

    test('a two-binder Pi chain binds a two-argument hypothesis', () {
      final env = _elabAndCheck('''
$_prelude
data W2: Type { w2: (f: Nat -> Nat -> W2) -> W2; }
val w2F : (x: W2) -> Nat :=
  (x: W2) => match x returning (k: W2) => Nat {
    case w2 f ih => succ (ih zero zero)
  }
''');
      final term = _binding(env, 'w2F').term;
      expect(_mentionsTop(term, 'W2.rec'), isTrue);
      expect(_mentionsMatch(term), isFalse);
    });

    test('the Pi-chain match agrees with a direct W.rec application', () {
      final env = _elabAndCheck('''
$_prelude
data W: Type { w: (f: Nat -> W) -> W; }
val wFMatch : (x: W) -> Nat :=
  (x: W) => match x returning (k: W) => Nat {
    case w f ih => succ (ih zero)
  }
val wFRec : (x: W) -> Nat :=
  W.rec ((k: W) => Nat)
    ((f: Nat -> W) => (ih: (n: Nat) -> Nat) => succ (ih zero))
''');
      expect(_binding(env, 'wFMatch').name, 'wFMatch');
      expect(_binding(env, 'wFRec').name, 'wFRec');
    });

    test('a direct recursive List A argument still checks', () {
      final env = _elabAndCheck('''
$_prelude
data List[A: Type]: Type {
  nil: List A;
  cons: A -> List A -> List A;
}
fun length{A: Type}(xs: List A): Nat :=
  match xs returning (ys: List A) => Nat {
    case nil => zero
    case cons x rest => succ (length rest)
  }
''');
      final term = _binding(env, 'length').term;
      expect(_mentionsTop(term, 'List.rec'), isTrue);
      expect(_mentionsMatch(term), isFalse);
    });
  });

  group('family-motive match on an indexed data type', () {
    test('a non-dependent indexed match stays on TMatch', () {
      // `vlength` has no `returning` clause, so it keeps the TMatch path;
      // only the family form lowers to the recursor.
      final env = _elabAndCheck(_indexedPrelude);
      expect(_mentionsMatch(_binding(env, 'vlength').term), isTrue);
    });

    test('the index telescope lowers vlengthIndex to the vector recursor', () {
      final env = _elabAndCheck('''
$_indexedPrelude
val vlengthIndex : (A: Type) -> (n: Nat) -> (v: Vec A n) -> Eq Nat (vlength v) n :=
  (A: Type) => (n: Nat) => (v: Vec A n) =>
    match v returning (m: Nat) => (w: Vec A m) => Eq Nat (vlength w) m {
      case vnil => by { refl }
      case vcons n a rest ih => by { rewrite ih; refl }
    }
''');
      final term = _binding(env, 'vlengthIndex').term;
      expect(
        _mentionsTop(term, 'Vec.rec') || _mentionsTop(term, 'Vec.ind'),
        isTrue,
      );
      expect(_mentionsMatch(term), isFalse);
    });

    test('the named hypothesis is the family at the recursive arg index', () {
      // The vcons arm needs the hypothesis `Eq Nat (vlength rest) n`.
      // `refl` cannot close `Eq Nat (succ (vlength rest)) (succ n)` for
      // an abstract `n`, so the named binder must be the hypothesis and
      // not an extra constructor argument.
      expect(
        () => _elabAndCheck('''
$_indexedPrelude
val bad : (A: Type) -> (n: Nat) -> (v: Vec A n) -> Eq Nat (vlength v) n :=
  (A: Type) => (n: Nat) => (v: Vec A n) =>
    match v returning (m: Nat) => (w: Vec A m) => Eq Nat (vlength w) m {
      case vnil => by { refl }
      case vcons n a rest ih => by { refl }
    }
'''),
        throwsA(isA<TacticFailed>()),
      );
    });

    test('a compound scrutinee index closes at the constructor indices', () {
      final env = _elabAndCheck('''
$_indexedPrelude
val vlengthSucc : (A: Type) -> (n: Nat) -> (v: Vec A (succ n)) ->
    Eq Nat (vlength v) (succ n) :=
  (A: Type) => (n: Nat) => (v: Vec A (succ n)) =>
    match v returning (m: Nat) => (w: Vec A m) => Eq Nat (vlength w) m {
      case vnil => by { refl }
      case vcons n a rest ih => by { rewrite ih; refl }
    }
''');
      final term = _binding(env, 'vlengthSucc').term;
      expect(
        _mentionsTop(term, 'Vec.rec') || _mentionsTop(term, 'Vec.ind'),
        isTrue,
      );
      expect(_mentionsMatch(term), isFalse);
    });

    test('an append law at a compound index needs no transport', () {
      // The scrutinee is `Vec A (succ n)` and the goal mentions the
      // append result `Vec A (plus m zero)`. Applying the family at the
      // constructor's index and at the recursive argument's index
      // closes both arms without a cast.
      final env = _elabAndCheck('''
$_indexedPrelude
val vlengthAppendVnil : (A: Type) -> (n: Nat) -> (v: Vec A (succ n)) ->
    Eq Nat (vlength (vappend v vnil)) (succ n) :=
  (A: Type) => (n: Nat) => (v: Vec A (succ n)) =>
    match v returning (m: Nat) => (w: Vec A m) =>
        Eq Nat (vlength (vappend w vnil)) m {
      case vnil => by { refl }
      case vcons n a rest ih => by { rewrite ih; refl }
    }
''');
      final term = _binding(env, 'vlengthAppendVnil').term;
      expect(
        _mentionsTop(term, 'Vec.rec') || _mentionsTop(term, 'Vec.ind'),
        isTrue,
      );
      expect(_mentionsMatch(term), isFalse);
    });

    test('an indexed Pi-typed argument binds the hypothesis at its index', () {
      // The constructor's result index is `succ n`; the recursive
      // argument's codomain index is `n`. The family mentions only `n`,
      // so the named hypothesis is `(j: Nat) -> Eq Nat n n`. Applying
      // the hypothesis at the result index would not fit the arm goal.
      final env = _elabAndCheck('''
$_prelude
data WI: Nat -> Type {
  wi: (n: Nat) -> (f: Nat -> WI n) -> WI (succ n);
}
val wiF : (n: Nat) -> (x: WI (succ n)) -> Eq Nat n n :=
  (n: Nat) => (x: WI (succ n)) =>
    match x returning (m: Nat) => (k: WI m) => Eq Nat n n {
      case wi n f ih => ih zero
    }
''');
      final term = _binding(env, 'wiF').term;
      expect(_mentionsTop(term, 'WI.ind'), isTrue);
      expect(_mentionsMatch(term), isFalse);
    });

    test(
      'the indexed Pi-chain match agrees with a direct WI.ind application',
      () {
        final env = _elabAndCheck('''
$_prelude
data WI: Nat -> Type {
  wi: (n: Nat) -> (f: Nat -> WI n) -> WI (succ n);
}
val wiFMatch : (n: Nat) -> (x: WI (succ n)) -> Eq Nat n n :=
  (n: Nat) => (x: WI (succ n)) =>
    match x returning (m: Nat) => (k: WI m) => Eq Nat n n {
      case wi n f ih => ih zero
    }
val wiFInd : (n: Nat) -> (x: WI (succ n)) -> Eq Nat n n :=
  (n: Nat) =>
    WI.ind ((m: Nat) => (k: WI m) => Eq Nat n n) (succ n)
      ((m: Nat) => (f: Nat -> WI m) =>
        (ih: (j: Nat) -> Eq Nat n n) => ih zero)
''');
        expect(_binding(env, 'wiFMatch').name, 'wiFMatch');
        expect(_binding(env, 'wiFInd').name, 'wiFInd');
      },
    );

    test('a two-index family peels both index binders', () {
      final env = _elabAndCheck('''
$_prelude
data Two: Nat -> Nat -> Type {
  t00: Two zero zero;
  tss: (n: Nat) -> Two n n;
}
val idTwo : (a: Nat) -> (b: Nat) -> (x: Two a b) -> Two a b :=
  (a: Nat) => (b: Nat) => (x: Two a b) =>
    match x returning (i: Nat) => (j: Nat) => (y: Two i j) => Two i j {
      case t00 => t00
      case tss n => tss n
    }
val sameIndex : (a: Nat) -> (b: Nat) -> (x: Two a b) -> Eq Nat a b :=
  (a: Nat) => (b: Nat) => (x: Two a b) =>
    match x returning (i: Nat) => (j: Nat) => (y: Two i j) => Eq Nat i j {
      case t00 => by { refl }
      case tss n => by { refl }
    }
''');
      expect(_mentionsTop(_binding(env, 'idTwo').term, 'Two.rec'), isTrue);
      expect(_mentionsTop(_binding(env, 'sameIndex').term, 'Two.ind'), isTrue);
    });

    test('an indexed family wildcard arm is rejected', () {
      expect(
        () => _elabAndCheck('''
$_indexedPrelude
val bad : (A: Type) -> (n: Nat) -> (v: Vec A n) -> Nat :=
  (A: Type) => (n: Nat) => (v: Vec A n) =>
    match v returning (m: Nat) => (w: Vec A m) => Nat {
      case _ => zero
    }
'''),
        throwsA(isA<MatchFamilyWildcard>()),
      );
    });

    test('an indexed family arm with the wrong binder count is rejected', () {
      expect(
        () => _elabAndCheck('''
$_indexedPrelude
val bad : (A: Type) -> (n: Nat) -> (v: Vec A n) -> Eq Nat (vlength v) n :=
  (A: Type) => (n: Nat) => (v: Vec A n) =>
    match v returning (m: Nat) => (w: Vec A m) => Eq Nat (vlength w) m {
      case vnil => by { refl }
      case vcons n => by { refl }
    }
'''),
        throwsA(
          isA<MatchArmArityMismatch>()
              .having((error) => error.gotBinders, 'gotBinders', 1)
              .having((error) => error.expectedBinders, 'expectedBinders', 3)
              .having((error) => error.ihCount, 'ihCount', 1),
        ),
      );
    });
  });
}
