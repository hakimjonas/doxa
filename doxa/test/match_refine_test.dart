/// Kernel match refinement: hypotheses and Pi-returning expected types.
library;

import 'package:doxa/src/check.dart' show TypeMismatch;
import 'package:doxa/src/elab.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

/// Parse a program, asserting success.
SProgram pp(String input) {
  final r = parseProgram(input);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

const _prelude = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
data Eq[A: Type]: A -> A -> Prop {
  refl: (x: A) -> Eq A x x;
}
''';

const _parameterizedPrelude = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
data Eq[A: Type]: A -> A -> Prop {
  refl: (x: A) -> Eq A x x;
}
data Box[A: Type]: Type { mkBox: A -> Box A; }
data Vec[A: Type]: Nat -> Type {
  vnil: Vec A zero;
  vcons: (n: Nat) -> A -> Vec A n -> Vec A (succ n);
}
''';

/// True iff [term] contains a node that satisfies [predicate].
bool _containsTerm(Term term, bool Function(Term) predicate) {
  final work = <Term>[term];
  while (work.isNotEmpty) {
    final current = work.removeLast();
    if (predicate(current)) return true;
    switch (current) {
      case TApp(:final fn, :final arg):
        work.add(fn);
        work.add(arg);
      case TLam(:final domain, :final body):
        work.add(domain);
        work.add(body);
      case TPi(:final domain, :final codomain):
        work.add(domain);
        work.add(codomain);
      case TLet(:final domain, :final bound, :final body):
        work.add(domain);
        work.add(bound);
        work.add(body);
      case TData(:final args):
        work.addAll(args);
      case TConstr(:final args):
        work.addAll(args);
      case TMatch(:final scrutinee, :final motive, :final cases):
        work.add(scrutinee);
        if (motive != null) work.add(motive);
        for (final c in cases) {
          work.add(c.body);
        }
      case TQuot(:final carrier, :final relation):
        work.add(carrier);
        work.add(relation);
      case TQuotMk(:final arg):
        work.add(arg);
      case TQuotLift(:final fn, :final proof):
        work.add(fn);
        work.add(proof);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        work.add(lhs);
        work.add(rhs);
        work.add(proof);
      case TQuotInd(:final motive, :final proof):
        work.add(motive);
        work.add(proof);
      case TProj(:final expr):
        work.add(expr);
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
  return false;
}

bool _mentionsMatch(Term term) => _containsTerm(term, (t) => t is TMatch);
bool _mentionsTop(Term term, String name) =>
    _containsTerm(term, (t) => t is TTop && t.name == name);

TopBinding _binding(TopEnv env, String name) =>
    env.bindings.firstWhere((b) => b.name == name);

void main() {
  group('kernel match refinement', () {
    test('a local hypothesis is refined with the scrutinee', () {
      final env = checkProgram(
        pp('''
$_prelude
fun f(m: Nat, h: Eq Nat m m): Eq Nat m m := match m returning (Eq Nat m m) {
  case zero => h
  case succ k => h
}
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('f'));
    });

    test('a Pi-returning arm body is refined with the scrutinee', () {
      final env = checkProgram(
        pp('''
$_prelude
fun f(m: Nat): (h: Eq Nat m m) -> Eq Nat m m :=
  match m returning ((h: Eq Nat m m) -> Eq Nat m m) {
    case zero => (h: Eq Nat zero zero) => h
    case succ k => (h: Eq Nat (succ k) (succ k)) => h
  }
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('f'));
    });

    test('a Pi-typed hypothesis is refined with the scrutinee', () {
      final env = checkProgram(
        pp('''
$_prelude
fun f(m: Nat, h: (x: Nat) -> Eq Nat m x): (x: Nat) -> Eq Nat m x :=
  match m returning ((x: Nat) -> Eq Nat m x) {
    case zero => (x: Nat) => h x
    case succ k => (x: Nat) => h x
  }
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('f'));
    });

    test('a nested-Pi hypothesis is refined with the scrutinee', () {
      final env = checkProgram(
        pp('''
$_prelude
fun f(m: Nat, h: (x: Nat) -> (y: Nat) -> Eq Nat m y): (x: Nat) -> (y: Nat) -> Eq Nat m y :=
  match m returning ((x: Nat) -> (y: Nat) -> Eq Nat m y) {
    case zero => (x: Nat) => (y: Nat) => h x y
    case succ k => (x: Nat) => (y: Nat) => h x y
  }
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('f'));
    });

    test('a data-valued stuck application is refined with the scrutinee', () {
      final env = checkProgram(
        pp('''
$_prelude
fun h(b: Bool, m: Nat): Nat := match b {
  case true_ => m
  case false_ => zero
}

val t: (b: Bool) -> (m: Nat) -> Eq Nat (h b m) (h b zero) -> Eq Nat (h b m) (h b zero) :=
  (b: Bool) => (m: Nat) => (p: Eq Nat (h b m) (h b zero)) => match m {
    case zero => refl (h b zero)
    case succ m_ => p
  }
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('t'));
    });

    test('the fuel skeleton G/hG shape checks', () {
      final env = checkProgram(
        pp('''
$_prelude
fun leq(m: Nat, n: Nat): Bool := match m {
  case zero => true_
  case succ m_ => match n {
    case zero => false_
    case succ n_ => leq m_ n_
  }
}

val gShape: (G1: Nat) -> (hG: Eq Bool (succ zero <= G1) true_) -> Eq Nat zero zero :=
  (G1: Nat) => (hG: Eq Bool (succ zero <= G1) true_) =>
    (match G1 returning ((hG2: Eq Bool (succ zero <= G1) true_) -> Eq Nat zero zero) {
      case zero => (hG0: Eq Bool (succ zero <= zero) true_) => refl zero
      case succ G_ => (hG2: Eq Bool (succ zero <= succ G_) true_) => refl zero
    }) hG
'''),
      );
      expect(env.bindings.map((b) => b.name), contains('gShape'));
    });

    test('a parameterized constant-type match refines the scrutinee with '
        'data parameters', () {
      final env = checkProgram(
        pp('''
$_parameterizedPrelude
val sameBox: (A: Type) -> (b: Box A) -> Eq (Box A) b b :=
  (A: Type) => (b: Box A) =>
    match b returning (Eq (Box A) b b) {
      case mkBox x => refl (mkBox x)
    }
'''),
      );
      final term = _binding(env, 'sameBox').term;
      expect(_mentionsMatch(term), isTrue);
      expect(_mentionsTop(term, 'Box.rec'), isFalse);
      expect(_mentionsTop(term, 'Box.ind'), isFalse);
    });

    test('a parameterized Pi-returning match refines the arm binder', () {
      final env = checkProgram(
        pp('''
$_parameterizedPrelude
val piBox: (A: Type) -> (b: Box A) ->
    ((h: Eq (Box A) b b) -> Eq (Box A) b b) :=
  (A: Type) => (b: Box A) =>
    match b returning ((h: Eq (Box A) b b) -> Eq (Box A) b b) {
      case mkBox x => (h: Eq (Box A) (mkBox x) (mkBox x)) => h
    }
'''),
      );
      final term = _binding(env, 'piBox').term;
      expect(_mentionsMatch(term), isTrue);
      expect(_mentionsTop(term, 'Box.rec'), isFalse);
      expect(_mentionsTop(term, 'Box.ind'), isFalse);
    });

    test('a parameterized outer hypothesis is refined with the constructor '
        'value', () {
      final env = checkProgram(
        pp('''
$_parameterizedPrelude
val sameBoxHyp:
    (A: Type) -> (b: Box A) -> (h: Eq (Box A) b b) -> Eq (Box A) b b :=
  (A: Type) => (b: Box A) => (h: Eq (Box A) b b) =>
    match b returning (Eq (Box A) b b) {
      case mkBox x => h
    }
'''),
      );
      expect(_mentionsMatch(_binding(env, 'sameBoxHyp').term), isTrue);
    });

    test(
      'an indexed constant-type match refines indices and the scrutinee',
      () {
        final env = checkProgram(
          pp('''
$_parameterizedPrelude
val sameVec: (A: Type) -> (n: Nat) -> (v: Vec A n) -> Eq (Vec A n) v v :=
  (A: Type) => (n: Nat) => (v: Vec A n) =>
    match v returning (Eq (Vec A n) v v) {
      case vnil => refl vnil
      case vcons k a rest => refl (vcons k a rest)
    }
'''),
        );
        final term = _binding(env, 'sameVec').term;
        expect(_mentionsMatch(term), isTrue);
        expect(_mentionsTop(term, 'Vec.rec'), isFalse);
        expect(_mentionsTop(term, 'Vec.ind'), isFalse);
      },
    );

    test('an indexed Pi-returning match refines the arm binder', () {
      final env = checkProgram(
        pp('''
$_parameterizedPrelude
val piVec: (A: Type) -> (n: Nat) -> (v: Vec A n) ->
    ((h: Eq (Vec A n) v v) -> Eq (Vec A n) v v) :=
  (A: Type) => (n: Nat) => (v: Vec A n) =>
    match v returning ((h: Eq (Vec A n) v v) -> Eq (Vec A n) v v) {
      case vnil => (h: Eq (Vec A zero) vnil vnil) => h
      case vcons k a rest =>
        (h: Eq (Vec A (succ k)) (vcons k a rest) (vcons k a rest)) => h
    }
'''),
      );
      final term = _binding(env, 'piVec').term;
      expect(_mentionsMatch(term), isTrue);
      expect(_mentionsTop(term, 'Vec.rec'), isFalse);
      expect(_mentionsTop(term, 'Vec.ind'), isFalse);
    });

    test(
      'indexed hypotheses refine the scrutinee and its index in both arms',
      () {
        final env = checkProgram(
          pp('''
$_parameterizedPrelude
val hypVec: (A: Type) -> (n: Nat) -> (v: Vec A n) ->
    (h: Eq (Vec A n) v v) -> Eq (Vec A n) v v :=
  (A: Type) => (n: Nat) => (v: Vec A n) => (h: Eq (Vec A n) v v) =>
    match v returning (Eq (Vec A n) v v) {
      case vnil => h
      case vcons k a rest => h
    }
val hypIndex: (A: Type) -> (n: Nat) -> (v: Vec A n) ->
    (h: Eq Nat n n) -> Eq Nat n n :=
  (A: Type) => (n: Nat) => (v: Vec A n) => (h: Eq Nat n n) =>
    match v returning (Eq Nat n n) {
      case vnil => h
      case vcons k a rest => h
    }
'''),
        );
        expect(_mentionsMatch(_binding(env, 'hypVec').term), isTrue);
        expect(_mentionsMatch(_binding(env, 'hypIndex').term), isTrue);
        expect(_mentionsTop(_binding(env, 'hypVec').term, 'Vec.rec'), isFalse);
        expect(
          _mentionsTop(_binding(env, 'hypIndex').term, 'Vec.ind'),
          isFalse,
        );
      },
    );

    test('a wrong indexed constant arm keeps its inner span', () {
      const src = '''
$_parameterizedPrelude
val badVec: (A: Type) -> (n: Nat) -> (v: Vec A n) -> Eq (Vec A n) v v :=
  (A: Type) => (n: Nat) => (v: Vec A n) =>
    match v returning (Eq (Vec A n) v v) {
      case vnil => zero
      case vcons k a rest => refl (vcons k a rest)
    }
''';
      TypeMismatch? caught;
      try {
        checkProgram(pp(src));
      } on TypeMismatch catch (e) {
        caught = e;
      }
      expect(caught, isNotNull, reason: 'expected a TypeMismatch');
      final badStart = src.indexOf('=> zero') + '=> '.length;
      expect(caught!.span, isNotNull);
      expect(caught.span!.start, badStart);
      expect(caught.span!.end, badStart + 'zero'.length);
    });

    test('a wrong Pi-returning arm keeps its inner span', () {
      const src = '''
$_parameterizedPrelude
val badPi: (A: Type) -> (b: Box A) ->
    ((h: Eq (Box A) b b) -> Eq (Box A) b b) :=
  (A: Type) => (b: Box A) =>
    match b returning ((h: Eq (Box A) b b) -> Eq (Box A) b b) {
      case mkBox x => (h: Nat) => h
    }
''';
      TypeMismatch? caught;
      try {
        checkProgram(pp(src));
      } on TypeMismatch catch (e) {
        caught = e;
      }
      expect(caught, isNotNull, reason: 'expected a TypeMismatch');
      final badStart = src.indexOf('(h: Nat) => h');
      expect(caught!.span, isNotNull);
      expect(caught.span!.start, badStart);
    });

    test('a dependent parameter refines with the scrutinee index', () {
      final env = checkProgram(
        pp('''
$_parameterizedPrelude
data T: Nat -> Type {
  tZero: T zero;
  tSucc: (n: Nat) -> T n -> T (succ n);
}
val sameMatrix: (n: Nat) -> (v: Vec (Vec Nat n) n) ->
    Eq (Vec (Vec Nat n) n) v v :=
  (n: Nat) => (v: Vec (Vec Nat n) n) =>
    match v returning (Eq (Vec (Vec Nat n) n) v v) {
      case vnil => refl vnil
      case vcons k a rest => refl (vcons k a rest)
    }
val sameDep: (n: Nat) -> (v: Vec (T n) n) -> Eq (Vec (T n) n) v v :=
  (n: Nat) => (v: Vec (T n) n) =>
    match v returning (Eq (Vec (T n) n) v v) {
      case vnil => refl vnil
      case vcons k a rest => refl (vcons k a rest)
    }
val control: (n: Nat) -> (v: Vec Nat n) -> Eq (Vec Nat n) v v :=
  (n: Nat) => (v: Vec Nat n) =>
    match v returning (Eq (Vec Nat n) v v) {
      case vnil => refl vnil
      case vcons k a rest => refl (vcons k a rest)
    }
'''),
      );
      for (final name in ['sameMatrix', 'sameDep', 'control']) {
        final term = _binding(env, name).term;
        expect(_mentionsMatch(term), isTrue, reason: name);
        expect(_mentionsTop(term, 'Vec.rec'), isFalse, reason: name);
        expect(_mentionsTop(term, 'Vec.ind'), isFalse, reason: name);
      }
    });

    test('a dependent-parameter Pi-returning match refines the arm binder', () {
      final env = checkProgram(
        pp('''
$_parameterizedPrelude
val piMatrix: (n: Nat) -> (v: Vec (Vec Nat n) n) ->
    ((h: Eq (Vec (Vec Nat n) n) v v) ->
        Eq (Vec (Vec Nat n) n) v v) :=
  (n: Nat) => (v: Vec (Vec Nat n) n) =>
    match v returning ((h: Eq (Vec (Vec Nat n) n) v v) ->
        Eq (Vec (Vec Nat n) n) v v) {
      case vnil =>
        (h: Eq (Vec (Vec Nat zero) zero) vnil vnil) => h
      case vcons k a rest =>
        (h: Eq (Vec (Vec Nat (succ k)) (succ k))
            (vcons k a rest) (vcons k a rest)) => h
    }
'''),
      );
      final term = _binding(env, 'piMatrix').term;
      expect(_mentionsMatch(term), isTrue);
      expect(_mentionsTop(term, 'Vec.rec'), isFalse);
      expect(_mentionsTop(term, 'Vec.ind'), isFalse);
    });

    test('a dependent-parameter hypothesis refines with the scrutinee', () {
      final env = checkProgram(
        pp('''
$_parameterizedPrelude
val hypMatrix: (n: Nat) -> (v: Vec (Vec Nat n) n) ->
    (h: Eq (Vec (Vec Nat n) n) v v) ->
    Eq (Vec (Vec Nat n) n) v v :=
  (n: Nat) => (v: Vec (Vec Nat n) n) =>
  (h: Eq (Vec (Vec Nat n) n) v v) =>
    match v returning (Eq (Vec (Vec Nat n) n) v v) {
      case vnil => h
      case vcons k a rest => h
    }
'''),
      );
      expect(_mentionsMatch(_binding(env, 'hypMatrix').term), isTrue);
    });

    test('wildcard and named index binders refine a hypothesis', () {
      final env = checkProgram(
        pp('''
$_parameterizedPrelude
val wildHyp: (A: Type) -> (n: Nat) -> (v: Vec A n) ->
    (h: Eq Nat n n) -> Eq Nat n n :=
  (A: Type) => (n: Nat) => (v: Vec A n) => (h: Eq Nat n n) =>
    match v returning (Eq Nat n n) {
      case vnil => h
      case vcons _ _ rest => h
    }
val namedHyp: (A: Type) -> (n: Nat) -> (v: Vec A n) ->
    (h: Eq Nat n n) -> Eq Nat n n :=
  (A: Type) => (n: Nat) => (v: Vec A n) => (h: Eq Nat n n) =>
    match v returning (Eq Nat n n) {
      case vnil => h
      case vcons k_ _ rest => h
    }
'''),
      );
      expect(_mentionsMatch(_binding(env, 'wildHyp').term), isTrue);
      expect(_mentionsMatch(_binding(env, 'namedHyp').term), isTrue);
    });

    test('a direct wildcard result index keeps the outer index in a '
        'hypothesis', () {
      const namedSrc = '''
$_parameterizedPrelude
data Idx: Nat -> Type {
  mkIdx: (k: Nat) -> Idx k;
}
val named: (n: Nat) -> (v: Idx n) -> (h: Eq Nat n n) -> Eq Nat n n :=
  (n: Nat) => (v: Idx n) => (h: Eq Nat n n) =>
    match v returning (Eq Nat n n) {
      case mkIdx k_ => h
    }
''';
      expect(
        _mentionsMatch(_binding(checkProgram(pp(namedSrc)), 'named').term),
        isTrue,
      );
      const wildSrc = '''
$_parameterizedPrelude
data Idx: Nat -> Type {
  mkIdx: (k: Nat) -> Idx k;
}
val wild: (n: Nat) -> (v: Idx n) -> (h: Eq Nat n n) -> Eq Nat n n :=
  (n: Nat) => (v: Idx n) => (h: Eq Nat n n) =>
    match v returning (Eq Nat n n) {
      case mkIdx _ => h
    }
''';
      expect(() => checkProgram(pp(wildSrc)), throwsA(isA<TypeMismatch>()));
    });
  });
}
