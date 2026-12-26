/// Named `decreasing_by` arms, direct proof-block self-reference rejection,
/// and general n-ary Nat lexicographic encoding tests.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa/src/parse.dart' show parseProgram;
import 'package:doxa/src/source.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa_tooling/src/format.dart' show formatSource;
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

import '../bin/doxa.dart' show checkSource;

class _BufferedSink implements IOSink {
  final StringBuffer _buffer = StringBuffer();

  @override
  void write(Object? obj) {
    _buffer.write(obj);
  }

  @override
  void writeln([Object? obj = '']) {
    _buffer.writeln(obj);
  }

  @override
  void writeAll(Iterable<dynamic> objects, [String sep = '']) {
    _buffer.writeAll(objects, sep);
  }

  @override
  void writeCharCode(int charCode) {
    _buffer.writeCharCode(charCode);
  }

  @override
  String toString() => _buffer.toString();
  @override
  Encoding encoding = utf8;
  @override
  void add(List<int> data) {}
  @override
  void addError(Object error, [StackTrace? st]) {}
  @override
  Future<dynamic> addStream(Stream<List<int>> stream) async {}
  @override
  Future<dynamic> close() async {}
  @override
  Future<dynamic> get done => Future.value();
  @override
  Future<dynamic> flush() async {}
}

({int code, String stdout, String stderr}) _run(String src) {
  final source = SourceFile(filename: 'test.doxa', text: src);
  final out = _BufferedSink();
  final err = _BufferedSink();
  final code = checkSource(source, out: out, err: err);
  return (code: code, stdout: out.toString(), stderr: err.toString());
}

const String _proofImports = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
import "../doxa_stdlib/lib/stdlib/measureLemmas.doxa"
''';

void main() {
  group('named decreasing_by arms', () {
    test('multiple call sites select their named arms and compute', () {
      final r = _run('''
$_proofImports
fun pair(m: Nat): Nat
  decreases (m)
  decreasing_by {
    call_1 => exact ltTrans m__ (succ m__) (succ (succ m__)) (ltSucc m__) (ltSucc (succ m__))
    | call_2 => exact ltSucc (succ m__)
  } := match m {
  case zero => zero
  case succ m_ => match m_ {
    case zero => zero
    case succ m__ => plus (succ (pair m__)) (pair m_)
  }
}

val two: Nat := succ (succ zero)
val one: Nat := succ zero
val pair_two: Eq Nat (pair two) one := refl one
''');
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('labelled arms may appear in any order', () {
      final r = _run('''
$_proofImports
fun pair(m: Nat): Nat
  decreases (m)
  decreasing_by {
    call_2 => exact ltSucc (succ m__)
    | call_1 => exact ltTrans m__ (succ m__) (succ (succ m__)) (ltSucc m__) (ltSucc (succ m__))
  } := match m {
  case zero => zero
  case succ m_ => match m_ {
    case zero => zero
    case succ m__ => plus (succ (pair m__)) (pair m_)
  }
}

val two: Nat := succ (succ zero)
val one: Nat := succ zero
val pair_two: Eq Nat (pair two) one := refl one
''');
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('a wrong named arm reports DecreasesProofFailed with call_N', () {
      final r = _run('''
$_proofImports
fun pair(m: Nat): Nat
  decreases (m)
  decreasing_by {
    call_1 => exact ltTrans m__ (succ m__) (succ (succ m__)) (ltSucc m__) (ltSucc (succ m__))
    | call_2 => exact ltSucc zero
  } := match m {
  case zero => zero
  case succ m_ => match m_ {
    case zero => zero
    case succ m__ => plus (succ (pair m__)) (pair m_)
  }
}
''');
      expect(r.code, 1);
      expect(
        r.stderr,
        contains('decreasing_by proof does not prove the decrease obligation'),
      );
      expect(r.stderr, contains('obligation: call_2: Lt'));
      expect(r.stderr, contains('m__'));
    });

    test('missing, extra, duplicate, wrong, and mixed labels are rejected', () {
      final cases = <(String, String)>[
        (
          'call_1 => exact subStepLt m_',
          'decreasing_by block is missing an arm for call_2',
        ),
        (
          'call_1 => exact subStepLt m_ | call_2 => exact subStepLt m_ | call_3 => exact subStepLt m_',
          'decreasing_by arm label `call_3` does not match a recursive call site',
        ),
        (
          'call_1 => exact subStepLt m_ | call_1 => exact subStepLt m_',
          'decreasing_by arm label `call_1` appears more than once',
        ),
        (
          'foo => exact subStepLt m_ | call_2 => exact subStepLt m_',
          'decreasing_by arm label `foo` is not a call-site name',
        ),
        (
          'call_1 => exact subStepLt m_ | exact subStepLt m_',
          'a labelled decreasing_by block cannot mix labelled and unlabelled arms',
        ),
      ];
      for (final (arms, message) in cases) {
        final r = _run('''
$_proofImports
fun twoCalls(m: Nat): Nat
  decreases (m)
  decreasing_by { $arms } := match m {
  case zero => zero
  case succ m_ => plus
    (twoCalls (sub (succ m_) (succ zero)))
    (twoCalls (sub (succ m_) (succ zero)))
}
''');
        expect(r.code, 1, reason: arms);
        expect(r.stderr, contains('decreases names an invalid measure'));
        expect(r.stderr, contains(message), reason: arms);
      }
    });

    test(
      'an unlabelled block with multiple call sites keeps its rejection',
      () {
        final r = _run('''
$_proofImports
fun twoCalls(m: Nat): Nat
  decreases (m)
  decreasing_by { exact subStepLt m_ } := match m {
  case zero => zero
  case succ m_ => plus
    (twoCalls (sub (succ m_) (succ zero)))
    (twoCalls (sub (succ m_) (succ zero)))
}
''');
        expect(r.code, 1);
        expect(
          r.stderr,
          contains(
            'decreases measure is not supported by the automated encoding',
          ),
        );
        expect(r.stderr, contains('one recursive call site'));
      },
    );
  });

  group('named decreasing_by arms under general relations', () {
    const general = '''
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

    test('labelled arms select call sites and validate labels', () {
      final ok = _run('''
$general
fun two(c: Color, h: No): Color
  decreases (c)
  using (colorRel, colorWf)
  decreasing_by {
    call_2 => exact h
    | call_1 => exact h
  } := match c {
    case red => two blue h
    case blue => two red h
  }
''');
      expect(ok.code, 0, reason: 'stderr: ${ok.stderr}');
      final wrong = _run('''
$general
fun two(c: Color, h: No): Color
  decreases (c)
  using (colorRel, colorWf)
  decreasing_by {
    call_1 => exact h
    | call_2 => exact ((x: No) => x)
  } := match c {
    case red => two blue h
    case blue => two red h
  }
''');
      expect(wrong.code, 1);
      expect(
        wrong.stderr,
        contains('decreasing_by proof does not prove the decrease obligation'),
      );
      expect(wrong.stderr, contains('obligation: call_2: colorRel red blue'));
      expect(wrong.stderr, contains('available binders: c, h'));
      final missing = _run('''
$general
fun two(c: Color, h: No): Color
  decreases (c)
  using (colorRel, colorWf)
  decreasing_by {
    call_1 => exact h
  } := match c {
    case red => two blue h
    case blue => two red h
  }
''');
      expect(missing.code, 1);
      expect(missing.stderr, contains('missing an arm for call_2'));
      final extra = _run('''
$general
fun two(c: Color, h: No): Color
  decreases (c)
  using (colorRel, colorWf)
  decreasing_by {
    call_1 => exact h
    | call_2 => exact h
    | call_3 => exact h
  } := match c {
    case red => two blue h
    case blue => two red h
  }
''');
      expect(extra.code, 1);
      expect(extra.stderr, contains('does not match a recursive call site'));
    });
  });

  group('general relation obligation rendering', () {
    test('level-parameterized relation and binder measures render source', () {
      final lrel = _run('''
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
''');
      expect(lrel.code, 1);
      expect(lrel.stderr, contains('obligation: lrel.{u} ff tt'));
      expect(lrel.stderr, isNot(contains('SExpr(')));
      expect(lrel.stderr, isNot(contains('DoxaSpan(')));

      final binder = _run('''
$_proofImports
fun f(z: Nat, y: Nat, h: Lt (succ zero) y, k: Lt (succ zero) (succ z)): Nat
  decreases (((z: Nat) => plus z y) zero)
  decreasing_by { exact h } := f z (succ z) k k
''');
      expect(binder.code, 1);
      expect(
        binder.stderr,
        contains('decreasing_by proof does not prove the decrease obligation'),
      );
      expect(binder.stderr, contains('plus z y'));
      expect(binder.stderr, isNot(contains('plus z (succ z)')));
      expect(binder.stderr, isNot(contains('SExpr(')));
      expect(binder.stderr, isNot(contains('DoxaSpan(')));
      expect(binder.stderr, isNot(contains('Kernel invariant violation')));
    });
  });

  group('nested call-site ordering', () {
    const nestedBody = '''
 := match m {
    case zero => x
    case succ m_ => match m_ {
      case zero => x
      case succ m__ => f m_ (f m__ x)
    }
  }
val zN: Nat := zero
val oneN: Nat := succ zN
val twoN: Nat := succ oneN
val threeN: Nat := succ twoN
val fiveN: Nat := succ (succ threeN)
val f_three_five: Eq Nat (f threeN fiveN) fiveN := refl fiveN
val f_five_three: Eq Nat (f fiveN threeN) threeN := refl threeN
''';
    const arms = '''
  decreasing_by {
    call_1 => exact ltSucc (succ m__)
    | call_2 => exact ltTrans m__ (succ m__) (succ (succ m__)) (ltSucc m__) (ltSucc (succ m__))
  }''';
    test('nested call labels match source order under both encoders', () {
      final general = _run('''
$_proofImports
fun f(m: Nat, x: Nat): Nat
  decreases (m)
  using (ltRel, natWf)$arms$nestedBody
''');
      expect(general.code, 0, reason: 'stderr: ${general.stderr}');
      final single = _run('''
$_proofImports
fun f(m: Nat, x: Nat): Nat
  decreases (m)$arms$nestedBody
''');
      expect(single.code, 0, reason: 'stderr: ${single.stderr}');
      final wrong = _run('''
$_proofImports
fun f(m: Nat, x: Nat): Nat
  decreases (m)
  using (ltRel, natWf)
  decreasing_by {
    call_1 => exact ltSucc (succ m__)
    | call_2 => exact ltSucc zero
  }$nestedBody
''');
      expect(wrong.code, 1);
      expect(
        wrong.stderr,
        contains('obligation: call_2: Lt m__ (succ (succ m__))'),
      );
      expect(wrong.stderr, isNot(contains('Kernel invariant violation')));
    });
  });

  group('direct proof-block self-reference', () {
    const message = 'a recursive call inside a `by` block is not checked';

    test('the baseline sneaky reproducer rejects before encoding', () {
      final r = _run('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun sneaky(m: Nat): Nat
  decreases (m)
  decreasing_by { exact ((x: Nat) => ltSucc m_) (sneaky (succ m_)) } := match m {
  case zero => zero
  case succ m_ => succ (sneaky m_)
}
''');
      expect(r.code, 1);
      expect(r.stderr, contains(message));
      expect(r.stderr, contains('The `by` block in "sneaky"'));
      expect(r.stderr, isNot(contains('Bad state')));
      expect(r.stderr, isNot(contains('Kernel invariant violation')));
    });

    test('a labelled decreasing_by arm also rejects a self-reference', () {
      final r = _run('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
fun sneaky(m: Nat): Nat
  decreases (m)
  decreasing_by {
    call_1 => exact ((x: Nat) => ltSucc m_) (sneaky (succ m_))
  } := match m {
  case zero => zero
  case succ m_ => succ (sneaky m_)
}
''');
      expect(r.code, 1);
      expect(r.stderr, contains(message));
      expect(r.stderr, isNot(contains('Kernel invariant violation')));
    });

    test('a local binder named like the function is respected', () {
      final r = _run('''
$_proofImports
fun shadowed(m: Nat): Nat
  decreases (m)
  decreasing_by {
    exact ((shadowed: Nat) => subStepLt m_) (succ zero)
  } := match m {
  case zero => zero
  case succ m_ => succ (shadowed (sub (succ m_) (succ zero)))
}
val three: Nat := succ (succ (succ zero))
val shadowed_three: Eq Nat (shadowed three) three := refl three
''');
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });
  });

  group('labelled arm parsing and formatting', () {
    test('formats labelled arms deterministically and round-trips', () {
      const input =
          'fun f(n: Nat): Nat decreases (n) decreasing_by { '
          'call_2 => exact b; exact c | call_1 => exact a } := n';
      const expected =
          'fun f(n: Nat): Nat decreases (n) decreasing_by {\n'
          '  call_2 => exact b; exact c |\n'
          '  call_1 => exact a\n'
          '  } := n\n';
      final formatted = formatSource(input);
      expect(formatted, expected);
      expect(formatSource(formatted), formatted);
      final result = parseProgram(formatted);
      expect(result, isA<Success<ParseError, SProgram>>());
      final program = (result as Success<ParseError, SProgram>).value;
      final fun = program.decls.single.kind as SFunKind;
      final byKind = fun.decreasingBy!.kind as SByKind;
      expect(byKind.armLabels, ['call_2', 'call_1']);
      expect(byKind.steps, hasLength(2));
      expect(byKind.steps[0], hasLength(2));
      expect(byKind.steps[1], hasLength(1));
      expect(byKind.armSpans, hasLength(2));
      expect(byKind.armLabelSpans, hasLength(2));
    });

    test('call_1 is contextual and remains a legal identifier', () {
      final result = parseProgram('val call_1: Nat := zero');
      expect(result, isA<Success<ParseError, SProgram>>());
    });

    test('an unlabelled single-call block keeps its formatting', () {
      const input =
          'fun f(n: Nat): Nat decreases (n) decreasing_by { exact ltSucc n } := n';
      const expected =
          'fun f(n: Nat): Nat decreases (n) decreasing_by {\n'
          '  exact ltSucc n\n'
          '  } := n\n';
      expect(formatSource(input), expected);
      expect(formatSource(expected), expected);
    });
  });

  group('general n-ary Nat lexicographic encoding', () {
    test('a three-component tuple checks and computes', () {
      final r = _run('''
$_proofImports
fun triple(a: Nat, b: Nat, c: Nat): Nat
  decreases (a, b, c) := match a {
  case zero => match b {
    case zero => c
    case succ b_ => triple a b_ c
  }
  case succ a_ => match b {
    case zero => match c {
      case zero => zero
      case succ c_ => triple a b c_
    }
    case succ b_ => triple a_ b c
  }
}
val one: Nat := succ zero
val two: Nat := succ one
val triple_zero_zero_two: Eq Nat (triple zero zero two) two := refl two
val triple_zero_one_zero: Eq Nat (triple zero one zero) zero := refl zero
val triple_one_zero_zero: Eq Nat (triple one zero zero) zero := refl zero
''');
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('a later-parameter tuple with a non-measured prefix computes', () {
      final r = _run('''
$_proofImports
fun sub2(x: Nat, m: Nat, n: Nat): Nat
  decreases (m, n) := match m {
  case zero => match n {
    case zero => x
    case succ n_ => sub2 x m n_
  }
  case succ m_ => sub2 x m_ n
}
val five: Nat := succ (succ (succ (succ (succ zero))))
val one: Nat := succ zero
val sub2_five_one_one: Eq Nat (sub2 five one one) five := refl five
''');
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('nested matches on a measured binder keep strict subterms', () {
      final r = _run('''
$_proofImports
fun nested(a: Nat, m: Nat): Nat decreases (a, m) := match a {
  case zero => match m {
    case zero => zero
    case succ m_ => match m_ {
      case zero => zero
      case succ m__ => succ (nested a m__)
    }
  }
  case succ a_ => nested a_ m
}
val two: Nat := succ (succ zero)
val one: Nat := succ zero
val nested_zero_two: Eq Nat (nested zero two) one := refl one
''');
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('Prop- and SProp-sorted result tuples are rejected by name', () {
      final propCases = [
        '''
fun propTuple(a: Nat, b: Nat, c: Nat): Eq Nat zero zero
  decreases (a, b, c) := match a {
  case zero => refl zero
  case succ a_ => propTuple a_ b c
}
''',
        '''
fun propReordered(a: Nat, b: Nat): Eq Nat zero zero
  decreases (b, a) := match a {
  case zero => match b {
    case zero => refl zero
    case succ b_ => propReordered a b_
  }
  case succ a_ => propReordered a_ b
}
''',
        '''
fun propPair(m: Nat, n: Nat): Eq Nat zero zero decreases (m, n) := match m {
  case zero => refl zero
  case succ m_ => propPair m_ n
}
''',
        '''
data S: SProp { s: S; }
fun spropPair(m: Nat, n: Nat): S decreases (m, n) := match m {
  case zero => s
  case succ m_ => spropPair m_ n
}
''',
      ];
      for (final body in propCases) {
        final r = _run('$_proofImports$body');
        expect(r.code, 1, reason: body);
        expect(
          r.stderr,
          contains(
            'decreases measure is not supported by the automated encoding',
          ),
        );
        expect(r.stderr, contains('Type 0 Acc.rect motive'));
      }
    });

    test('a body by block with a recursive reference is rejected', () {
      final r = _run('''
$_proofImports
fun byRec(m: Nat): Nat
  decreases (m)
  using (ltRel, natWf)
  decreasing_by { exact ltSucc m_ } := plus (byRec m_) (by { exact byRec m_ })
''');
      expect(r.code, 1);
      expect(
        r.stderr,
        contains('a recursive call inside a `by` block is not checked'),
      );
    });

    test('a body by block with an opaque tactic is rejected', () {
      final r = _run('''
$_proofImports
fun byOpaque(m: Nat): Nat
  decreases (m)
  using (ltRel, natWf)
  decreasing_by { exact ltSucc m_ } := match m {
    case zero => by { auto }
    case succ m_ => byOpaque m_
  }
''');
      expect(r.code, 1);
      expect(
        r.stderr,
        contains('a recursive call inside a `by` block is not checked'),
      );
    });
  });
  group('T2.3 match and recursor regression cases', () {
    test('earlier equality is transported across an indexed match', () {
      final r = _run('''
$_proofImports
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
val two: Nat := succ (succ zero)
val one: Nat := succ zero
val zeroN: Nat := zero
val g_value: Eq Nat (g two one (dk two)) zeroN := refl zeroN
''');
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('nested branch equations compose earlier equality transport', () {
      final r = _run('''
$_proofImports
data D: Nat -> Type {
  dk: (k: Nat) -> D k;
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
val two: Nat := succ (succ zero)
val one: Nat := succ zero
val zeroN: Nat := zero
val h_value: Eq Nat (h two one (dk two)) zeroN := refl zeroN
''');
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('a recursor on a tracked sub-measure checks and computes', () {
      final r = _run('''
$_proofImports
fun downSub(n: Nat): Nat
  decreases (n)
  using (ltRel, natWf) := match n {
    case zero => zero
    case succ m_ => Nat.rec ((_: Nat) => Nat) zero
      ((k: Nat) => (ih: Nat) => downSub k) m_
  }
val two: Nat := succ (succ zero)
val zeroN: Nat := zero
val downSub_value: Eq Nat (downSub two) zeroN := refl zeroN
''');
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });

    test('an IH-using recursor with a constructor-binder call is rejected', () {
      final r = _run('''
$_proofImports
fun downIh(n: Nat): Nat
  decreases (n)
  using (ltRel, natWf) :=
  Nat.rec ((_: Nat) => Nat) zero
    ((k: Nat) => (ih: Nat) => plus (downIh k) ih) n
''');
      expect(r.code, 1);
      expect(
        r.stderr,
        contains(
          'decreases measure is not supported by the automated encoding',
        ),
      );
      expect(r.stderr, contains('induction hypothesis'));
      expect(r.stderr, contains('constructor binder'));
    });

    test('a call through an IH binder remains a named obligation', () {
      final r = _run('''
$_proofImports
fun ihCall(n: Nat): Nat
  decreases (n)
  using (ltRel, natWf) :=
  Nat.rec ((_: Nat) => Nat) zero
    ((k: Nat) => (ih: Nat) => ihCall ih) n
''');
      expect(r.code, 1);
      expect(
        r.stderr,
        contains('decreasing_by proof does not prove the decrease obligation'),
      );
      expect(r.stderr, contains('obligation: call_1: Lt ih n'));
      expect(r.stderr, contains('available binders: ih, k, n'));
    });

    test('an IH-using recursor without constructor recursion checks', () {
      final r = _run('''
$_proofImports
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
''');
      expect(r.code, 0, reason: 'stderr: ${r.stderr}');
    });
  });
}
