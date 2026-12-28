/// Recursive instance methods: resolution ordering, termination checks,
/// helper lowering, and reduction.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/import_resolver.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/prelude.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

SProgram _pp(String input) {
  final r = parseProgram(input);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

const _base = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
data List[A: Type] : Type { nil : List A; cons : A -> List A -> List A; }
data Void : Type {}
fun andb(a: Bool, b: Bool): Bool := match a {
  case true_ => b
  case false_ => false_
}
''';

const _eqbClass = '''
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
''';

const _boolEqb = '''
impl Eqb[Bool] {
  fun equals(x: Bool, y: Bool): Bool := match x {
    case true_ => match y {
      case true_ => true_
      case false_ => false_
    }
    case false_ => match y {
      case true_ => false_
      case false_ => true_
    }
  };
}
''';

const _listEqbBare = '''
impl [A: Eqb] Eqb[List A] {
  fun equals(x: List A, y: List A): Bool := match x {
    case nil => match y {
      case nil => true_
      case cons _ _ => false_
    }
    case cons h t => match y {
      case nil => false_
      case cons h2 t2 => andb (equals h h2) (equals t t2)
    }
  };
}
''';

const _listEqbQualified = '''
impl [A: Eqb] Eqb[List A] {
  fun equals(x: List A, y: List A): Bool := match x {
    case nil => match y {
      case nil => true_
      case cons _ _ => false_
    }
    case cons h t => match y {
      case nil => false_
      case cons h2 t2 => andb (equals h h2) (Eqb.equals t t2)
    }
  };
}
''';

TopEnv _check(String body) => checkProgram(_pp('$_base$body'));

TopEnv _checkImported(String body) {
  final result = parseProgram(body);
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

Value _evalBinding(TopEnv env, String name) =>
    buildTopBindingsEnv(env.bindings, env.dataDecls).lookupTop(name)!.value;

String _ctorName(Value value) {
  expect(value, isA<VConstr>());
  return (value as VConstr).ctorName;
}

Iterable<TopBinding> _helpersFor(TopEnv env, String method) =>
    env.bindings.where((binding) => binding.instanceHelperMethod == method);

void main() {
  group('recursive instance methods', () {
    test('a direct recursive instance method reduces without a top-level '
        'helper', () {
      final env = _check('''
$_eqbClass
$_boolEqb
$_listEqbBare
val same : Bool := equals (cons true_ (cons false_ nil)) (cons true_ (cons false_ nil))
val diff : Bool := equals (cons true_ nil) (cons false_ nil)
''');

      expect(_ctorName(_evalBinding(env, 'same')), 'true_');
      expect(_ctorName(_evalBinding(env, 'diff')), 'false_');
      expect(env.bindings.any((b) => b.name == 'equalsList'), isFalse);
      final helpers = _helpersFor(env, 'equals').toList();
      expect(helpers, hasLength(1));
      expect(helpers.single.recDecreasingArg, isNotNull);
      expect(helpers.single.recArity, isNotNull);
    });

    test('a class-qualified recursive call reduces', () {
      final env = _check('''
$_eqbClass
$_boolEqb
$_listEqbQualified
val same : Bool := equals (cons true_ (cons false_ nil)) (cons true_ (cons false_ nil))
val diff : Bool := equals (cons true_ nil) (cons false_ nil)
''');

      expect(_ctorName(_evalBinding(env, 'same')), 'true_');
      expect(_ctorName(_evalBinding(env, 'diff')), 'false_');
    });

    test('a constrained recursive instance method calls itself on the tail '
        'and reduces', () {
      final env = _check('''
$_eqbClass
$_boolEqb
$_listEqbBare
val deep : Bool := equals
  (cons true_ (cons false_ (cons true_ nil)))
  (cons true_ (cons false_ (cons true_ nil)))
''');

      expect(_ctorName(_evalBinding(env, 'deep')), 'true_');
      final helper = _helpersFor(env, 'equals').single;
      expect(helper.recArity, 4);
      expect(helper.recDecreasingArg, 2);
    });

    test('a method occurrence resolved to the constraint dictionary is not '
        'recursion', () {
      final env = _check('''
typeclass Show[A: Type] {
  fun show(x: A): Nat;
}
impl Show[Nat] {
  fun show(x: Nat): Nat := succ zero;
}
impl [A: Show] Show[List A] {
  fun show(xs: List A): Nat := match xs {
    case nil => zero
    case cons h _ => show h
  };
}
val r : Nat := show (cons zero nil)
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
      expect(_helpersFor(env, 'show'), isEmpty);
    });

    test(
      'Monoid[Vec A n] one keeps resolving one to the element dictionary',
      () {
        final env = _check('''
data Vec[A: Type] : Nat -> Type {
  vnil : Vec A zero;
  vcons : (n: Nat) -> A -> Vec A n -> Vec A (succ n);
}
fun vreplicate{A: Type}(n: Nat, a: A): Vec A n := match n {
  case zero => vnil
  case succ k => vcons k a (vreplicate k a)
}
typeclass Monoid[A: Type] {
  fun multiply(x: A, y: A): A;
  fun one(): A;
}
impl Monoid[Nat] {
  fun multiply(x: Nat, y: Nat): Nat := x;
  fun one(): Nat := succ zero;
}
impl [A: Monoid]{n: Nat} Monoid[Vec A n] {
  fun multiply(xs: Vec A n, ys: Vec A n): Vec A n := xs;
  fun one(): Vec A n := vreplicate n one;
}
val r : Vec Nat (succ zero) := Monoid.one
''');

        final value = _evalBinding(env, 'r');
        expect(value, isA<VConstr>());
        expect((value as VConstr).dataName, 'Vec');
        expect(value.ctorName, 'vcons');
        expect(_helpersFor(env, 'one'), isEmpty);
      },
    );

    test('an earlier method reference uses the current instance field and '
        'reduces', () {
      final env = _check('''
typeclass C[A: Type] {
  fun f(x: A): A;
  fun g(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat := succ x;
  fun g(x: Nat): Nat := f x;
}
val r : Nat := g zero
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
      final helper = _helpersFor(env, 'g').single;
      expect(helper.recDecreasingArg, isNull);
      expect(_helpersFor(env, 'f'), isEmpty);
    });

    test('an earlier omitted default method resolves through its default', () {
      final env = _check('''
typeclass C[A: Type] {
  fun base(x: A): A := x;
  fun use(x: A): A;
}
impl C[Nat] {
  fun use(x: Nat): Nat := base x;
}
val r : Nat := use (succ zero)
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
    });

    test('an overriding method can call an earlier default-filled method', () {
      final env = _check('''
typeclass C[A: Type] {
  fun base(x: A): A := x;
  fun over(x: A): A := base x;
}
impl C[Nat] {
  fun over(x: Nat): Nat := base x;
}
val r : Nat := over (succ zero)
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
    });

    test('a parent method reference still resolves', () {
      final env = _check('''
typeclass P[A: Type] {
  fun p(x: A): A;
}
typeclass C[A: Type]: P[A] {
  fun c(x: A): A;
}
impl P[Nat] {
  fun p(x: Nat): Nat := succ x;
}
impl C[Nat] {
  fun c(x: Nat): Nat := p x;
}
val r : Nat := c zero
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
    });

    test('a parent method remains visible when a later own method shares '
        'the name', () {
      final env = _check('''
typeclass P[A: Type] {
  fun m(x: A): A;
}
typeclass C[A: Type]: P[A] {
  fun f(x: A): A;
  fun m(x: A): A;
}
impl P[Nat] {
  fun m(x: Nat): Nat := succ x;
}
impl C[Nat] {
  fun f(x: Nat): Nat := m x;
  fun m(x: Nat): Nat := zero;
}
val r : Nat := f zero
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
    });

    test(
      'an earlier method resolves before a same-named top-level binding',
      () {
        final env = _check('''
fun f(x: Nat): Nat := zero
typeclass C[A: Type] {
  fun f(x: A): A;
  fun g(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat := succ x;
  fun g(x: Nat): Nat := f x;
}
val r : Nat := g zero
''');

        expect(_ctorName(_evalBinding(env, 'r')), 'succ');
      },
    );

    test('a zero-argument earlier method resolves to the current instance '
        'field', () {
      final env = _check('''
typeclass C[A: Type] {
  fun base(): A;
  fun over(): A;
}
impl C[Nat] {
  fun base(): Nat := succ zero;
  fun over(): Nat := base;
}
val r : Nat := over
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
    });

    test('a later method reference reports TypeclassUnsupported at the '
        'reference span', () {
      const source = '''
typeclass C[A: Type] {
  fun f(x: A): A;
  fun g(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat := g x;
  fun g(x: Nat): Nat := x;
}
''';
      const program = '$_base$source';
      final gStart = program.indexOf('g x', program.indexOf(':= g'));
      expect(
        () => checkProgram(_pp(program)),
        throwsA(
          isA<TypeclassUnsupported>()
              .having((e) => e.span, 'span', DoxaSpan(gStart, gStart + 1))
              .having(
                (e) => e.reason,
                'reason',
                allOf(
                  contains('C'),
                  contains('f'),
                  contains('g'),
                  contains('later'),
                ),
              ),
        ),
      );
    });

    test('a class-qualified later method reference is rejected', () {
      const source = '''
typeclass C[A: Type] {
  fun f(x: A): A;
  fun g(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat := C.g x;
  fun g(x: Nat): Nat := x;
}
''';
      const program = '$_base$source';
      final refStart = program.indexOf('C.g x', program.indexOf(':= C.g'));
      expect(
        () => checkProgram(_pp(program)),
        throwsA(
          isA<TypeclassUnsupported>()
              .having((e) => e.span.start, 'span start', refStart)
              .having(
                (e) => program.substring(e.span.start, e.span.end).trim(),
                'span text',
                'C.g',
              )
              .having(
                (e) => e.reason,
                'reason',
                allOf(contains('C'), contains('f'), contains('g')),
              ),
        ),
      );
    });

    test('a top-level binding resolves a bare later-method name first', () {
      final env = _check('''
fun g(x: Nat): Nat := succ x
typeclass C[A: Type] {
  fun f(x: A): A;
  fun g(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat := g x;
  fun g(x: Nat): Nat := x;
}
val r : Nat := f zero
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
    });

    test('a local dictionary resolves a bare later-method name first', () {
      final env = _check('''
typeclass Box[A: Type] {
  fun pick(x: A): Bool;
  fun later(x: A): Bool;
}
impl Box[Nat] {
  fun pick(x: Nat): Bool := false_;
  fun later(x: Nat): Bool := true_;
}
impl [A: Box] Box[List A] {
  fun pick(xs: List A): Bool := match xs {
    case nil => false_
    case cons h _ => later h
  };
  fun later(xs: List A): Bool := false_;
}
val r : Bool := pick (cons zero nil)
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
      expect(_helpersFor(env, 'pick'), isEmpty);
    });

    test('a local dictionary resolves a qualified later-method name first', () {
      final env = _check('''
typeclass Box[A: Type] {
  fun pick(x: A): Bool;
  fun later(x: A): Bool;
}
impl Box[Nat] {
  fun pick(x: Nat): Bool := false_;
  fun later(x: Nat): Bool := true_;
}
impl [A: Box] Box[List A] {
  fun pick(xs: List A): Bool := match xs {
    case nil => false_
    case cons h _ => Box.later h
  };
  fun later(xs: List A): Bool := false_;
}
val r : Bool := pick (cons zero nil)
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
      expect(_helpersFor(env, 'pick'), isEmpty);
    });

    test('a class law after a recursive method and a later method field '
        'type see the guarded helper value', () {
      final env = _check('''
data Eq[A: Type] : A -> A -> Prop {
  refl : (x: A) -> Eq A x x;
}
typeclass C[A: Type] {
  fun f(x: Nat): Nat;
  fun law(): Eq Nat (f zero) zero;
  fun later(): Eq Nat (f (succ zero)) zero;
}
impl C[Nat] {
  fun f(x: Nat): Nat {struct x} := match x {
    case zero => zero
    case succ k => f k
  };
  fun law(): Eq Nat (f zero) zero := refl zero;
  fun later(): Eq Nat (f (succ zero)) zero := refl zero;
}
''');

      expect(_helpersFor(env, 'f'), hasLength(1));
      expect(_helpersFor(env, 'law'), isEmpty);
      expect(_helpersFor(env, 'later'), isEmpty);
    });

    test('a recursive method whose class parameter is independent of its '
        'arguments solves the class parameter from the current instance', () {
      final env = _check('''
typeclass C[A: Type] {
  fun f(n: Nat): Bool;
}
impl C[Nat] {
  fun f(n: Nat): Bool {struct n} := match n {
    case zero => true_
    case succ k => f k
  };
}
fun via[A: C](n: Nat): Bool := f n
val r : Bool := via Nat (succ (succ zero))
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
      final helper = _helpersFor(env, 'f').single;
      expect(helper.recDecreasingArg, 0);
      expect(helper.recArity, 1);
    });

    test('a decreases recursive method with an independent class parameter '
        'passes termination and reduces', () {
      final env = _checkImported('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass C[A: Type] {
  fun f(n: Nat): Bool;
}
impl C[Nat] {
  fun f(n: Nat): Bool decreases (n) := match n {
    case zero => true_
    case succ k => f k
  };
}
fun via[A: C](n: Nat): Bool := f n
val r : Bool := via Nat (succ (succ zero))
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
      final helper = _helpersFor(env, 'f').single;
      expect(helper.terminationEncoding, 'acc-rect');
      expect(helper.recDecreasingArg, isNull);
      expect(helper.recArity, isNull);
    });

    test('a multi-parameter class with an unfixed target parameter selects the '
        'current instance for a recursive call', () {
      final env = _check('''
typeclass P[A: Type, B: Type] {
  fun f(n: Nat): Bool;
}
impl P[Nat, Bool] {
  fun f(n: Nat): Bool {struct n} := match n {
    case zero => true_
    case succ k => f k
  };
}
fun use(d: P Nat Bool, n: Nat): Bool := f n
val r : Bool := use _impl_P_Nat_Bool (succ (succ zero))
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
      expect(_helpersFor(env, 'f'), hasLength(1));
    });

    test('a non-loop current-method bare name defers to a top-level binding '
        'while Class.method forces recursion', () {
      final shadowed = _check('''
fun f(x: Nat): Nat := succ zero
typeclass C[A: Type] {
  fun f(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat := f x;
}
val r : Nat := C.f zero
''');
      expect(_ctorName(_evalBinding(shadowed, 'r')), 'succ');
      expect(_helpersFor(shadowed, 'f'), isEmpty);

      final forced = _check('''
fun f(x: Nat): Nat := succ zero
typeclass D[A: Type] {
  fun f(x: A): A;
}
impl D[Nat] {
  fun f(x: Nat): Nat {struct x} := match x {
    case zero => zero
    case succ k => D.f k
  };
}
val r : Nat := D.f (succ (succ zero))
''');
      expect(_ctorName(_evalBinding(forced, 'r')), 'zero');
      expect(_helpersFor(forced, 'f'), hasLength(1));
    });

    test('a non-structural self-call reports NonStructuralRecursion at the '
        'call span', () {
      const source = '''
typeclass Boom[A: Type] {
  fun boom(x: A): Void;
}
impl Boom[Nat] {
  fun boom(x: Nat): Void := boom x;
}
''';
      const program = '$_base$source';
      final callStart = program.indexOf('boom x', program.indexOf(':= boom'));
      expect(
        () => checkProgram(_pp(program)),
        throwsA(
          isA<NonStructuralRecursion>()
              .having((e) => e.calleeName, 'calleeName', 'boom')
              .having(
                (e) => e.span,
                'span',
                DoxaSpan(callStart, callStart + 'boom x'.length),
              ),
        ),
      );
    });

    test('{struct name} uses the annotated parameter', () {
      final env = _check('''
typeclass C[A: Type] {
  fun f(x: A, y: A): A;
}
impl C[Nat] {
  fun f(x: Nat, y: Nat): Nat {struct y} := match y {
    case zero => zero
    case succ k => f x k
  };
}
val r : Nat := f (succ zero) (succ zero)
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'zero');
      final helper = _helpersFor(env, 'f').single;
      expect(helper.recDecreasingArg, 1);
      expect(helper.recArity, 2);
    });

    test('an invalid struct annotation reports StructAnnotationNotFound', () {
      expect(
        () => _check('''
typeclass C[A: Type] {
  fun f(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat {struct y} := x;
}
'''),
        throwsA(
          isA<StructAnnotationNotFound>()
              .having((e) => e.funName, 'funName', 'f')
              .having((e) => e.paramName, 'paramName', 'y'),
        ),
      );
    });

    test('decreases x is accepted and reduces', () {
      final env = _checkImported('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass C[A: Type] {
  fun f(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat decreases (x) := match x {
    case zero => zero
    case succ k => f k
  };
}
val r : Nat := f (succ zero)
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'zero');
      final helper = _helpersFor(env, 'f').single;
      expect(helper.terminationEncoding, 'acc-rect');
      expect(helper.recDecreasingArg, isNull);
      expect(helper.recArity, isNull);
    });

    test('a lexicographic decreases tuple is accepted and reduces', () {
      final env = _checkImported('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"
typeclass C[A: Type] {
  fun f(x: A, y: A): A;
}
impl C[Nat] {
  fun f(x: Nat, y: Nat): Nat decreases (x, y) := match x {
    case zero => match y {
      case zero => zero
      case succ k => f x k
    }
    case succ k => f k y
  };
}
val r : Nat := f zero (succ zero)
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'zero');
      final helper = _helpersFor(env, 'f').single;
      expect(helper.terminationEncoding, 'lexicographic-tuple');
      expect(helper.recDecreasingArg, isNull);
      expect(helper.recArity, isNull);
    });

    test('a non-decreasing decreases call reports DecreasesNotDecreasing', () {
      expect(
        () => _check('''
typeclass C[A: Type] {
  fun f(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat decreases (x) := f x;
}
'''),
        throwsA(
          isA<DecreasesNotDecreasing>().having(
            (e) => e.funName,
            'funName',
            'f',
          ),
        ),
      );
    });

    test('an unknown decreases parameter reports DecreasesBadParams', () {
      expect(
        () => _check('''
typeclass C[A: Type] {
  fun f(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat decreases (y) := x;
}
'''),
        throwsA(
          isA<DecreasesBadParams>()
              .having((e) => e.funName, 'funName', 'f')
              .having((e) => e.reason, 'reason', contains('y')),
        ),
      );
    });

    test('a decreases annotation on a non-recursive method reports '
        'DecreasesNonRecursive', () {
      expect(
        () => _check('''
typeclass C[A: Type] {
  fun f(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat decreases (x) := x;
}
'''),
        throwsA(
          isA<DecreasesNonRecursive>().having((e) => e.funName, 'funName', 'f'),
        ),
      );
    });

    test('a decreasing_by block without the required termination library '
        'reports the missing library', () {
      expect(
        () => _check('''
typeclass C[A: Type] {
  fun f(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat decreases (x) decreasing_by { exact x } := match x {
    case zero => zero
    case succ k => f k
  };
}
'''),
        throwsA(
          isA<DecreasesLibraryMissing>()
              .having((e) => e.funName, 'funName', 'f')
              .having((e) => e.name, 'name', 'ltRel'),
        ),
      );
    });

    test('plain measured methods without the termination library report '
        'the shared missing-library diagnostic', () {
      for (final source in [
        '''
typeclass C[A: Type] {
  fun f(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat decreases (x) := match x {
    case zero => zero
    case succ k => f k
  };
}
''',
        '''
typeclass C[A: Type] {
  fun f(x: A, y: A): A;
}
impl C[Nat] {
  fun f(x: Nat, y: Nat): Nat decreases (x, y) := match x {
    case zero => y
    case succ k => f k y
  };
}
''',
      ]) {
        expect(
          () => _check(source),
          throwsA(
            isA<DecreasesLibraryMissing>()
                .having((e) => e.funName, 'funName', 'f')
                .having((e) => e.name, 'name', 'Acc'),
          ),
        );
      }
    });

    test('a non-Nat decreases parameter reports '
        'DecreasesUnsupportedMeasure', () {
      expect(
        () => _check('''
data Tree : Type { leaf : Tree; node : Tree -> Tree; }
typeclass C[A: Type] {
  fun f(x: A): Nat;
}
impl C[Tree] {
  fun f(t: Tree): Nat decreases (t) := match t {
    case leaf => zero
    case node child => f child
  };
}
'''),
        throwsA(
          isA<DecreasesUnsupportedMeasure>()
              .having((e) => e.funName, 'funName', 'f')
              .having(
                (e) => e.reason,
                'reason',
                contains('measure parameter `t` must have type Nat'),
              ),
        ),
      );
    });

    test('a compound decreases measure reports the shared decrease '
        'obligation', () {
      expect(
        () => _check('''
fun plus(m: Nat, n: Nat): Nat := m
typeclass C[A: Type] {
  fun f(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat decreases (plus x x) := match x {
    case zero => zero
    case succ k => f k
  };
}
'''),
        throwsA(
          isA<DecreasesProofFailed>()
              .having((e) => e.funName, 'funName', 'f')
              .having(
                (e) => e.obligation,
                'obligation',
                allOf(contains('call_1:'), contains('plus')),
              ),
        ),
      );
    });

    test('an unapplied self-reference reports NonStructuralRecursion at the '
        'reference span', () {
      const source = '''
typeclass Boom[A: Type] {
  fun boom(x: A): Void;
}
impl Boom[Nat] {
  fun boom(x: Nat): Void := boom;
}
''';
      const program = '$_base$source';
      final refStart = program.indexOf('boom;', program.indexOf(':= boom'));
      expect(
        () => checkProgram(_pp(program)),
        throwsA(
          isA<NonStructuralRecursion>()
              .having((e) => e.calleeName, 'calleeName', 'boom')
              .having((e) => e.span, 'span', DoxaSpan(refStart, refStart + 4)),
        ),
      );
    });

    test('recursion in a tactic block reports RecursionInTacticBlock', () {
      expect(
        () => _check('''
typeclass C[A: Type] {
  fun f(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat := by { exact f x };
}
'''),
        throwsA(
          isA<RecursionInTacticBlock>().having(
            (e) => e.funName,
            'funName',
            'f',
          ),
        ),
      );
    });

    test('clean auto in a recursive instance method checks and computes', () {
      final env = _check('''
typeclass C[A: Type] {
  fun f(x: A): Nat;
}
impl C[Nat] {
  fun f(n: Nat): Nat {struct n} := match n {
    case zero => by { auto }
    case succ k => f k
  };
}
val r: Nat := C.f (succ zero)
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'zero');
    });

    test('clean omega in a recursive instance method checks and computes', () {
      final env = _check('''
data Eq.{u}[A: Type (u)] : A -> A -> Prop {
  refl : (x: A) -> Eq A x x;
}
typeclass C[A: Type] {
  fun f(x: A): Nat;
}
impl C[Nat] {
  fun f(n: Nat): Nat {struct n} := match n {
    case zero => by {
      have h : Eq Nat zero zero := by { omega };
      exact zero
    }
    case succ k => f k
  };
}
val r: Nat := C.f (succ zero)
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'zero');
    });

    test('matching on a recursive instance method Nat result reduces', () {
      final env = _check('''
typeclass C[A: Type] {
  fun f(n: Nat): Nat;
}
impl C[Nat] {
  fun f(n: Nat): Nat {struct n} := match n {
    case zero => zero
    case succ k => succ (f k)
  };
}
fun via[A: C](n: Nat): Nat := match f n {
  case zero => zero
  case succ j => j
}
val r : Nat := via Nat (succ (succ zero))
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
    });

    test('matching on a recursive instance method Bool result reduces', () {
      final env = _check('''
typeclass C[A: Type] {
  fun f(n: Nat): Bool;
}
impl C[Nat] {
  fun f(n: Nat): Bool {struct n} := match n {
    case zero => true_
    case succ k => f k
  };
}
fun via[A: C](n: Nat): Bool := match f n {
  case true_ => false_
  case false_ => true_
}
val r : Bool := via Nat (succ zero)
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'false_');
    });

    test('matching on an earlier instance method result reduces', () {
      final env = _check('''
typeclass C[A: Type] {
  fun f(n: Nat): Nat;
  fun g(n: Nat): Nat;
}
impl C[Nat] {
  fun f(n: Nat): Nat {struct n} := match n {
    case zero => zero
    case succ k => succ (f k)
  };
  fun g(n: Nat): Nat := match f n {
    case zero => zero
    case succ j => j
  };
}
fun via[A: C](n: Nat): Nat := g n
val r : Nat := via Nat (succ (succ zero))
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
    });

    test('matching on a class projection result from a top-level function '
        'reduces', () {
      final env = _check('''
typeclass C[A: Type] {
  fun f(n: Nat): Nat;
}
impl C[Nat] {
  fun f(n: Nat): Nat := succ n;
}
fun top[A: C](n: Nat): Nat := match C.f n {
  case zero => zero
  case succ j => j
}
val r : Nat := top Nat (succ zero)
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
    });

    test('matching on a level-polymorphic recursive instance method result '
        'reduces', () {
      final env = _check('''
data L.{u}[A: Type (u)] : Type (u) {
  lnil : L A;
  lcons : A -> L A -> L A;
}
typeclass C.{u}[A: Type (u)] {
  fun f(x: A): Nat;
}
impl.{u} [A: Type (u)] C[L A] {
  fun f(x: L A): Nat {struct x} := match x {
    case lnil => zero
    case lcons _ t => succ (f t)
  };
}
fun viaLevel.{u}[A: Type (u)](inst: C.{u} A, x: A): Nat :=
  match f x {
    case zero => zero
    case succ j => j
  }
val xs : L Nat := lcons zero (lcons zero lnil)
val r : Nat := viaLevel (L Nat) (_impl_C_L Nat) xs
''');

      expect(_ctorName(_evalBinding(env, 'r')), 'succ');
    });

    test('elabProgram and checkProgram both accept a recursive instance '
        'method', () {
      const source =
          '$_base$_eqbClass$_boolEqb$_listEqbBare'
          'val r : Bool := equals (cons true_ nil) (cons true_ nil)';
      final elaborated = elabProgram(_pp(source));
      final checked = checkProgram(_pp(source));
      expect(
        elaborated.bindings.where((b) => b.instanceHelperMethod == 'equals'),
        hasLength(1),
      );
      expect(
        checked.bindings.where((b) => b.instanceHelperMethod == 'equals'),
        hasLength(1),
      );
      expect(_ctorName(_evalBinding(checked, 'r')), 'true_');
    });
  });
}
