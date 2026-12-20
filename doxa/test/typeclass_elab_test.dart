/// Typeclass elaboration: dictionary types, projections, instances, and
/// instance search.
library;

import 'package:doxa/src/check.dart' show TypeMismatch;
import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

/// Parse a program, asserting success.
SProgram pp(String input) {
  final r = parseProgram(input);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

/// Minimal prelude for these tests.
const _prelude = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
''';

/// Single-method class used throughout.
const _eqbClass = '''
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
''';

String _program(String body) => '$_prelude\n$_eqbClass\n$body';

/// Evaluate a named top-level binding in [env].
Value _evalBinding(TopEnv env, String name) {
  final binding = env.bindings.firstWhere((b) => b.name == name);
  return eval(binding.term, env.toCtx().env);
}

String _ctorName(Value value) {
  expect(value, isA<VConstr>());
  return (value as VConstr).ctorName;
}

void main() {
  group('typeclass declarations', () {
    test('elaborates to a dictionary type and a projection', () {
      final env = checkProgram(pp(_program('')));

      final data = env.lookupData('Eqb');
      expect(data, isNotNull);
      expect(data!.params.length, 1);
      expect(data.ctors.length, 1);
      final ctor = data.ctors.single;
      expect(ctor.name, 'mkEqb');
      expect(ctor.args.length, 1);
      expect(ctor.args.single.name, 'equals');

      final projections =
          env.bindings.where((b) => b.name == 'Eqb.equals').toList();
      expect(projections.length, 1);

      // {A: Type} -> (x: A) -> (y: A) -> {inst: Eqb A} -> Bool
      final type = projections.single.type;
      expect(type, isA<TPi>());
      final pA = type as TPi;
      expect(pA.icit, Icit.implicit);
      expect(pA.domain, const TType(LLevel(0)));
      final pX = pA.codomain as TPi;
      expect(pX.icit, Icit.explicit);
      final pY = pX.codomain as TPi;
      expect(pY.icit, Icit.explicit);
      final pInst = pY.codomain as TPi;
      expect(pInst.icit, Icit.implicit);
      expect(pInst.domain, isA<TData>());
      final instDomain = pInst.domain as TData;
      expect(instDomain.name, 'Eqb');
      expect(instDomain.args.length, 1);
      expect(pInst.codomain, const TData('Bool', <Term>[]));
    });
  });

  group('instances', () {
    test('impl registers an instance and a call reduces through it', () {
      final env = checkProgram(
        pp(
          _program('''
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := match x {
    case zero => true_
    case succ n => false_
  };
}
val r: Bool := equals zero zero
'''),
        ),
      );

      final classInfo = env.classRegistry['Eqb']!;
      expect(classInfo.instances.length, 1);
      expect(classInfo.instances.single.targetHead, 'Nat');
      expect(classInfo.instances.single.bindingName, '_impl_Eqb_Nat');
      expect(
        env.bindings.any((b) => b.name == '_impl_Eqb_Nat'),
        isTrue,
        reason: 'the instance value is an ordinary top-level binding',
      );
      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('a constrained parameter resolves for Nat and Bool', () {
      final env = checkProgram(
        pp(
          _program('''
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := match x {
    case zero => true_
    case succ n => false_
  };
}
impl Eqb[Bool] {
  fun equals(x: Bool, y: Bool): Bool := match x {
    case true_ => y
    case false_ => false_
  };
}
fun same[A: Eqb](x: A, y: A): Bool := equals x y
val natSame: Bool := same Nat zero zero
val boolSame: Bool := same Bool true_ true_
'''),
        ),
      );

      // The constrained type parameter keeps the icity of its group, so
      // A is explicit. The dictionary follows the explicit parameters.
      final same = env.bindings.firstWhere((b) => b.name == 'same');
      final pA = same.type as TPi;
      expect(pA.icit, Icit.explicit);
      final pX = pA.codomain as TPi;
      expect(pX.icit, Icit.explicit);
      final pY = pX.codomain as TPi;
      expect(pY.icit, Icit.explicit);
      final pInst = pY.codomain as TPi;
      expect(pInst.icit, Icit.implicit);
      expect((pInst.domain as TData).name, 'Eqb');

      expect(_ctorName(_evalBinding(env, 'natSame')), 'true_');
      expect(_ctorName(_evalBinding(env, 'boolSame')), 'true_');
    });

    test('a missing explicit type argument fails at the first value', () {
      // `same zero zero` mirrors `id zero`: the explicit type parameter
      // receives zero, and the value parameter then checks it against
      // Type. Pin both spans so the diagnostic is part of the contract.
      final sameSource = _program('''
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := true_;
}
fun same[A: Eqb](x: A, y: A): Bool := equals x y
val natSame: Bool := same zero zero
''');
      final sameZero = sameSource.indexOf(
        'zero',
        sameSource.indexOf('same zero'),
      );
      expect(
        () => checkProgram(pp(sameSource)),
        throwsA(
          isA<TypeMismatch>().having(
            (e) => e.span,
            'span',
            DoxaSpan(sameZero, sameZero + 'zero'.length),
          ),
        ),
      );

      const idSource = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
fun id[A: Type](x: A): A := x
val c : Nat := id zero
''';
      final idZero = idSource.indexOf('zero', idSource.indexOf('id zero'));
      expect(
        () => checkProgram(pp(idSource)),
        throwsA(
          isA<TypeMismatch>().having(
            (e) => e.span,
            'span',
            DoxaSpan(idZero, idZero + 'zero'.length),
          ),
        ),
      );
    });

    test('a second instance for the same class and head is rejected', () {
      final source = _program('''
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := true_;
}
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := false_;
}
''');
      final second = source.lastIndexOf('impl Eqb[Nat]');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<OverlappingInstances>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'Nat')
              .having((e) => e.span, 'span', DoxaSpan(second, source.length)),
        ),
      );
    });
  });

  group('instance search failures', () {
    test('a missing instance at top level names the class and type', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
data Color : Type { red : Color; blue : Color; }
val bad: Bool := equals red red
'''),
          ),
        ),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'Color'),
        ),
      );
    });

    test('a missing instance points the span at the use site', () {
      final source = _program('''
data Color : Type { red : Color; blue : Color; }
val bad: Bool := equals red red
''');
      final use = source.indexOf('equals red red');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'Color')
              .having(
                (e) => e.span,
                'span',
                DoxaSpan(use, use + 'equals red red'.length),
              ),
        ),
      );
    });

    test('a missing instance in a block tail points the span at the call', () {
      final source = _program('''
fun useEqb[A: Eqb](x: A, y: A): Bool := equals x y
fun f(x: Nat, y: Nat): Bool := {
  val k : Bool := true_;
  useEqb Nat x y
}
''');
      final use = source.indexOf('useEqb Nat x y');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'Nat')
              .having(
                (e) => e.span,
                'span',
                DoxaSpan(use, use + 'useEqb Nat x y'.length),
              ),
        ),
      );
    });

    test('a missing instance inside a by-checked declaration is reported', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
data Color : Type { red : Color; blue : Color; }
fun idBool(b: Bool): Bool := b
theorem bad : Bool := by { exact idBool (equals red red) }
'''),
          ),
        ),
        throwsA(
          isA<NoInstanceFound>().having((e) => e.className, 'className', 'Eqb'),
        ),
      );
    });
  });

  group('instance targets', () {
    const listData = '''
data List[A: Type] : Type {
  nil : List A;
  cons : A -> List A -> List A;
}
''';

    test('a closed applied target selects its instantiation', () {
      final env = checkProgram(
        pp('''
$_prelude
$_eqbClass
$listData
impl Eqb[List Nat] {
  fun equals(x: List Nat, y: List Nat): Bool := true_;
}
val xs: List Nat := nil
val ok: Bool := equals xs xs
'''),
      );

      expect(_ctorName(_evalBinding(env, 'ok')), 'true_');
      expect(
        env.classRegistry['Eqb']!.instances.single.bindingName,
        startsWith('_impl_Eqb_List_'),
      );
      expect(
        () => checkProgram(
          pp('''
$_prelude
$_eqbClass
$listData
impl Eqb[List Nat] {
  fun equals(x: List Nat, y: List Nat): Bool := true_;
}
val ys: List Bool := nil
val bad: Bool := equals ys ys
'''),
        ),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having(
                (e) => e.targetType,
                'targetType',
                allOf(contains('List'), contains('Bool')),
              ),
        ),
      );
    });

    test('a call at an unregistered instantiation reports the class and '
        'type', () {
      expect(
        () => checkProgram(
          pp('''
$_prelude
$_eqbClass
$listData
val xs: List Bool := nil
val bad: Bool := equals xs xs
'''),
        ),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', contains('List'))
              .having((e) => e.targetType, 'targetType', contains('Bool')),
        ),
      );
    });
  });

  group('class declarations', () {
    test('two classes may share a method name', () {
      final env = checkProgram(
        pp('''
$_prelude
typeclass ShowA[A: Type] {
  fun show(x: A): Bool;
}
typeclass ShowB[A: Type] {
  fun show(x: A): Bool;
}
'''),
      );
      // The projections are class-qualified, so the bare name is free
      // and each class keeps its own projection.
      expect(env.bindings.where((b) => b.name == 'ShowA.show'), hasLength(1));
      expect(env.bindings.where((b) => b.name == 'ShowB.show'), hasLength(1));
      expect(env.bindings.where((b) => b.name == 'show'), isEmpty);
    });

    test('one class cannot declare a method twice', () {
      expect(
        () => checkProgram(
          pp('''
$_prelude
typeclass Twice[A: Type] {
  fun show(x: A): Bool;
  fun show(x: A): Bool;
}
'''),
        ),
        throwsA(
          isA<DuplicateDeclaration>()
              .having((e) => e.name, 'name', 'show')
              .having(
                (e) => e.previousSpan.start < e.span.start,
                'previous span precedes the redeclaration',
                isTrue,
              )
              .having(
                (e) => e.previousSpan.isSynthetic || e.span.isSynthetic,
                'both spans are source spans',
                isFalse,
              ),
        ),
      );
    });
  });

  group('rejected forms', () {
    test('a superclass is recorded and embedded as the first field', () {
      final env = checkProgram(
        pp('''
$_prelude
$_eqbClass
typeclass Ord[A: Type]: Eqb[A] {
  fun cmp(x: A, y: A): Bool;
}
'''),
      );
      final ord = env.classRegistry['Ord']!;
      expect(ord.superclassName, 'Eqb');
      expect(ord.superclassParameters, ['A']);
      final data = env.lookupData('Ord')!;
      expect(data.params.length, 1);
      expect(data.ctors.single.args.length, 2);
      expect(data.ctors.single.args.first.name, '_super');
      expect(data.ctors.single.args.last.name, 'cmp');
    });

    test('two superclasses are recorded in order and embed two fields', () {
      final env = checkProgram(
        pp('''
$_prelude
typeclass P[A: Type] {
  fun p(x: A): Bool;
}
typeclass Q[A: Type] {
  fun q(x: A): Bool;
}
typeclass R[A: Type]: P[A] & Q[A] {
  fun r(x: A): Bool;
}
'''),
      );
      final r = env.classRegistry['R']!;
      expect(r.superclasses.map((s) => s.className), ['P', 'Q']);
      expect(r.superclasses.map((s) => s.fieldName), ['_super', '_super2']);
      expect(r.superclassParameters, ['A']);
      expect(r.superclassName, 'P');
      expect(r.superclassArgumentExprs, isNotEmpty);
      expect(r.superclasses[1].argumentExprs, isNotEmpty);
      final data = env.lookupData('R')!;
      final ctor = data.ctors.single;
      expect(ctor.args.map((a) => a.name), ['_super', '_super2', 'r']);
      expect(ctor.args[0].type.toString(), contains('P'));
      expect(ctor.args[1].type.toString(), contains('Q'));
    });

    test('a partial instance is rejected naming the missing method', () {
      expect(
        () => checkProgram(pp(_program('impl Eqb[Nat] { }'))),
        throwsA(
          isA<MissingInstanceMethod>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.methodName, 'methodName', 'equals'),
        ),
      );
    });

    test('an unknown method is rejected', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
impl Eqb[Nat] {
  fun nope(x: Nat, y: Nat): Bool := true_;
}
'''),
          ),
        ),
        throwsA(
          isA<UnknownInstanceMethod>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.methodName, 'methodName', 'nope'),
        ),
      );
    });

    test('an unknown class is rejected', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
impl Nope[Nat] {
  fun equals(x: Nat, y: Nat): Bool := true_;
}
'''),
          ),
        ),
        throwsA(
          isA<UnknownTypeclass>().having(
            (e) => e.className,
            'className',
            'Nope',
          ),
        ),
      );
    });

    test('a wrong number of class arguments is rejected', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
impl Eqb {
  fun equals(x: Nat, y: Nat): Bool := true_;
}
'''),
          ),
        ),
        throwsA(
          isA<TypeclassArityMismatch>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.expected, 'expected', 1)
              .having((e) => e.got, 'got', 0),
        ),
      );
    });

    test('an instance method with its own type parameters is rejected', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
impl Eqb[Nat] {
  fun equals[B]{n}(x: Nat, y: Nat): Bool := true_;
}
'''),
          ),
        ),
        throwsA(
          isA<TypeclassUnsupported>().having(
            (e) => e.reason,
            'reason',
            allOf(contains('Eqb.equals'), contains('type parameters')),
          ),
        ),
      );
    });

    test('a constrained instance method type parameter is rejected', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
impl Eqb[Nat] {
  fun equals[B: Eqb](x: Nat, y: Nat): Bool := true_;
}
'''),
          ),
        ),
        throwsA(
          isA<TypeclassUnsupported>().having(
            (e) => e.reason,
            'reason',
            allOf(contains('Eqb.equals'), contains('type parameters')),
          ),
        ),
      );
    });
  });

  group('multi-method classes', () {
    test('a two-method class elaborates both projections and reduces', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Both[A: Type] {
  fun f(x: A): A;
  fun g(x: A): A;
}
impl Both[Nat] {
  fun f(x: Nat): Nat := succ x;
  fun g(x: Nat): Nat := x;
}
val fz: Nat := f zero
val gz: Nat := g zero
'''),
        ),
      );

      final classInfo = env.classRegistry['Both']!;
      expect(classInfo.methods.length, 2);
      expect(env.bindings.where((b) => b.name == 'Both.f'), hasLength(1));
      expect(env.bindings.where((b) => b.name == 'Both.g'), hasLength(1));
      expect(_ctorName(_evalBinding(env, 'fz')), 'succ');
      expect(_ctorName(_evalBinding(env, 'gz')), 'zero');
    });

    test('method types mention the class parameter', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Nested[A: Type] {
  fun f(x: A): A;
  fun g(x: A): A -> A;
}
impl Nested[Nat] {
  fun f(x: Nat): Nat := x;
  fun g(x: Nat): Nat -> Nat := (y: Nat) => y;
}
val gz: Nat := g zero (succ zero)
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'gz')), 'succ');
    });
  });

  group('commutative class dictionaries', () {
    const eqData = '''
data Eq[A: Type]: A -> A -> Prop {
  refl: (x: A) -> Eq A x x;
}
''';

    const classes = '''
typeclass AddMonoid[A: Type] {
  fun add(x: A, y: A): A;
}
typeclass AddGroup[A: Type]: AddMonoid A {
  fun negate(x: A): A;
}
typeclass AddCommGroup[A: Type]: AddGroup A {
  fun addComm(x: A, y: A): Eq A (add x y) (add y x);
}
typeclass Ring[A: Type]: AddGroup A {
  fun multiply(x: A, y: A): A;
}
typeclass CommRing[A: Type]: Ring A {
  fun addComm(x: A, y: A): Eq A (add x y) (add y x);
  fun multiplyComm(x: A, y: A): Eq A (x * y) (y * x);
}
''';

    test('the constructors put the parent first and the laws in order', () {
      final env = checkProgram(pp('$_prelude\n$eqData\n$classes'));

      expect(env.classRegistry['AddCommGroup']!.superclassName, 'AddGroup');
      final groupData = env.lookupData('AddCommGroup')!;
      final groupCtor = groupData.ctors.single;
      expect(groupCtor.name, 'mkAddCommGroup');
      expect(groupCtor.args.map((a) => a.name).toList(), ['_super', 'addComm']);

      expect(env.classRegistry['CommRing']!.superclassName, 'Ring');
      final ringData = env.lookupData('CommRing')!;
      final ringCtor = ringData.ctors.single;
      expect(ringCtor.name, 'mkCommRing');
      expect(ringCtor.args.map((a) => a.name).toList(), [
        '_super',
        'addComm',
        'multiplyComm',
      ]);
    });

    test('a CommRing dictionary constructs through mkCommRing', () {
      // The law field types name the parent `add` and `Ring`'s `multiply`.
      // A constant-zero `AddMonoid Nat` reduces both laws to
      // `Eq Nat zero zero`, so `refl` fills the two fields.
      final env = checkProgram(
        pp('''
$_prelude
$eqData
$classes
impl AddMonoid[Nat] {
  fun add(x: Nat, y: Nat): Nat := zero;
}
val d : CommRing Nat :=
  mkCommRing
    (mkRing
      (mkAddGroup (mkAddMonoid ((y: Nat) => (z: Nat) => zero)) ((y: Nat) => y))
      ((y: Nat) => (z: Nat) => zero))
    ((y: Nat) => (z: Nat) => refl zero)
    ((y: Nat) => (z: Nat) => refl zero)
'''),
      );

      expect(_ctorName(_evalBinding(env, 'd')), 'mkCommRing');
    });
  });

  group('typeclass default method bodies', () {
    Term normalized(TopEnv env, String name) => quote(
      0,
      eval(
        env.bindings.firstWhere((binding) => binding.name == name).term,
        env.toCtx().env,
      ),
    );

    test('a class default fills an omitted instance method', () {
      final env = checkProgram(
        pp('''
$_prelude
typeclass Tag[A: Type] {
  fun tag(x: A): Nat;
  fun describe(x: A): Nat := tag x;
}
impl Tag[Bool] {
  fun tag(x: Bool): Nat := succ zero;
}
val defaulted : Nat := describe true_
val expected : Nat := succ zero
'''),
      );

      final data = env.lookupData('Tag')!;
      expect(data.ctors.single.args.map((arg) => arg.name).toList(), [
        'tag',
        'describe',
      ]);
      expect(normalized(env, 'defaulted'), normalized(env, 'expected'));
    });

    test('an instance override replaces the class default', () {
      final env = checkProgram(
        pp('''
$_prelude
typeclass Tag[A: Type] {
  fun tag(x: A): Nat;
  fun describe(x: A): Nat := tag x;
}
impl Tag[Bool] {
  fun tag(x: Bool): Nat := succ zero;
  fun describe(x: Bool): Nat := succ (succ zero);
}
val overridden : Nat := describe true_
val expected : Nat := succ (succ zero)
'''),
      );

      expect(normalized(env, 'overridden'), normalized(env, 'expected'));
    });

    test('a default may use an earlier default', () {
      final env = checkProgram(
        pp('''
$_prelude
typeclass Chain[A: Type] {
  fun base(x: A): Nat;
  fun mid(x: A): Nat := base x;
  fun top(x: A): Nat := mid x;
}
impl Chain[Bool] {
  fun base(x: Bool): Nat := succ zero;
}
val chained : Nat := top true_
val expected : Nat := succ zero
'''),
      );

      expect(normalized(env, 'chained'), normalized(env, 'expected'));
    });

    test('a default without a superclass keeps its arity', () {
      final env = checkProgram(
        pp('''
$_prelude
typeclass Tag[A: Type] {
  fun tag(x: A): Nat;
  fun describe(x: A): Nat := tag x;
}
impl Tag[Bool] {
  fun tag(x: Bool): Nat := succ zero;
}
val defaulted : Nat := describe true_
val expected : Nat := succ zero
'''),
      );

      // A, the earlier `tag`, and `x`: the default gains no binder when
      // there is no superclass.
      var term = env.classRegistry['Tag']!.defaults['describe']!;
      var lambdas = 0;
      while (term is TLam) {
        lambdas++;
        term = term.body;
      }
      expect(lambdas, 3);
      expect(normalized(env, 'defaulted'), normalized(env, 'expected'));
    });

    test('a default may reference an immediate superclass method', () {
      // The parent's parameter is named X and the child's A, so the
      // parent method type elaborates only if the class binder is named
      // the way the parent names it. The parent `equals` returns its
      // second argument at true_ and true_ at false_, so the two calls
      // distinguish the parent method from a constant.
      final env = checkProgram(
        pp('''
$_prelude
typeclass Eqb[X: Type] {
  fun equals(x: X, y: X): Bool;
}
typeclass Ord[A: Type]: Eqb[A] {
  fun compare(x: A, y: A): Bool;
  fun notEquals(x: A, y: A): Bool := equals x y;
}
impl Eqb[Bool] {
  fun equals(x: Bool, y: Bool): Bool := match x {
    case true_ => y
    case false_ => true_
  };
}
impl Ord[Bool] {
  fun compare(x: Bool, y: Bool): Bool := true_;
}
val notTrue : Bool := notEquals true_ false_
val notFalse : Bool := notEquals false_ true_
val expectedNotTrue : Bool := false_
val expectedNotFalse : Bool := true_
'''),
      );

      expect(normalized(env, 'notTrue'), normalized(env, 'expectedNotTrue'));
      expect(normalized(env, 'notFalse'), normalized(env, 'expectedNotFalse'));
    });

    test('a default reaches a permuted superclass application', () {
      // The parent applies its two parameters in the opposite order, so
      // the parent method type names the child's B before its A. The
      // elaborated parent binder must still match the dictionary field.
      final env = checkProgram(
        pp('''
$_prelude
typeclass Rel[X: Type, Y: Type] {
  fun rel(x: X, y: Y): Bool;
}
typeclass Swapped[A: Type, B: Type]: Rel[B, A] {
  fun other(x: A, y: B): Bool := rel y x;
}
impl Rel[Bool, Nat] {
  fun rel(x: Bool, y: Nat): Bool := x;
}
impl Swapped[Nat, Bool] {
  fun other(x: Nat, y: Bool): Bool := true_;
}
val viaParent : Bool := other zero true_
val expected : Bool := true_
'''),
      );

      expect(normalized(env, 'viaParent'), normalized(env, 'expected'));
    });

    test('a parent method type may name an earlier parent method', () {
      // A parent law's type mentions the parent's own operations, as the
      // algebra classes do. The default binds the parent methods in order
      // so the law's type elaborates against those binders, not against
      // projections that would need a dictionary.
      final env = checkProgram(
        pp('''
$_prelude
data Eq[A: Type]: A -> A -> Prop {
  refl: (x: A) -> Eq A x x;
}
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
  fun eqRefl(x: A): Eq Bool (equals x x) true_;
}
typeclass Ord[A: Type]: Eqb[A] {
  fun compare(x: A, y: A): Bool;
  fun notEquals(x: A, y: A): Bool := equals x y;
}
impl Eqb[Bool] {
  fun equals(x: Bool, y: Bool): Bool := true_;
  fun eqRefl(x: Bool): Eq Bool (equals x x) true_ := refl true_;
}
impl Ord[Bool] {
  fun compare(x: Bool, y: Bool): Bool := true_;
}
val result : Bool := notEquals true_ false_
val expected : Bool := true_
'''),
      );

      expect(normalized(env, 'result'), normalized(env, 'expected'));
    });

    test('a method without a default still requires an instance body', () {
      expect(
        () => checkProgram(
          pp('''
$_prelude
typeclass Required[A: Type] { fun need(x: A): Nat; }
impl Required[Bool] { }
'''),
        ),
        throwsA(
          isA<MissingInstanceMethod>()
              .having((e) => e.className, 'className', 'Required')
              .having((e) => e.methodName, 'methodName', 'need'),
        ),
      );
    });

    test('a forward default reference is rejected with a reason', () {
      expect(
        () => checkProgram(
          pp('''
$_prelude
typeclass Forward[A: Type] {
  fun first(x: A): Nat := second x;
  fun second(x: A): Nat;
}
'''),
        ),
        throwsA(
          isA<TypeclassUnsupported>().having(
            (e) => e.reason,
            'reason',
            allOf(contains('declared earlier'), contains('second')),
          ),
        ),
      );
    });

    test('a forward default reference inside a by block is rejected', () {
      expect(
        () => checkProgram(
          pp('''
$_prelude
typeclass Forward[A: Type] {
  fun first(x: A): Nat := by { exact second x };
  fun second(x: A): Nat;
}
'''),
        ),
        throwsA(
          isA<TypeclassUnsupported>().having(
            (e) => e.reason,
            'reason',
            allOf(contains('declared earlier'), contains('second')),
          ),
        ),
      );
    });

    test('a tactic binder named like a later method is not forwarded', () {
      final env = checkProgram(
        pp('''
$_prelude
typeclass Forward[A: Type] {
  fun first(x: A): Nat := by {
    have second : Nat := zero;
    exact second
  };
  fun second(x: A): Nat;
}
impl Forward[Nat] {
  fun second(x: Nat): Nat := zero;
}
val result : Nat := first zero
val expected : Nat := zero
'''),
      );

      expect(normalized(env, 'result'), normalized(env, 'expected'));
    });

    test('a self default reference is rejected with a reason', () {
      expect(
        () => checkProgram(
          pp('''
$_prelude
typeclass Self[A: Type] {
  fun loop(x: A): Nat := loop x;
}
'''),
        ),
        throwsA(
          isA<TypeclassUnsupported>().having(
            (e) => e.reason,
            'reason',
            allOf(contains('declared earlier'), contains('loop')),
          ),
        ),
      );
    });

    test('a default instantiates the class type parameter', () {
      final env = checkProgram(
        pp('''
$_prelude
typeclass Identity[A: Type] {
  fun id(x: A): A := x;
  fun need(x: A): A;
}
impl Identity[Bool] {
  fun need(x: Bool): Bool := x;
}
val result : Bool := id true_
val expected : Bool := true_
'''),
      );

      expect(normalized(env, 'result'), normalized(env, 'expected'));
    });

    test('a class parameter with a later method name is not forwarded', () {
      final env = checkProgram(
        pp('''
$_prelude
typeclass Shadow[second: Type] {
  fun first(x: second): second := { val y: second := x; y };
  fun second(x: second): second;
}
impl Shadow[Bool] {
  fun second(x: Bool): Bool := x;
}
val selected : Bool := first true_
val expected : Bool := true_
'''),
      );

      expect(normalized(env, 'selected'), normalized(env, 'expected'));
    });
  });
}
