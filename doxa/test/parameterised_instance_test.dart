/// Parameterised instances: `impl[A: Eqb] Eqb[List A]`, template matching,
/// and recursive constraint discharge.
library;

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
data List[A: Type] : Type { nil : List A; cons : A -> List A -> List A; }
data Pair[A: Type, B: Type] : Type { pair : A -> B -> Pair A B; }
''';

const _eqbClass = '''
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
''';

const _andb = '''
fun andb(a: Bool, b: Bool): Bool := match a {
  case true_ => b
  case false_ => false_
}
''';

/// Structural helper for the Nat instance.
const _natHelper = '''
fun equalsNat(x: Nat, y: Nat): Bool := match x {
  case zero => match y {
    case zero => true_
    case succ _ => false_
  }
  case succ n => match y {
    case zero => false_
    case succ m => equalsNat n m
  }
}
''';

const _natInstance = '''
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := equalsNat x y;
}
''';

/// Structural helper for the List instance.
///
/// The helper carries the class constraint, so `equals` on the element type
/// uses its dictionary. The tail call passes the explicit type argument;
/// the structural check counts it before comparing the designated value
/// position. The instance delegates to this function as the standard library
/// does; a direct recursive instance method is also accepted.
const _listHelper = '''
fun equalsList[A: Eqb](xs: List A, ys: List A): Bool {struct xs} := match xs {
  case nil => match ys {
    case nil => true_
    case cons _ _ => false_
  }
  case cons h t => match ys {
    case nil => false_
    case cons h2 t2 => andb (equals h h2) (equalsList A t t2)
  }
}
''';

const _listInstance = '''
impl[A: Eqb] Eqb[List A] {
  fun equals(x: List A, y: List A): Bool := equalsList A x y;
}
''';

String _program(String body) =>
    '$_prelude\n$_eqbClass\n$_andb\n$_natHelper\n$_listHelper\n$body';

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
  group('parameterised instances', () {
    test('a List instance is a binding with explicit parameters and '
        'reduces at List Nat', () {
      final env = checkProgram(
        pp(
          _program('''
$_natInstance
$_listInstance
val r: Bool := equals (cons zero nil) (cons zero nil)
'''),
        ),
      );

      final list = env.bindings.firstWhere((b) => b.name == '_impl_Eqb_List');
      // (A: Type) -> (inst: Eqb A) -> Eqb (List A)
      final pA = list.type as TPi;
      expect(pA.icit, Icit.explicit);
      expect(pA.domain, const TType(LLevel(0)));
      final pDict = pA.codomain as TPi;
      expect(pDict.icit, Icit.explicit);
      final dictType = pDict.domain as TData;
      expect(dictType.name, 'Eqb');
      final resultType = pDict.codomain as TData;
      expect(resultType.name, 'Eqb');
      expect((resultType.args.single as TData).name, 'List');

      final info = env.classRegistry['Eqb']!.instances.firstWhere(
        (i) => i.targetHead == 'List',
      );
      expect(info.targetParameters, ['A']);
      expect(info.parameters, ['A']);
      expect(info.constraints.length, 1);
      expect(info.constraints.single.className, 'Eqb');
      expect(info.constraints.single.parameterName, 'A');

      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('the helper-based instance recurses on the tail and reduces', () {
      final env = checkProgram(
        pp(
          _program('''
$_natInstance
$_listInstance
val r: Bool := equals (cons zero (cons zero nil)) (cons zero (cons zero nil))
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('nested lists resolve through the same instance twice', () {
      final env = checkProgram(
        pp(
          _program('''
$_natInstance
$_listInstance
val r: Bool := equals (cons (cons zero nil) nil) (cons (cons zero nil) nil)
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });

    test('a missing element instance names the inner class and type', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
$_listInstance
val xs: List Bool := nil
val bad: Bool := equals xs xs
'''),
          ),
        ),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'Bool'),
        ),
      );
    });

    test('a List instance does not match a Nat goal', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
$_listInstance
val bad: Bool := equals zero zero
'''),
          ),
        ),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'Nat'),
        ),
      );
    });

    test('a second List instance is rejected as overlapping', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
$_listInstance
$_listInstance
'''),
          ),
        ),
        throwsA(
          isA<OverlappingInstances>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', contains('List')),
        ),
      );
    });

    test('a bare parameter target selects and reduces', () {
      final env = checkProgram(
        pp(
          _program('''
impl[A: Type] Eqb[A] {
  fun equals(x: A, y: A): Bool := true_;
}
val natResult: Bool := equals zero zero
val boolResult: Bool := equals true_ false_
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'natResult')), 'true_');
      expect(_ctorName(_evalBinding(env, 'boolResult')), 'true_');
      final info = env.classRegistry['Eqb']!.instances.single;
      expect(info.targetHeads, ['*']);
      expect(info.targetWildcards, ['A']);
      expect(info.bindingName, startsWith('_impl_Eqb_any_'));
    });

    test('a closed target selects its instantiation and not another', () {
      final env = checkProgram(
        pp(
          _program('''
impl Eqb[List Nat] {
  fun equals(x: List Nat, y: List Nat): Bool := true_;
}
val xs: List Nat := nil
val ok: Bool := equals xs xs
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'ok')), 'true_');
      final info = env.classRegistry['Eqb']!.instances.single;
      expect(info.targetHeads, ['List']);
      expect(info.bindingName, startsWith('_impl_Eqb_List_'));
      expect(info.bindingName, isNot('_impl_Eqb_List'));

      expect(
        () => checkProgram(
          pp(
            _program('''
impl Eqb[List Nat] {
  fun equals(x: List Nat, y: List Nat): Bool := true_;
}
val ys: List Bool := nil
val bad: Bool := equals ys ys
'''),
          ),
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

    test('a repeated parameter target requires both occurrences to agree', () {
      final env = checkProgram(
        pp(
          _program('''
$_natInstance
impl[A: Eqb] Eqb[Pair A A] {
  fun equals(x: Pair A A, y: Pair A A): Bool := true_;
}
val p: Pair Nat Nat := pair zero zero
val ok: Bool := equals p p
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'ok')), 'true_');
      final info = env.classRegistry['Eqb']!.instances.firstWhere(
        (i) => i.targetHead == 'Pair',
      );
      expect(info.targetParameters, ['A', 'A']);
      expect(info.bindingName, startsWith('_impl_Eqb_Pair_'));
      expect(info.bindingName, isNot('_impl_Eqb_Pair'));

      expect(
        () => checkProgram(
          pp(
            _program('''
$_natInstance
impl[A: Eqb] Eqb[Pair A A] {
  fun equals(x: Pair A A, y: Pair A A): Bool := true_;
}
val q: Pair Nat Bool := pair zero true_
val bad: Bool := equals q q
'''),
          ),
        ),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having(
                (e) => e.targetType,
                'targetType',
                allOf(contains('Pair'), contains('Nat'), contains('Bool')),
              ),
        ),
      );
    });

    test('two closed targets for the same head coexist deterministically', () {
      const closedNat = '''
impl Eqb[List Nat] {
  fun equals(x: List Nat, y: List Nat): Bool := true_;
}
''';
      const closedBool = '''
impl Eqb[List Bool] {
  fun equals(x: List Bool, y: List Bool): Bool := false_;
}
''';
      final env = checkProgram(
        pp(
          _program('''
$closedNat
$closedBool
val xs: List Nat := nil
val ys: List Bool := nil
val natResult: Bool := equals xs xs
val boolResult: Bool := equals ys ys
'''),
        ),
      );

      final instances = env.classRegistry['Eqb']!.instances;
      expect(instances.length, 2);
      final names = [for (final instance in instances) instance.bindingName]
        ..sort();
      expect(names.toSet().length, 2);
      expect(_ctorName(_evalBinding(env, 'natResult')), 'true_');
      expect(_ctorName(_evalBinding(env, 'boolResult')), 'false_');

      final reordered = checkProgram(
        pp(
          _program('''
$closedBool
$closedNat
'''),
        ),
      );
      final reorderedNames = [
        for (final instance in reordered.classRegistry['Eqb']!.instances)
          instance.bindingName,
      ]..sort();
      expect(reorderedNames, names);
    });

    test(
      'a closed target is more specific than a generic target at search',
      () {
        const defs = '''
impl Eqb[List Nat] {
  fun equals(x: List Nat, y: List Nat): Bool := true_;
}
impl[A: Type] Eqb[List A] {
  fun equals(x: List A, y: List A): Bool := false_;
}
''';
        final registered = checkProgram(pp(_program(defs)));
        final instances = registered.classRegistry['Eqb']!.instances;
        expect(instances.length, 2);
        final names = [for (final instance in instances) instance.bindingName];
        expect(names, contains('_impl_Eqb_List'));
        expect(
          names.where((name) => name.startsWith('_impl_Eqb_List_')).length,
          1,
        );

        final env = checkProgram(
          pp(
            _program('''
$defs
val xs: List Nat := nil
val ys: List Bool := nil
val natResult: Bool := equals xs xs
val boolResult: Bool := equals ys ys
'''),
          ),
        );
        expect(_ctorName(_evalBinding(env, 'natResult')), 'true_');
        expect(_ctorName(_evalBinding(env, 'boolResult')), 'false_');
      },
    );

    test('a repeated-parameter pattern is more specific than a distinct '
        'parameter pattern', () {
      final env = checkProgram(
        pp(
          _program('''
impl[A: Type, B: Type] Eqb[Pair A B] {
  fun equals(x: Pair A B, y: Pair A B): Bool := false_;
}
impl[A: Type] Eqb[Pair A A] {
  fun equals(x: Pair A A, y: Pair A A): Bool := true_;
}
val same: Pair Nat Nat := pair zero zero
val mixed: Pair Nat Bool := pair zero true_
val sameResult: Bool := equals same same
val mixedResult: Bool := equals mixed mixed
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'sameResult')), 'true_');
      expect(_ctorName(_evalBinding(env, 'mixedResult')), 'false_');
    });

    test('a nested closed subterm is more specific than a generic subterm', () {
      final env = checkProgram(
        pp(
          _program('''
impl[B: Type] Eqb[Pair (List Nat) B] {
  fun equals(x: Pair (List Nat) B, y: Pair (List Nat) B): Bool := true_;
}
impl[A: Type, B: Type] Eqb[Pair (List A) B] {
  fun equals(x: Pair (List A) B, y: Pair (List A) B): Bool := false_;
}
val natPair: Pair (List Nat) Bool := pair nil true_
val boolPair: Pair (List Bool) Bool := pair nil true_
val natResult: Bool := equals natPair natPair
val boolResult: Bool := equals boolPair boolPair
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'natResult')), 'true_');
      expect(_ctorName(_evalBinding(env, 'boolResult')), 'false_');
    });

    test('incomparable patterns report both maximal binding names', () {
      const defs = '''
impl[A: Type] Eqb[Pair Nat A] {
  fun equals(x: Pair Nat A, y: Pair Nat A): Bool := true_;
}
impl[B: Type] Eqb[Pair B Bool] {
  fun equals(x: Pair B Bool, y: Pair B Bool): Bool := false_;
}
''';
      final registered = checkProgram(pp(_program(defs)));
      final names = [
        for (final instance in registered.classRegistry['Eqb']!.instances)
          instance.bindingName,
      ];
      expect(names.length, 2);

      final source = _program('''
$defs
val p: Pair Nat Bool := pair zero true_
val bad: Bool := equals p p
''');
      final use = source.indexOf('equals p p');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<OverlappingInstances>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'Pair Nat Bool')
              .having((e) => e.instanceNames, 'instanceNames', names)
              .having(
                (e) => e.span,
                'span',
                DoxaSpan(use, use + 'equals p p'.length),
              ),
        ),
      );
    });

    test('a most-specific constraint failure does not fall back', () {
      expect(
        () => checkProgram(
          pp(
            _program('''
impl[A: Type, B: Type] Eqb[Pair A B] {
  fun equals(x: Pair A B, y: Pair A B): Bool := false_;
}
impl[A: Eqb] Eqb[Pair A A] {
  fun equals(x: Pair A A, y: Pair A A): Bool := true_;
}
val p: Pair Nat Nat := pair zero zero
val bad: Bool := equals p p
'''),
          ),
        ),
        throwsA(
          isA<NoInstanceFound>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'Nat'),
        ),
      );
    });

    test('alpha-equivalent target patterns are rejected at registration', () {
      final source = _program('''
impl[A: Eqb] Eqb[List A] {
  fun equals(x: List A, y: List A): Bool := true_;
}
impl[B: Eqb] Eqb[List B] {
  fun equals(x: List B, y: List B): Bool := false_;
}
''');
      final second = source.lastIndexOf('impl[B: Eqb]');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<OverlappingInstances>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', contains('List'))
              .having((e) => e.span, 'span', DoxaSpan(second, source.length)),
        ),
      );

      final repeated = _program('''
impl[A: Eqb] Eqb[Pair A A] {
  fun equals(x: Pair A A, y: Pair A A): Bool := true_;
}
impl[B: Eqb] Eqb[Pair B B] {
  fun equals(x: Pair B B, y: Pair B B): Bool := false_;
}
''');
      final repeatedSecond = repeated.lastIndexOf('impl[B: Eqb]');
      expect(
        () => checkProgram(pp(repeated)),
        throwsA(
          isA<OverlappingInstances>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', contains('Pair'))
              .having(
                (e) => e.span,
                'span',
                DoxaSpan(repeatedSecond, repeated.length),
              ),
        ),
      );
    });

    test('permuted parameter declarations with a distinct-parameter target '
        'overlap', () {
      final source = _program('''
impl[A: Type, B: Type] Eqb[Pair A B] {
  fun equals(x: Pair A B, y: Pair A B): Bool := true_;
}
impl[B: Type, A: Type] Eqb[Pair A B] {
  fun equals(x: Pair A B, y: Pair A B): Bool := false_;
}
''');
      final second = source.lastIndexOf('impl[B: Type, A: Type]');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<OverlappingInstances>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', contains('Pair'))
              .having((e) => e.span, 'span', DoxaSpan(second, source.length)),
        ),
      );
    });

    test('permuted parameter declarations with a repeated-parameter target '
        'overlap', () {
      final source = _program('''
typeclass Two[A: Type, B: Type] {
  fun tag(x: A, y: B): B;
}
impl[A: Type, B: Type] Two[Pair A A, B] {
  fun tag(x: Pair A A, y: B): B := y;
}
impl[B: Type, A: Type] Two[Pair A A, B] {
  fun tag(x: Pair A A, y: B): B := y;
}
''');
      final second = source.lastIndexOf('impl[B: Type, A: Type]');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<OverlappingInstances>()
              .having((e) => e.className, 'className', 'Two')
              .having(
                (e) => e.targetType,
                'targetType',
                allOf(contains('Two'), contains('Pair')),
              )
              .having((e) => e.span, 'span', DoxaSpan(second, source.length)),
        ),
      );
    });

    test(
      'an instance parameter absent from the target is rejected by name',
      () {
        expect(
          () => checkProgram(
            pp(
              _program('''
impl[A: Type] Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := true_;
}
'''),
            ),
          ),
          throwsA(
            isA<UnsupportedInstanceTarget>()
                .having((e) => e.className, 'className', 'Eqb')
                .having(
                  (e) => e.reason,
                  'reason',
                  allOf(
                    contains('"A"'),
                    contains('does not occur in the target'),
                    contains('cannot be determined'),
                  ),
                ),
          ),
        );

        expect(
          () => checkProgram(
            pp(
              _program('''
typeclass Tag[A: Type, B: Type] {
  fun tag(x: A, y: B): B;
}
impl[A: Type]{n: Nat} Tag[A, Nat] {
  fun tag(x: A, y: Nat): Nat := y;
}
'''),
            ),
          ),
          throwsA(
            isA<UnsupportedInstanceTarget>()
                .having((e) => e.className, 'className', 'Tag')
                .having(
                  (e) => e.reason,
                  'reason',
                  allOf(
                    contains('"n"'),
                    contains('does not occur in the target'),
                    contains('cannot be determined'),
                  ),
                ),
          ),
        );
      },
    );

    test(
      'a constrained parameter uses the matched type and a local dictionary',
      () {
        final env = checkProgram(
          pp(
            _program('''
$_natInstance
$_listInstance
fun localList(xs: List Nat): Bool := {
  val d: Eqb Nat := mkEqb ((x: Nat) => (y: Nat) => false_);
  equals xs xs
}
val globalResult: Bool := equals (cons zero nil) (cons zero nil)
val localResult: Bool := localList (cons zero nil)
'''),
          ),
        );

        expect(_ctorName(_evalBinding(env, 'globalResult')), 'true_');
        expect(_ctorName(_evalBinding(env, 'localResult')), 'false_');
      },
    );

    test('a deep non-cyclic nested List chain reduces successfully', () {
      var deep = 'Nat';
      for (var i = 0; i < 10; i++) {
        deep = 'List ($deep)';
      }
      final env = checkProgram(
        pp(
          _program('''
$_natInstance
$_listInstance
val deep: $deep := nil
val ok: Bool := equals deep deep
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'ok')), 'true_');
    }, timeout: const Timeout(Duration(seconds: 5)));

    test(
      'a chain past the configured backstop reports the depth diagnostic',
      () {
        var deep = 'Nat';
        for (var i = 0; i < 5; i++) {
          deep = 'List ($deep)';
        }
        final source = _program('''
$_natInstance
$_listInstance
val deep: $deep := nil
val bad: Bool := equals deep deep
''');
        final use = source.indexOf('equals deep deep');
        expect(
          () => checkProgram(pp(source), instanceSearchBackstop: 4),
          throwsA(
            isA<InstanceSearchDepthExceeded>()
                .having((e) => e.className, 'className', 'Eqb')
                .having((e) => e.targetType, 'targetType', 'List Nat')
                .having((e) => e.depth, 'depth', 4)
                .having(
                  (e) => e.span,
                  'span',
                  DoxaSpan(use, use + 'equals deep deep'.length),
                ),
          ),
        );
      },
      timeout: const Timeout(Duration(seconds: 5)),
    );

    test('the instance body uses the element dictionary, including through '
        'a constrained call', () {
      final env = checkProgram(
        pp(
          _program('''
$_natInstance
$_listInstance
fun sameList[A: Eqb](xs: List A, ys: List A): Bool := equals xs ys
val r: Bool := sameList Nat (cons zero nil) (cons zero nil)
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });
  });

  group('instance search termination', () {
    test('a self-cycle reports InstanceSearchCycle', () {
      final source = _program('''
typeclass Loop[A: Type] {
  fun loop(x: A): Bool;
}
impl[A: Loop] Loop[A] {
  fun loop(x: A): Bool := true_;
}
val bad: Bool := loop zero
''');
      final use = source.indexOf('loop zero');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<InstanceSearchCycle>()
              .having((e) => e.className, 'className', 'Loop')
              .having((e) => e.targetType, 'targetType', 'Nat')
              .having(
                (e) => e.span,
                'span',
                DoxaSpan(use, use + 'loop zero'.length),
              ),
        ),
      );
    }, timeout: const Timeout(Duration(seconds: 5)));

    test('a mutual cycle between two classes reports InstanceSearchCycle', () {
      final source = _program('''
typeclass Ping[A: Type] {
  fun ping(x: A): Bool;
}
typeclass Pong[A: Type] {
  fun pong(x: A): Bool;
}
impl[A: Pong] Ping[A] {
  fun ping(x: A): Bool := true_;
}
impl[A: Ping] Pong[A] {
  fun pong(x: A): Bool := true_;
}
val bad: Bool := ping zero
''');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<InstanceSearchCycle>()
              .having((e) => e.className, 'className', 'Ping')
              .having((e) => e.targetType, 'targetType', 'Nat'),
        ),
      );
    }, timeout: const Timeout(Duration(seconds: 5)));

    test('a cycle in the only derived subclass provider is reported', () {
      final source = _program('''
typeclass Base[A: Type] {
  fun base(x: A): Bool;
}
typeclass Sub[A: Type]: Base[A] {
  fun sub(x: A): Bool;
}
impl[A: Base] Sub[A] {
  fun sub(x: A): Bool := true_;
}
val bad: Bool := base zero
''');
      final use = source.indexOf('base zero');
      expect(
        () => checkProgram(pp(source)),
        throwsA(
          isA<InstanceSearchCycle>()
              .having((e) => e.className, 'className', 'Base')
              .having((e) => e.targetType, 'targetType', 'Nat')
              .having(
                (e) => e.span,
                'span',
                DoxaSpan(use, use + 'base zero'.length),
              ),
        ),
      );
    }, timeout: const Timeout(Duration(seconds: 5)));

    test('another direct subclass provider still succeeds after a cycle', () {
      final env = checkProgram(
        pp(
          _program('''
typeclass Base[A: Type] {
  fun base(x: A): Bool;
}
typeclass Bad[A: Type]: Base[A] {
  fun bad(x: A): Bool;
}
typeclass Good[A: Type]: Base[A] {
  fun good(x: A): Bool;
}
impl[A: Base] Bad[A] {
  fun bad(x: A): Bool := true_;
}
fun viaGood[A: Type](d: Good A, x: A): Bool := base x
'''),
        ),
      );

      expect(env.bindings.any((b) => b.name == 'viaGood'), isTrue);
    }, timeout: const Timeout(Duration(seconds: 5)));

    test('ImportState validates and defaults the search backstop', () {
      expect(
        ImportState().instanceSearchBackstop,
        defaultInstanceSearchBackstop,
      );
      expect(ImportState(instanceSearchBackstop: 3).instanceSearchBackstop, 3);
      expect(() => ImportState(instanceSearchBackstop: 0), throwsArgumentError);
      expect(
        () => ImportState(instanceSearchBackstop: -2),
        throwsArgumentError,
      );
    });

    test('elabProgram honors and preserves the configured backstop', () {
      var deep = 'Nat';
      for (var i = 0; i < 5; i++) {
        deep = 'List ($deep)';
      }
      final source = _program('''
$_natInstance
$_listInstance
val deep: $deep := nil
val bad: Bool := equals deep deep
''');
      expect(
        () => elabProgram(pp(source), instanceSearchBackstop: 4),
        throwsA(
          isA<InstanceSearchDepthExceeded>()
              .having((e) => e.className, 'className', 'Eqb')
              .having((e) => e.targetType, 'targetType', 'List Nat')
              .having((e) => e.depth, 'depth', 4),
        ),
      );

      final env = elabProgram(
        pp(_program('val x: Bool := true_')),
        instanceSearchBackstop: 7,
      );
      expect(env.importState.instanceSearchBackstop, 7);
    });
  });

  group('instance self-resolution', () {
    test('a bare instance body non-structural self-call reports '
        'NonStructuralRecursion at the call span', () {
      const body = '''
data Void : Type {}
typeclass Boom[A: Type] {
  fun boom(x: A): Void;
}
impl Boom[Nat] {
  fun boom(x: Nat): Void := boom x;
}
val v : Void := boom zero
''';
      final source = _program(body);
      final callStart = source.indexOf('boom x', source.indexOf(':= boom'));
      expect(
        () => checkProgram(pp(source)),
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

    test('a parameterised instance body non-structural self-call reports '
        'NonStructuralRecursion at the call span', () {
      const body = '''
data Void : Type {}
typeclass Boom[A: Type] {
  fun boom(x: A): Void;
}
impl[A: Type] Boom[List A] {
  fun boom(x: List A): Void := boom x;
}
val xs : List Nat := nil
val v : Void := boom xs
''';
      final source = _program(body);
      final callStart = source.indexOf('boom x', source.indexOf(':= boom'));
      expect(
        () => checkProgram(pp(source)),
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

    test('a direct recursive List instance method reduces on a strict '
        'sub-term', () {
      final env = checkProgram(
        pp(
          _program('''
$_natInstance
impl[A: Eqb] Eqb[List A] {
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
val r: Bool := equals (cons zero (cons zero nil)) (cons zero (cons zero nil))
val d: Bool := equals (cons zero nil) (cons (succ zero) nil)
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
      expect(_ctorName(_evalBinding(env, 'd')), 'false_');
      final helpers =
          env.bindings
              .where((b) => b.instanceHelperMethod == 'equals')
              .toList();
      expect(helpers, hasLength(1));
      expect(helpers.single.recDecreasingArg, isNotNull);
    });

    test('a class-qualified recursive instance method reduces', () {
      final env = checkProgram(
        pp(
          _program('''
$_natInstance
impl[A: Eqb] Eqb[List A] {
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
val r: Bool := equals (cons zero nil) (cons zero nil)
'''),
        ),
      );

      expect(_ctorName(_evalBinding(env, 'r')), 'true_');
    });
  });
}
