/// Recursive instance methods through tooling: structured output, incremental
/// checking, CLI/web diagnostics, export, independent checking, and REPL.
library;

import 'dart:convert';
import 'dart:io';

import 'package:doxa/doxa.dart';
import 'package:doxa_tooling/src/core_term.dart';
import 'package:doxa_tooling/src/export.dart';
import 'package:doxa_tooling/src/output.dart';
import 'package:doxa_tooling/src/repl.dart';
import 'package:doxa_tooling/src/web_check.dart';
import 'package:test/test.dart';

const _program = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
data List[A: Type] : Type { nil : List A; cons : A -> List A -> List A; }
fun andb(a: Bool, b: Bool): Bool := match a {
  case true_ => b
  case false_ => false_
}
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := true_;
}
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
val r : Bool := equals (cons zero nil) (cons zero nil)
fun sameList(xs: List Nat, ys: List Nat): Bool := equals xs ys
''';

const _singleMeasureProgram = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data No : Prop {}
data List[A: Type] : Type { nil : List A; cons : A -> List A -> List A; }
fun natRel(a: Nat, b: Nat): Prop := No
fun natWf(x: Nat): Acc Nat natRel x := match x {
  case zero => accIntro zero ((y: Nat) => (h: No) => No.rec ((_: No) => Acc Nat natRel y) h)
  case succ n => accIntro (succ n) ((y: Nat) => (h: No) => No.rec ((_: No) => Acc Nat natRel y) h)
}
typeclass C[A: Type] {
  fun f(x: A, n: Nat, h: No): A;
}
impl [A: Type] C[List A] {
  fun f(xs: List A, n: Nat, h: No): List A decreases (n) using (natRel, natWf) decreasing_by {
    exact h
    } := match n {
    case zero => xs
    case succ n_ => C.f xs n_ h
  };
}
''';

const _plainPropLibrary = '''
fun natRel(a: Nat, b: Nat): Prop := No
fun natWf(x: Nat): Acc Nat natRel x := match x {
  case zero => accIntro zero ((y: Nat) => (h: No) => No.rec ((_: No) => Acc Nat natRel y) h)
  case succ n => accIntro (succ n) ((y: Nat) => (h: No) => No.rec ((_: No) => Acc Nat natRel y) h)
}
''';

const _plainPropProgram = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data No : Prop {}
$_plainPropLibrary
typeclass C[A: Type] {
  fun f(x: A, n: Nat): Eq Nat zero zero;
}
impl C[Nat] {
  fun f(x: Nat, n: Nat): Eq Nat zero zero
    decreases (n) := match n {
    case zero => refl zero
    case succ n_ => C.f x n_
  };
}
val r : Eq Nat zero zero := C.f zero zero
''';

Map<String, Object?> _json(String text) =>
    jsonDecode(text) as Map<String, Object?>;

String? _normalForm(CheckOutput output, String name) {
  final declarations = switch (output) {
    CheckSuccess(:final declarations) => declarations,
    CheckFailure(:final declarations) => declarations,
  };
  final declaration = declarations.firstWhere((d) => d.name == name);
  return declaration.normalForm;
}

void main() {
  group('recursive instance methods in tooling', () {
    test('checkSourceOutput returns normal forms for the method and a value '
        'that calls it', () {
      final output = checkSourceOutput(_program, filename: 'test.doxa');
      expect(output, isA<CheckSuccess>());
      expect(_normalForm(output, 'r'), 'true_');
      expect(
        _normalForm(output, 'sameList'),
        allOf(
          contains('_impl_Eqb_List__equals'),
          contains('xs'),
          contains('ys'),
        ),
      );
    });

    test('import resolution accepts a recursive instance method and reduces a '
        'caller', () {
      final dir = Directory.systemTemp.createTempSync('doxa-rec-import-');
      addTearDown(() => dir.deleteSync(recursive: true));
      File('${dir.path}/rec.doxa').writeAsStringSync(_program);
      final root = File('${dir.path}/root.doxa')..writeAsStringSync('''
import "rec.doxa"
val imported : Bool := equals (cons zero nil) (cons zero nil)
''');
      final output = checkSourceOutput(
        root.readAsStringSync(),
        filename: root.path,
      );
      expect(output, isA<CheckSuccess>());
      expect(_normalForm(output, 'imported'), 'true_');
    });

    test('IncrementalCheckSession rechecks the instance and updates normal '
        'forms', () {
      final session = IncrementalCheckSession(filename: 'incremental.doxa');
      final initial = session.update(_program);
      expect(initial, isA<CheckSuccess>());
      expect(_normalForm(initial, 'r'), 'true_');
      expect(initial.toJson(), checkSourceOutput(_program).toJson());

      const changed = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
data List[A: Type] : Type { nil : List A; cons : A -> List A -> List A; }
fun andb(a: Bool, b: Bool): Bool := match a {
  case true_ => b
  case false_ => false_
}
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := false_;
}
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
val r : Bool := equals (cons zero nil) (cons zero nil)
fun sameList(xs: List Nat, ys: List Nat): Bool := equals xs ys
''';
      final output = session.update(changed);
      expect(output, isA<CheckSuccess>());
      expect(_normalForm(output, 'r'), 'false_');
      expect(session.lastRecheckStart, 5);
      expect(output.toJson(), checkSourceOutput(changed).toJson());

      const changedInstance = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
data List[A: Type] : Type { nil : List A; cons : A -> List A -> List A; }
fun andb(a: Bool, b: Bool): Bool := match a {
  case true_ => b
  case false_ => false_
}
typeclass Eqb[A: Type] {
  fun equals(x: A, y: A): Bool;
}
impl Eqb[Nat] {
  fun equals(x: Nat, y: Nat): Bool := false_;
}
impl [A: Eqb] Eqb[List A] {
  fun equals(x: List A, y: List A): Bool := match x {
    case nil => match y {
      case nil => false_
      case cons _ _ => false_
    }
    case cons h t => match y {
      case nil => false_
      case cons h2 t2 => andb (equals h h2) (equals t t2)
    }
  };
}
val r : Bool := equals (cons zero nil) (cons zero nil)
fun sameList(xs: List Nat, ys: List Nat): Bool := equals xs ys
''';
      final output2 = session.update(changedInstance);
      expect(output2, isA<CheckSuccess>());
      expect(_normalForm(output2, 'r'), 'false_');
      expect(session.lastRecheckStart, 6);
      expect(output2.toJson(), checkSourceOutput(changedInstance).toJson());
    });

    test('CLI and web check agree on non-structural recursion diagnostics and '
        'spans', () async {
      const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Void : Type {}
typeclass Boom[A: Type] {
  fun boom(x: A): Void;
}
impl Boom[Nat] {
  fun boom(x: Nat): Void := boom x;
}
''';
      final callStart = source.indexOf('boom x', source.indexOf(':= boom'));
      final output = checkSourceOutput(source, filename: 'test.doxa');
      final errors = switch (output) {
        CheckFailure(:final errors) => errors,
        CheckSuccess() => fail('expected a check failure'),
      };
      expect(errors, hasLength(1));
      expect(errors.single.kind, 'non_structural_recursion');
      expect(
        errors.single.span,
        DoxaSpan(callStart, callStart + 'boom x'.length),
      );

      final dir = Directory.systemTemp.createTempSync('doxa-rec-cli-');
      addTearDown(() => dir.deleteSync(recursive: true));
      final file = File('${dir.path}/test.doxa')..writeAsStringSync(source);
      final cli = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa.dart',
        'check',
        '--json',
        file.path,
      ]);
      expect(cli.exitCode, 0);
      final cliJson = _json(cli.stdout as String);
      final cliErrors =
          (cliJson['errors'] as List).cast<Map<String, Object?>>();
      expect(cliErrors, hasLength(1));
      expect(cliErrors.single['kind'], 'non_structural_recursion');
      expect(cliErrors.single['span'], {
        'start': callStart,
        'end': callStart + 'boom x'.length,
      });
      final human = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa.dart',
        'check',
        file.path,
      ]);
      expect(human.exitCode, 1);
      expect(human.stderr as String, contains('non-structural recursion'));
    });

    test(
      'CLI and web check agree on forward-reference diagnostics and spans',
      () async {
        const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
typeclass C[A: Type] {
  fun f(x: A): A;
  fun g(x: A): A;
}
impl C[Nat] {
  fun f(x: Nat): Nat := g x;
  fun g(x: Nat): Nat := x;
}
''';
        final refStart = source.indexOf('g x', source.indexOf(':= g'));
        final output = checkSourceOutput(source, filename: 'test.doxa');
        final errors = switch (output) {
          CheckFailure(:final errors) => errors,
          CheckSuccess() => fail('expected a check failure'),
        };
        expect(errors, hasLength(1));
        expect(errors.single.kind, 'typeclass_unsupported');
        expect(errors.single.span, DoxaSpan(refStart, refStart + 1));

        final dir = Directory.systemTemp.createTempSync('doxa-rec-cli-fwd-');
        addTearDown(() => dir.deleteSync(recursive: true));
        final file = File('${dir.path}/test.doxa')..writeAsStringSync(source);
        final cli = await Process.run(Platform.resolvedExecutable, [
          'run',
          'bin/doxa.dart',
          'check',
          '--json',
          file.path,
        ]);
        expect(cli.exitCode, 0);
        final cliJson = _json(cli.stdout as String);
        final cliErrors =
            (cliJson['errors'] as List).cast<Map<String, Object?>>();
        expect(cliErrors, hasLength(1));
        expect(cliErrors.single['kind'], 'typeclass_unsupported');
        expect(cliErrors.single['span'], {
          'start': refStart,
          'end': refStart + 1,
        });
        final human = await Process.run(Platform.resolvedExecutable, [
          'run',
          'bin/doxa.dart',
          'check',
          file.path,
        ]);
        expect(human.exitCode, 1);
        expect(
          human.stderr as String,
          contains('typeclass form not supported'),
        );
      },
    );

    test('export carries the recursive helper, its group, and valid semantic '
        'records, and the independent checker accepts it', () async {
      final dir = Directory.systemTemp.createTempSync('doxa-rec-export-');
      addTearDown(() => dir.deleteSync(recursive: true));
      final file = File('${dir.path}/rec.doxa')..writeAsStringSync(_program);
      final result = exportFragment(
        root: SourceFile(filename: file.path, text: _program),
        allowedModules: {'rec', preludeModuleId},
        fragmentName: 'rec-v1',
        outDir: dir,
        write: false,
      );
      final artifact = _json(result.text);
      final manifest = artifact['manifest']! as Map<String, Object?>;
      const helperId = 'rec/_impl_Eqb_List__equals';
      const instanceId = 'rec/_impl_Eqb_List';
      const groupId = 'rec/group/$_implHelperBare';
      final groups = (manifest['groups'] as List).cast<Map<String, Object?>>();
      final group = groups.firstWhere((g) => g['id'] == groupId);
      expect(group['members'], ['_impl_Eqb_List__equals']);

      final core = artifact['core']! as Map<String, Object?>;
      final resolver = CoreSubterms(core['subterms']);
      final declarations =
          (core['declarations'] as List)
              .cast<Map<String, Object?>>()
              .map((d) => resolveCoreDeclaration(d, resolver))
              .toList();
      final helper = declarations.firstWhere((d) => d['id'] == helperId);
      expect(helper['kind'], 'definition');
      expect(helper['recursion'], {
        'group': groupId,
        'decreasingArg': 2,
        'arity': 4,
      });
      final instance = declarations.firstWhere((d) => d['id'] == instanceId);
      expect(_termNames(instance['body']).contains(instanceId), isFalse);

      final semantic =
          (artifact['semantic']! as Map<String, Object?>)['declarations']
              as List;
      final helperSemantic = semantic.cast<Map<String, Object?>>().firstWhere(
        (d) => d['id'] == helperId,
      );
      expect(helperSemantic['kind'], 'fun');
      expect((helperSemantic['class']! as Map)['id'], 'rec/Eqb');
      expect(helperSemantic['class']! as Map, isNot(contains('target')));
      expect(helperSemantic['recursion'], {
        'form': 'struct',
        'argument': 'x',
        'explicit': false,
        'measure': null,
        'decreasingBy': null,
        'encoding': null,
        'group': groupId,
        'decreasingArg': 2,
        'arity': 4,
      });

      final exportPath = '${dir.path}/export.json';
      File(exportPath).writeAsStringSync(result.text);
      final checked = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa_checker.dart',
        '--export',
        exportPath,
      ], workingDirectory: '../doxa_checker');
      expect(checked.exitCode, 0, reason: '${checked.stderr}');
      expect(checked.stdout as String, contains('doxa_checker: OK'));
    });

    test('a level-polymorphic recursive instance method exports a valid '
        'helper and checks', () async {
      const program = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data L.{u}[A: Type (u)] : Type (u) {
  nil : L A;
  cons : A -> L A -> L A;
}
typeclass C.{u}[A: Type (u)] {
  fun f(x: A): Nat;
}
impl.{u} [A: Type (u)] C[L A] {
  fun f(x: L A): Nat := match x {
    case nil => zero
    case cons _ t => f t
  };
}
''';
      final dir = Directory.systemTemp.createTempSync('doxa-rec-level-');
      addTearDown(() => dir.deleteSync(recursive: true));
      final file = File('${dir.path}/level_rec.doxa')
        ..writeAsStringSync(program);
      final result = exportFragment(
        root: SourceFile(filename: file.path, text: program),
        allowedModules: {'level_rec', preludeModuleId},
        fragmentName: 'level-v1',
        outDir: dir,
        write: false,
      );
      final artifact = _json(result.text);
      const helperId = 'level_rec/_impl_C_L__f';
      const groupId = 'level_rec/group/_impl_C_L__f';
      final core = artifact['core']! as Map<String, Object?>;
      final resolver = CoreSubterms(core['subterms']);
      final declarations =
          (core['declarations'] as List)
              .cast<Map<String, Object?>>()
              .map((d) => resolveCoreDeclaration(d, resolver))
              .toList();
      final helper = declarations.firstWhere((d) => d['id'] == helperId);
      expect(helper['levelParamCount'], 1);
      expect(helper['recursion'], {
        'group': groupId,
        'decreasingArg': 1,
        'arity': 2,
      });
      final semantic =
          (artifact['semantic']! as Map<String, Object?>)['declarations']
              as List;
      final helperSemantic = semantic.cast<Map<String, Object?>>().firstWhere(
        (d) => d['id'] == helperId,
      );
      expect(helperSemantic['levelParams'], ['u']);
      final manifest = artifact['manifest']! as Map<String, Object?>;
      expect(manifest['capabilities'], contains('universe-polymorphism'));

      final exportPath = '${dir.path}/export.json';
      File(exportPath).writeAsStringSync(result.text);
      final checked = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa_checker.dart',
        '--export',
        exportPath,
      ], workingDirectory: '../doxa_checker');
      expect(checked.exitCode, 0, reason: '${checked.stderr}');
      expect(checked.stdout as String, contains('doxa_checker: OK'));
    });

    test('REPL declares a recursive instance method and evaluates a call', () {
      var session = ReplSession();
      for (final input in [
        'data Nat : Type { zero : Nat; succ : Nat -> Nat; }',
        'data Bool : Type { true_ : Bool; false_ : Bool; }',
        'data List[A: Type] : Type { nil : List A; cons : A -> List A -> List A; }',
        'fun andb(a: Bool, b: Bool): Bool := match a { case true_ => b case false_ => false_ }',
        'typeclass Eqb[A: Type] { fun equals(x: A, y: A): Bool; }',
        'impl Eqb[Nat] { fun equals(x: Nat, y: Nat): Bool := true_; }',
        '''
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
''',
        'val r : Bool := equals (cons zero (cons zero nil)) (cons zero (cons zero nil))',
      ]) {
        final (result, next) = session.processInput(input);
        expect(result, isA<ReplDeclResult>(), reason: input);
        session = next;
      }
      final (norm, _) = session.processInput(':norm r');
      expect(norm, isA<ReplMeta>());
      expect((norm as ReplMeta).text, 'true_');
    });

    test('REPL imports a recursive instance method and evaluates a call', () {
      final directory = Directory.systemTemp.createTempSync('doxa-rec-repl-');
      addTearDown(() => directory.deleteSync(recursive: true));
      final file = File('${directory.path}/rec.doxa')
        ..writeAsStringSync(_program);
      final (result, next) = ReplSession().processInput(
        'import "${file.path}"',
      );
      expect(result, isA<ReplDeclResult>());
      final (norm, _) = next.processInput(':norm r');
      expect(norm, isA<ReplMeta>());
      expect((norm as ReplMeta).text, 'true_');
    });
  });

  group('single-component instance measures in tooling', () {
    test('plain Prop results keep legacy export metadata with and without '
        'the termination library', () {
      final withoutLibrary = _plainPropProgram.replaceFirst(
        _plainPropLibrary,
        '',
      );
      expect(withoutLibrary, isNot(contains('fun natRel')));
      final sources = [withoutLibrary, _plainPropProgram];
      for (var i = 0; i < sources.length; i++) {
        final source = sources[i];
        final dir = Directory.systemTemp.createTempSync('doxa-plain-export-');
        addTearDown(() => dir.deleteSync(recursive: true));
        final file = File('${dir.path}/plain.doxa')..writeAsStringSync(source);
        final module = moduleIdForPath(file.path);
        final result = exportFragment(
          root: SourceFile(filename: file.path, text: source),
          allowedModules: {module, preludeModuleId},
          fragmentName: 'plain-$i',
          outDir: dir,
          write: false,
        );
        final artifact = _json(result.text);
        final semantic =
            (artifact['semantic']! as Map<String, Object?>)['declarations']
                as List;
        final helper = semantic.cast<Map<String, Object?>>().firstWhere(
          (declaration) => declaration['id'] == '$module/_impl_C_Nat__f',
        );
        final recursion = helper['recursion']! as Map<String, Object?>;
        expect(recursion['form'], 'decreases');
        expect(recursion['encoding'], isNull);
        expect(recursion['group'], isNotNull);
        expect(recursion['decreasingArg'], 1);
        expect(recursion['arity'], 2);

        final coreDeclarations =
            (artifact['core']! as Map<String, Object?>)['declarations'] as List;
        final coreHelper = coreDeclarations
            .cast<Map<String, Object?>>()
            .firstWhere(
              (declaration) => declaration['id'] == '$module/_impl_C_Nat__f',
            );
        expect(coreHelper['recursion'], {
          'group': recursion['group'],
          'decreasingArg': 1,
          'arity': 2,
        });
        final value = semantic.cast<Map<String, Object?>>().firstWhere(
          (declaration) => declaration['id'] == '$module/r',
        );
        final display = value['display']! as Map<String, Object?>;
        expect(display['normalForm'], contains('C.f'));
      }
    });

    test('export carries the shared encoding and the independent checker '
        'accepts it', () async {
      expect(
        checkSourceOutput(_singleMeasureProgram, filename: 'single.doxa'),
        isA<CheckSuccess>(),
      );
      final dir = Directory.systemTemp.createTempSync('doxa-single-export-');
      addTearDown(() => dir.deleteSync(recursive: true));
      final file = File('${dir.path}/single.doxa')
        ..writeAsStringSync(_singleMeasureProgram);
      final module = moduleIdForPath(file.path);
      final result = exportFragment(
        root: SourceFile(filename: file.path, text: _singleMeasureProgram),
        allowedModules: {module, preludeModuleId},
        fragmentName: 'single-v1',
        outDir: dir,
        write: false,
      );
      final artifact = _json(result.text);
      final helperId = '$module/_impl_C_List__f';
      final semantic =
          (artifact['semantic']! as Map<String, Object?>)['declarations']
              as List;
      final helper = semantic.cast<Map<String, Object?>>().firstWhere(
        (declaration) => declaration['id'] == helperId,
      );
      final recursion = helper['recursion']! as Map<String, Object?>;
      expect(recursion['form'], 'decreases');
      expect(recursion['measure'], 'n');
      expect(recursion['encoding'], 'well-founded');
      final decreasingBy = recursion['decreasingBy']! as Map<dynamic, dynamic>;
      expect(decreasingBy['start'], isA<int>());
      expect(decreasingBy['end'], isA<int>());
      expect(recursion['group'], isNull);
      expect(recursion['decreasingArg'], isNull);
      expect(recursion['arity'], isNull);
      final display = helper['display']! as Map<String, Object?>;
      expect(display['type'], contains('(_a: Type)'));
      expect(display['type'], contains('List _a'));
      final impl = semantic.cast<Map<String, Object?>>().firstWhere(
        (declaration) => declaration['id'] == '$module/_impl_C_List',
      );
      final implDisplay = impl['display']! as Map<String, Object?>;
      expect(implDisplay['normalForm'], contains('_impl_C_List__f'));
      final coreDeclarations =
          (artifact['core']! as Map<String, Object?>)['declarations'] as List;
      final coreHelper = coreDeclarations
          .cast<Map<String, Object?>>()
          .firstWhere((declaration) => declaration['id'] == helperId);
      expect(coreHelper['recursion'], isNull);
      expect(coreHelper['body'], isNotNull);
      expect(jsonEncode(coreHelper), isNot(contains('__instance_nonself_')));

      final exportPath = '${dir.path}/export.json';
      File(exportPath).writeAsStringSync(result.text);
      final checked = await Process.run(Platform.resolvedExecutable, [
        'run',
        'bin/doxa_checker.dart',
        '--export',
        exportPath,
      ], workingDirectory: '../doxa_checker');
      expect(checked.exitCode, 0, reason: '${checked.stderr}');
      expect(checked.stdout as String, contains('doxa_checker: OK'));
    });

    test('relation and well-foundedness errors retain component details', () {
      final relation = checkSourceOutput(
        _singleMeasureProgram.replaceFirst(
          'using (natRel, natWf)',
          'using (natWf, natWf)',
        ),
        filename: 'single.doxa',
      );
      final relationErrors = switch (relation) {
        CheckFailure(:final errors) => errors,
        CheckSuccess() => fail('expected a relation type failure'),
      };
      expect(relationErrors, hasLength(1));
      expect(relationErrors.single.kind, 'decreases_relation_type_mismatch');
      expect(relationErrors.single.details?['funName'], 'f');
      expect(relationErrors.single.details?['component'], 1);
      expect(
        relationErrors.single.details?['componentSpan'],
        isA<Map<dynamic, dynamic>>(),
      );
      expect(relationErrors.single.span, isA<DoxaSpan>());

      final wellFounded = checkSourceOutput(
        _singleMeasureProgram.replaceFirst(
          'using (natRel, natWf)',
          'using (natRel, zero)',
        ),
        filename: 'single.doxa',
      );
      final wellFoundedErrors = switch (wellFounded) {
        CheckFailure(:final errors) => errors,
        CheckSuccess() => fail('expected a well-foundedness type failure'),
      };
      expect(wellFoundedErrors, hasLength(1));
      expect(
        wellFoundedErrors.single.kind,
        'decreases_well_founded_type_mismatch',
      );
      expect(wellFoundedErrors.single.details?['funName'], 'f');
      expect(wellFoundedErrors.single.details?['component'], 1);
      expect(
        wellFoundedErrors.single.details?['componentSpan'],
        isA<Map<dynamic, dynamic>>(),
      );
      expect(wellFoundedErrors.single.span, isA<DoxaSpan>());
    });

    test('missing named arms and recursive proof references keep their '
        'diagnostics', () {
      final twoCalls = _singleMeasureProgram.replaceFirst(
        'case succ n_ => C.f xs n_ h',
        '''case succ n_ => match n_ {
      case zero => C.f xs zero h
      case succ n__ => C.f xs n__ h
    }''',
      );
      final missingArm = checkSourceOutput(
        twoCalls.replaceFirst(
          'decreasing_by {\n    exact h\n    }',
          'decreasing_by {\n    call_1 => exact h\n    }',
        ),
        filename: 'single.doxa',
      );
      final missingErrors = switch (missingArm) {
        CheckFailure(:final errors) => errors,
        CheckSuccess() => fail('expected a missing arm failure'),
      };
      expect(missingErrors, hasLength(1));
      expect(missingErrors.single.kind, 'decreases_bad_params');
      expect(missingErrors.single.details?['funName'], 'f');
      expect(
        missingErrors.single.details?['reason'],
        contains('missing an arm for call_2'),
      );

      final wrongProof = checkSourceOutput(
        _singleMeasureProgram.replaceFirst(
          'decreasing_by {\n    exact h\n    }',
          'decreasing_by {\n    call_1 => exact zero\n    }',
        ),
        filename: 'single.doxa',
      );
      final wrongProofErrors = switch (wrongProof) {
        CheckFailure(:final errors) => errors,
        CheckSuccess() => fail('expected a failed decrease proof'),
      };
      expect(wrongProofErrors, hasLength(1));
      expect(wrongProofErrors.single.kind, 'decreases_proof_failed');
      expect(wrongProofErrors.single.details?['funName'], 'f');
      expect(
        wrongProofErrors.single.details?['obligation'],
        contains('call_1:'),
      );
      expect(wrongProofErrors.single.details?['binders'], contains('n_'));
      expect(wrongProofErrors.single.span, isA<DoxaSpan>());

      final recursiveProof = checkSourceOutput(
        _singleMeasureProgram.replaceFirst(
          '    exact h\n',
          '    exact C.f xs n h\n',
        ),
        filename: 'single.doxa',
      );
      final proofErrors = switch (recursiveProof) {
        CheckFailure(:final errors) => errors,
        CheckSuccess() => fail('expected a recursive proof failure'),
      };
      expect(proofErrors, hasLength(1));
      expect(proofErrors.single.kind, 'recursion_in_tactic_block');
      expect(proofErrors.single.details?['funName'], 'f');
      expect(proofErrors.single.span, isA<DoxaSpan>());
    });

    test('unsupported instance measure shapes retain named diagnostics', () {
      final withoutProof = _singleMeasureProgram.replaceFirst(
        ' decreasing_by {\n    exact h\n    }',
        '',
      );
      final cases = <(String, String, String)>[
        (
          withoutProof.replaceFirst(
            'decreases (n) using (natRel, natWf)',
            'decreases (n, h) using (natRel, natWf), (natRel, natWf)',
          ),
          'decreases_unsupported_measure',
          'single measure component',
        ),
        (
          withoutProof.replaceFirst(
            'using (natRel, natWf)',
            'using (natRel, natWf), (natRel, natWf)',
          ),
          'decreases_bad_params',
          'using needs 1 pair(s)',
        ),
        (
          _singleMeasureProgram.replaceFirst(
            'decreases (n) using (natRel, natWf)',
            'decreases (n, n)',
          ),
          'decreases_unsupported_measure',
          'decreasing_by block needs a single measure component',
        ),
        (
          _singleMeasureProgram.replaceFirst(
            'decreases (n) using (natRel, natWf)',
            'decreases (xs)',
          ),
          'decreases_unsupported_measure',
          'non-Nat component needs a `using (R, W)` pair',
        ),
      ];
      for (final (source, kind, reason) in cases) {
        final result = checkSourceOutput(source, filename: 'single.doxa');
        final errors = switch (result) {
          CheckFailure(:final errors) => errors,
          CheckSuccess() => fail('expected an unsupported measure failure'),
        };
        expect(errors, isNotEmpty);
        expect(errors.first.kind, kind);
        expect(errors.first.details?['funName'], 'f');
        expect(errors.first.details?['reason'], contains(reason));
      }
    });
  });
}

const _implHelperBare = '_impl_Eqb_List__equals';

Iterable<String> _termNames(Object? node) sync* {
  if (node is Map) {
    if (node['tag'] == 'name' && node['id'] is String) {
      yield node['id'] as String;
    }
    for (final value in node.values) {
      yield* _termNames(value);
    }
  } else if (node is List) {
    for (final value in node) {
      yield* _termNames(value);
    }
  }
}
