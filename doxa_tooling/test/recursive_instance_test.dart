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
