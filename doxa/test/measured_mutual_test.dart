/// Measured mutual blocks lower to ordinary shared well-founded terms.
library;

import 'dart:io';

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/import_resolver.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/prelude.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

const String _programPath =
    '../doxa_tooling/test/programs/positive/measured_mutual.doxa';
const String _collisionProgramPath =
    '../doxa_tooling/test/programs/positive/measured_mutual_name_collision.doxa';

SProgram _parse(String src) {
  final result = parseProgram(src);
  if (result is Success<ParseError, SProgram>) return result.value;
  if (result is Partial<ParseError, SProgram>) return result.value;
  fail('parse failed: $result');
}

TopEnv _elabFile(String path) {
  final program = _parse(File(path).readAsStringSync());
  final prelude = loadPrelude();
  final importState = ImportState()..currentImportPath = path;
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
    dataDecls = [...dataDecls, ...produced.dataDecls];
    bindings = [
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
    classRegistry = {...classRegistry, ...produced.classRegistry};
    namespaceBindings = mergeNamespace(
      namespaceBindings,
      produced.namespaceBindings,
    );
  }
  return TopEnv(bindings, dataDecls, classRegistry, namespaceBindings);
}

Term _nat(int n) {
  var term = const TConstr('Nat', 'zero', <Term>[]);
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
  late TopEnv collisionEnv;

  setUpAll(() {
    expect(File(_programPath).existsSync(), isTrue);
    expect(File(_collisionProgramPath).existsSync(), isTrue);
    env = _elabFile(_programPath);
    collisionEnv = _elabFile(_collisionProgramPath);
  });

  test('wrappers have mutual-wf metadata and no core recursion', () {
    for (final name in const ['even', 'odd']) {
      final binding = env.bindings.firstWhere((b) => b.name == name);
      expect(binding.terminationEncoding, 'mutual-wf');
      expect(binding.recDecreasingArg, isNull);
      expect(binding.recArity, isNull);
      expect(binding.term.toString(), isNot(contains('TTop($name)')));
    }
  });

  test('tag, domain, and block helpers are ordinary declarations', () {
    for (final name in const [
      '_mutual_even_odd__domain',
      '_mutual_even_odd__block',
    ]) {
      final binding = env.bindings.firstWhere((b) => b.name == name);
      expect(binding.recDecreasingArg, isNull);
      expect(binding.recArity, isNull);
      expect(binding.terminationEncoding, isNull);
    }
    expect(env.dataDecls.any((d) => d.name == '_mutual_even_odd__tag'), isTrue);
    final block = env.bindings.firstWhere(
      (b) => b.name == '_mutual_even_odd__block',
    );
    expect(_termHead(block.term), const TTop('Acc.rect'));
    expect(block.term.toString(), isNot(contains('TTop(even)')));
    expect(block.term.toString(), isNot(contains('TTop(odd)')));
  });

  test('member-local names do not collide with generated binders', () {
    for (final name in const ['even', 'left', 'alpha']) {
      final value = eval(
        _apply(name, <Term>[const TTop('two')]),
        collisionEnv.toCtx().env,
      );
      expect(quote(0, value), _nat(0));
    }
  });

  test('cross-member wrappers compute concrete values', () {
    final evenValue = eval(
      _apply('even', <Term>[const TTop('two')]),
      env.toCtx().env,
    );
    expect(quote(0, evenValue), _nat(0));
    final oddValue = eval(_apply('odd', <Term>[_nat(0)]), env.toCtx().env);
    expect(quote(0, oddValue), _nat(1));
  });
}
