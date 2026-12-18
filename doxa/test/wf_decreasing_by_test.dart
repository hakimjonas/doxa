/// A `decreasing_by` block supplies the decrease proof for a sub-step the
/// automatic path cannot discharge. The generated term is still the
/// parameter-carrying `Acc.rect` encoding, with the user proof transported
/// across the index equation.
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
    '../doxa_tooling/test/programs/positive/wf_decreasing_by.doxa';

SProgram _parse(String src) {
  final r = parseProgram(src);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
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

Term _nat(int n) {
  Term term = const TConstr('Nat', 'zero', <Term>[]);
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
  late TopBinding subOne;

  setUpAll(() {
    expect(
      File(_programPath).existsSync(),
      isTrue,
      reason: 'missing program: $_programPath',
    );
    env = _elabFile(_programPath);
    subOne = env.bindings.firstWhere((b) => b.name == 'subOne');
  });

  test('the block-driven binding has no guarded-recursion metadata', () {
    expect(subOne.recDecreasingArg, isNull);
    expect(subOne.recArity, isNull);
  });

  test('the generated term is headed by Acc.rect', () {
    expect(_termHead(subOne.term), const TTop('Acc.rect'));
  });

  test('the user proof is transported into the induction hypothesis', () {
    final text = subOne.term.toString();
    expect(text, contains('TLam[__wf_q]'));
    expect(text, contains('TTop(subStepLt)'));
    expect(text, contains('TTop(Eq.rec, [LLevel(0)])'));
    expect(text, contains('TTop(eqSelf)'));
  });

  test('the block-driven function computes the known value', () {
    expect(
      quote(0, eval(_apply('subOne', [const TTop('three')]), env.toCtx().env)),
      _nat(3),
    );
  });
}
