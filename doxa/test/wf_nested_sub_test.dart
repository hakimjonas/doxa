/// A pure nested sub measure lowers the inner match on the measured binder to
/// a dependent `Nat.rec`. The arm equation transports the step equation to the
/// composed measure, and the block proof is passed to the induction
/// hypothesis.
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
    '../doxa_tooling/test/programs/positive/wf_nested_sub.doxa';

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
  late TopBinding subMeasure;

  setUpAll(() {
    expect(
      File(_programPath).existsSync(),
      isTrue,
      reason: 'missing program: $_programPath',
    );
    env = _elabFile(_programPath);
    subMeasure = env.bindings.firstWhere((b) => b.name == 'subMeasure');
  });

  test('the nested sub measure has no guarded-recursion metadata', () {
    expect(subMeasure.recDecreasingArg, isNull);
    expect(subMeasure.recArity, isNull);
  });

  test('the generated term is headed by Acc.rect', () {
    expect(_termHead(subMeasure.term), const TTop('Acc.rect'));
  });

  test('the inner match lowers to Nat.rec with the user proof', () {
    final text = subMeasure.term.toString();
    expect(text, contains('TTop(Nat.rec)'));
    expect(text, contains('TTop(subStepLt)'));
    expect(text, contains('TTop(Eq.rec, [LLevel(0)])'));
    expect(text, contains('TTop(eqSelf)'));
  });

  test('the nested sub measure computes the known value', () {
    expect(
      quote(
        0,
        eval(_apply('subMeasure', [const TTop('five')]), env.toCtx().env),
      ),
      _nat(4),
    );
  });
}
