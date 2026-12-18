/// The automated single-parameter measure elaborates to the sound
/// parameter-carrying `Acc.rect` encoding, not the guarded recursive shape.
///
/// `swap` changes the non-measured parameter `n`, so the generated term must
/// carry the parameters and the index equation in the motive and transport
/// the `ltSucc` decrease proof. This test reads the positive program, checks
/// the elaborated binding has no recursion metadata, inspects the term head,
/// and evaluates the known values.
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
    '../doxa_tooling/test/programs/positive/wf_automation.doxa';

SProgram _parse(String src) {
  final r = parseProgram(src);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

/// Elaborate and declaration-check [path] the way the CLI does, resolving
/// its imports from the prelude.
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

/// The head of an application spine, after stripping the outer lambdas.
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
  late TopBinding swap;
  late TopBinding down;

  setUpAll(() {
    expect(
      File(_programPath).existsSync(),
      isTrue,
      reason: 'missing program: $_programPath',
    );
    env = _elabFile(_programPath);
    swap = env.bindings.firstWhere((b) => b.name == 'swap');
    down = env.bindings.firstWhere((b) => b.name == 'down');
  });

  test('the measured binding has no guarded-recursion metadata', () {
    expect(swap.recDecreasingArg, isNull);
    expect(swap.recArity, isNull);
    expect(down.recDecreasingArg, isNull);
    expect(down.recArity, isNull);
  });

  test('the generated term is headed by Acc.rect', () {
    expect(_termHead(swap.term), const TTop('Acc.rect'));
    expect(_termHead(down.term), const TTop('Acc.rect'));
  });

  test('the generated term carries the motive and Eq.rec transport', () {
    final text = swap.term.toString();
    expect(text, contains('TLam[__wf_q]'));
    expect(text, contains('TTop(Eq.rec, [LLevel(0)])'));
    expect(text, contains('TTop(eqSelf)'));
    expect(text, contains('TConstr(Lt.ltSucc'));
  });

  test('the automated swap computes the source function', () {
    expect(
      quote(
        0,
        eval(
          _apply('swap', [const TTop('two'), const TTop('one')]),
          env.toCtx().env,
        ),
      ),
      _nat(3),
    );
    expect(
      quote(
        0,
        eval(
          _apply('swap', [
            const TTop('two'),
            const TConstr('Nat', 'zero', <Term>[]),
          ]),
          env.toCtx().env,
        ),
      ),
      _nat(2),
    );
  });

  test('the automated down computes zero', () {
    expect(
      quote(0, eval(_apply('down', [const TTop('three')]), env.toCtx().env)),
      _nat(0),
    );
  });
}
