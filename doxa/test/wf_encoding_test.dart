/// The sound well-founded encoding of a measured function compiles and
/// computes the source function.
///
/// `swap m n = n + m` changes the non-measured parameter `n`. The
/// parameter-free `Acc.rect` encoding is unsound for that source: its
/// induction hypothesis is indexed only by the measure, so the recursive
/// call drops the increment. The positive program
/// `doxa_tooling/test/programs/positive/wf_encoding.doxa` carries the
/// dependent encoding (parameters plus an index equation in the motive) and
/// the documented negative. This test reads that program, elaborates it
/// through the import resolver, and evaluates both encodings.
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
    '../doxa_tooling/test/programs/positive/wf_encoding.doxa';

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
    // The resolver has already processed the imports; the root loop only
    // elaborates the declarations that follow them.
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

/// The canonical Nat numeral [n] at the kernel level.
Term _nat(int n) {
  Term term = const TConstr('Nat', 'zero', <Term>[]);
  for (var i = 0; i < n; i++) {
    term = TConstr('Nat', 'succ', <Term>[term]);
  }
  return term;
}

/// Apply the top-level [name] to [args].
Term _apply(String name, List<Term> args) => args.fold(TTop(name), TApp.new);

void main() {
  late TopEnv env;

  setUpAll(() {
    expect(
      File(_programPath).existsSync(),
      isTrue,
      reason: 'missing program: $_programPath',
    );
    env = _elabFile(_programPath);
  });

  test('the sound encoding computes swap two one as three', () {
    final value = eval(
      _apply('swapDep', <Term>[const TTop('two'), const TTop('one')]),
      env.toCtx().env,
    );
    expect(quote(0, value), _nat(3));
  });

  test('the naive encoding drops the increment and computes one', () {
    final value = eval(
      _apply('swapNaive', <Term>[const TTop('two'), const TTop('one')]),
      env.toCtx().env,
    );
    expect(quote(0, value), _nat(1));
    expect(quote(0, value), isNot(_nat(3)));
  });

  test('the nested Ackermann shape computes its values', () {
    final oneOne = eval(
      _apply('ack', <Term>[const TTop('one'), const TTop('one')]),
      env.toCtx().env,
    );
    expect(quote(0, oneOne), _nat(3));
    final twoOne = eval(
      _apply('ack', <Term>[const TTop('two'), const TTop('one')]),
      env.toCtx().env,
    );
    expect(quote(0, twoOne), _nat(5));
  });

  test('the decrease lemmas and Acc recursion are unchanged', () {
    // The program's `val` proofs are checked during elaboration, including
    // `swapDep_two_one`, `swapNaive_two_one`, `ack_one_one`, and
    // `ack_two_one`; reaching this point means the kernel accepted them.
    expect(env.bindings.any((b) => b.name == 'swapDep_two_one'), isTrue);
    expect(env.bindings.any((b) => b.name == 'ack_two_one'), isTrue);
  });
}
