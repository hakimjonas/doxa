/// A plain two-parameter lexicographic measure is encoded through the nested
/// `Acc.rect` scheme. The hand-written `ackRect` is the design oracle; the
/// `ack` binding must be the encoded, non-guarded term.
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
    '../doxa_tooling/test/programs/positive/wf_lex.doxa';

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
  late TopBinding ack;
  late TopBinding holdB;

  setUpAll(() {
    expect(
      File(_programPath).existsSync(),
      isTrue,
      reason: 'missing program: $_programPath',
    );
    env = _elabFile(_programPath);
    ack = env.bindings.firstWhere((binding) => binding.name == 'ack');
    holdB = env.bindings.firstWhere((binding) => binding.name == 'holdB');
  });

  test('the plain two-measure binding is encoded, not guarded', () {
    expect(ack.recDecreasingArg, isNull);
    expect(ack.recArity, isNull);
    expect(_termHead(ack.term), const TTop('Acc.rect'));
    final text = ack.term.toString();
    expect(text, contains('TTop(Acc.rect)'));
    expect(text, contains('TTop(natWf)'));
  });

  test('the encoded Ackermann computes the reference values', () {
    final envValue = env.toCtx().env;
    final cases = <(int, int, int)>[(2, 2, 7), (2, 1, 5), (1, 1, 3), (0, 1, 2)];
    for (final (m, n, expected) in cases) {
      expect(
        quote(0, eval(_apply('ack', [_nat(m), _nat(n)]), envValue)),
        _nat(expected),
        reason: 'ack $m $n',
      );
    }
  });

  test('the hand-written oracle computes the same values', () {
    final envValue = env.toCtx().env;
    final cases = <(int, int, int)>[(2, 2, 7), (2, 1, 5), (1, 1, 3), (0, 1, 2)];
    for (final (m, n, expected) in cases) {
      expect(
        quote(0, eval(_apply('ackRect', [_nat(m), _nat(n)]), envValue)),
        _nat(expected),
        reason: 'ackRect $m $n',
      );
    }
  });

  test(
    'the reordered two-measure tuple is encoded through the general path',
    () {
      expect(holdB.recDecreasingArg, isNull);
      expect(holdB.recArity, isNull);
      expect(_termHead(holdB.term), const TTop('Acc.rect'));
      expect(holdB.terminationEncoding, 'well-founded');
      expect(
        quote(0, eval(_apply('holdB', [_nat(1), _nat(1)]), env.toCtx().env)),
        _nat(0),
      );
    },
  );
}
