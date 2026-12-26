/// General k-ary Nat lexicographic encoding tests.
library;

import 'package:doxa/src/elab.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/import_resolver.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/prelude.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

const String _source = '''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
import "../doxa_stdlib/lib/stdlib/proofs.doxa"

fun triple(a: Nat, b: Nat, c: Nat): Nat decreases (a, b, c) := match a {
  case zero => match b {
    case zero => c
    case succ b_ => triple a b_ c
  }
  case succ a_ => match b {
    case zero => match c {
      case zero => zero
      case succ c_ => triple a b c_
    }
    case succ b_ => triple a_ b c
  }
}

fun sub2(x: Nat, m: Nat, n: Nat): Nat decreases (m, n) := match m {
  case zero => match n {
    case zero => x
    case succ n_ => sub2 x m n_
  }
  case succ m_ => sub2 x m_ n
}

fun guardedBy(m: Nat, n: Nat): Nat decreases (m, n) := match m {
  case zero => by { exact n }
  case succ m_ => guardedBy m_ n
}

val one: Nat := succ zero
val two: Nat := succ one
val five: Nat := succ (succ (succ two))
val triple_zero_zero_two: Eq Nat (triple zero zero two) two := refl two
val sub2_five_one_one: Eq Nat (sub2 five one one) five := refl five
''';

TopEnv _elabSource(String src) {
  final result = parseProgram(src);
  final SProgram program;
  if (result is Success<ParseError, SProgram>) {
    program = result.value;
  } else if (result is Partial<ParseError, SProgram>) {
    program = result.value;
  } else {
    fail('parse failed: $result');
  }
  final prelude = loadPrelude();
  final importState = ImportState()..currentImportPath = 'test.doxa';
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
  late TopBinding triple;
  late TopBinding sub2;
  late TopBinding guardedBy;

  setUpAll(() {
    env = _elabSource(_source);
    triple = env.bindings.firstWhere((b) => b.name == 'triple');
    sub2 = env.bindings.firstWhere((b) => b.name == 'sub2');
    guardedBy = env.bindings.firstWhere((b) => b.name == 'guardedBy');
  });

  test('a three-component tuple uses the general well-founded encoding', () {
    expect(triple.recDecreasingArg, isNull);
    expect(triple.recArity, isNull);
    expect(triple.terminationEncoding, 'well-founded');
    expect(_termHead(triple.term), const TTop('Acc.rect'));
    expect(
      quote(
        0,
        eval(_apply('triple', [_nat(0), _nat(0), _nat(2)]), env.toCtx().env),
      ),
      _nat(2),
    );
  });

  test('a later-parameter subset tuple encodes and threads extra params', () {
    expect(sub2.recDecreasingArg, isNull);
    expect(sub2.recArity, isNull);
    expect(sub2.terminationEncoding, 'well-founded');
    expect(_termHead(sub2.term), const TTop('Acc.rect'));
    expect(
      quote(
        0,
        eval(_apply('sub2', [_nat(5), _nat(1), _nat(1)]), env.toCtx().env),
      ),
      _nat(5),
    );
  });

  test('a tuple with a transparent body by block is encoded', () {
    expect(guardedBy.recDecreasingArg, isNull);
    expect(guardedBy.recArity, isNull);
    expect(guardedBy.terminationEncoding, 'well-founded');
    expect(_termHead(guardedBy.term), const TTop('Acc.rect'));
    expect(
      quote(0, eval(_apply('guardedBy', [_nat(2), _nat(1)]), env.toCtx().env)),
      _nat(1),
    );
  });

  test('Prop- and SProp-sorted result tuples are rejected by name', () {
    const propCases = [
      '''
fun propTuple(a: Nat, b: Nat, c: Nat): Eq Nat zero zero
  decreases (a, b, c) := match a {
  case zero => refl zero
  case succ a_ => propTuple a_ b c
}
''',
      '''
fun propReordered(a: Nat, b: Nat): Eq Nat zero zero
  decreases (b, a) := match a {
  case zero => match b {
    case zero => refl zero
    case succ b_ => propReordered a b_
  }
  case succ a_ => propReordered a_ b
}
''',
      '''
fun propPair(m: Nat, n: Nat): Eq Nat zero zero decreases (m, n) := match m {
  case zero => refl zero
  case succ m_ => propPair m_ n
}
''',
    ];
    for (final body in propCases) {
      expect(
        () => _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
$body'''),
        throwsA(
          isA<DecreasesUnsupportedMeasure>().having(
            (e) => e.reason,
            'reason',
            contains('Type 0 Acc.rect motive'),
          ),
        ),
      );
    }
    expect(
      () => _elabSource('''
import "../doxa_stdlib/lib/stdlib/nat.doxa"
data S: SProp { s: S; }
fun spropPair(m: Nat, n: Nat): S decreases (m, n) := match m {
  case zero => s
  case succ m_ => spropPair m_ n
}
'''),
      throwsA(
        isA<DecreasesUnsupportedMeasure>().having(
          (e) => e.reason,
          'reason',
          contains('Type 0 Acc.rect motive'),
        ),
      ),
    );
  });
}
