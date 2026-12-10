/// Evaluation and quoting regressions for the checker's term encoding.
library;

import 'package:doxa_checker/src/env.dart';
import 'package:doxa_checker/src/term.dart';
import 'package:doxa_checker/src/value.dart';
import 'package:test/test.dart';

void main() {
  final globals = Globals(
    defs: const <String, TopDef>{},
    data: const <String, DataDecl>{},
    ctors: const <String, Map<String, CtorDecl>>{},
    groups: const <String, Group>{},
  );

  test('a deep left-nested application evaluates iteratively', () {
    const depth = 10000;
    Term term = const TBound(0);
    for (var i = 0; i < depth; i++) {
      term = TLam(const TType(0), term);
    }
    for (var i = 0; i < depth; i++) {
      term = TApp(term, const TType(0));
    }
    final value = eval(term, Env(const <Value>[], globals));
    expect(value, isA<VType>());
    expect((value as VType).level, 0);
  });

  test('quote shares repeated values and keeps the level', () {
    const shared = VNeutral(NVar(0), <Value>[]);
    const graph = VNeutral(NVar(1), <Value>[shared, shared]);
    final term = quote(graph, 2) as TApp;
    expect(term, const TApp(TApp(TBound(0), TBound(1)), TBound(1)));
    final inner = term.fn as TApp;
    expect(identical(term.arg, inner.arg), isTrue);
    expect(quote(shared, 2), const TBound(1));
    expect(quote(shared, 3), const TBound(2));
  });
}
