/// Parser coverage for the contextual `using (R, W), ...` clause after
/// `decreases`.
library;

import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

SProgram _program(String src) {
  final result = parseProgram(src);
  if (result is Success<ParseError, SProgram>) return result.value;
  if (result is Partial<ParseError, SProgram>) {
    if (result.errors.isEmpty) return result.value;
    fail('parse failed: $result');
  }
  fail('parse failed: $result');
}

SFunKind _fun(String src) {
  final program = _program(src);
  final decl = program.decls.single;
  return decl.kind as SFunKind;
}

void main() {
  group('using clause parsing', () {
    test('parses one relation and proof pair after decreases', () {
      const src = 'fun f(n: Nat): Nat decreases (n) using (rel, wf) := n';
      final fun = _fun(src);
      expect(fun.decreases, hasLength(1));
      expect(fun.usingPairs, hasLength(1));
      final pair = fun.usingPairs!.single;
      expect(pair.relation.kind, const SIdentKind('rel'));
      expect(pair.proof.kind, const SIdentKind('wf'));
      expect(fun.usingSpan, isNotNull);
      expect(pair.span.start, src.indexOf('(rel'));
      expect(pair.span.end, src.indexOf(', wf') + ', wf)'.length);
      expect(pair.relation.span.start, src.indexOf('rel'));
      expect(pair.relation.span.end, src.indexOf('rel') + 3);
      expect(pair.proof.span.start, src.indexOf('wf'));
    });

    test('parses multiple pairs in component order', () {
      const src =
          'fun f(m: Nat, n: Nat): Nat decreases (m, n) '
          'using (treeRel, treeWf), (natRel, natWf) := m';
      final fun = _fun(src);
      expect(fun.usingPairs, hasLength(2));
      expect(fun.usingPairs!.map((p) => (p.relation.kind as SIdentKind).name), [
        'treeRel',
        'natRel',
      ]);
      expect(fun.usingPairs!.map((p) => (p.proof.kind as SIdentKind).name), [
        'treeWf',
        'natWf',
      ]);
      expect(fun.usingSpan!.start, src.indexOf('using'));
    });

    test('parses using before a decreasing_by block', () {
      const src =
          'fun f(n: Nat): Nat decreases (n) using (rel, wf) '
          'decreasing_by { exact h } := n';
      final fun = _fun(src);
      expect(fun.usingPairs, hasLength(1));
      expect(fun.decreasingBy, isNotNull);
      expect((fun.decreasingBy!.kind as SByKind).steps, hasLength(1));
    });

    test('omitted using leaves the fields null', () {
      final fun = _fun('fun f(n: Nat): Nat decreases (n) := n');
      expect(fun.decreases, hasLength(1));
      expect(fun.usingPairs, isNull);
      expect(fun.usingSpan, isNull);
    });

    test('using is contextual and remains a legal identifier', () {
      final program = _program('''
data Nat: Type { zero: Nat; succ: Nat -> Nat; }
val using: Nat := zero
fun mapusing(using: Nat): Nat := using
''');
      expect(program.decls, hasLength(3));
      final val = program.decls[1].kind as SValKind;
      expect(val.name, 'using');
      final fun = program.decls[2].kind as SFunKind;
      expect(fun.name, 'mapusing');
    });

    test('using without decreases is a parse error', () {
      const src = 'fun f(n: Nat): Nat using (rel, wf) := n';
      final result = parseProgram(src);
      expect(result, isNot(isA<Success<ParseError, SProgram>>()));
      expect(result.errors, isNotEmpty);
    });

    test('malformed using pairs are parse errors', () {
      for (final src in <String>[
        'fun f(n: Nat): Nat decreases (n) using (rel) := n',
        'fun f(n: Nat): Nat decreases (n) using rel wf := n',
        'fun f(n: Nat): Nat decreases (n) using () := n',
        'fun f(n: Nat): Nat decreases (n) using (rel, wf := n',
      ]) {
        final result = parseProgram(src);
        expect(
          result,
          isNot(isA<Success<ParseError, SProgram>>()),
          reason: src,
        );
        expect(result.errors, isNotEmpty, reason: src);
      }
    });
  });
}
