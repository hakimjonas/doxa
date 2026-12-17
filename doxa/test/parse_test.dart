import 'package:doxa/src/parse.dart';
import 'package:doxa/src/surface.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

/// Unwrap a parser success, asserting there's no leftover.
T unwrap<T>(Result<ParseError, T> r) {
  if (r is Success<ParseError, T>) return r.value;
  if (r is Partial<ParseError, T>) return r.value;
  fail('parse failed: $r');
}

/// Assert a parse error on [input].
void expectParseError(Result<ParseError, Object?> r) {
  expect(r, isA<Failure<ParseError, Object?>>());
}

/// Assert that a program parse rejected [input] and recovered no declarations.
///
/// A rejected declaration leaves a [Partial] with the accumulated errors and
/// whatever declarations parsed around it; a wholly malformed program has an
/// empty declaration list.
void expectProgramError(Result<ParseError, SProgram> r) {
  expect(r, isNot(isA<Success<ParseError, SProgram>>()));
  expect(r.errors, isNotEmpty);
  expect(r.valueOrNull?.decls ?? const <SDecl>[], isEmpty);
}

/// Strip spans from an SExpr (recursively) for shape-only comparison.
SExprKind shape(SExpr e) {
  final k = e.kind;
  return switch (k) {
    SIdentKind() ||
    SLevelAppKind() ||
    STypeKind() ||
    SPropKind() ||
    SSPropKind() => k,
    SAppKind(:final fn, :final arg) => SAppKind(
      SExpr(shape(fn), DoxaSpan.synthetic),
      SExpr(shape(arg), DoxaSpan.synthetic),
    ),
    SEqKind(:final lhs, :final rhs) => SEqKind(
      SExpr(shape(lhs), DoxaSpan.synthetic),
      SExpr(shape(rhs), DoxaSpan.synthetic),
    ),
    SAppendKind(:final lhs, :final rhs) => SAppendKind(
      SExpr(shape(lhs), DoxaSpan.synthetic),
      SExpr(shape(rhs), DoxaSpan.synthetic),
    ),
    SLamKind(:final param, :final domain, :final body) => SLamKind(
      param,
      domain == null ? null : SExpr(shape(domain), DoxaSpan.synthetic),
      SExpr(shape(body), DoxaSpan.synthetic),
    ),
    SPiKind(:final param, :final domain, :final codomain) => SPiKind(
      param,
      SExpr(shape(domain), DoxaSpan.synthetic),
      SExpr(shape(codomain), DoxaSpan.synthetic),
    ),
    SLetKind(
      :final param,
      :final domain,
      :final bound,
      :final body,
      :final isRec,
    ) =>
      SLetKind(
        param,
        domain == null ? null : SExpr(shape(domain), DoxaSpan.synthetic),
        SExpr(shape(bound), DoxaSpan.synthetic),
        SExpr(shape(body), DoxaSpan.synthetic),
        isRec: isRec,
      ),
    SDotKind(:final qualifier, :final name) => SDotKind(
      SExpr(shape(qualifier), DoxaSpan.synthetic),
      name,
    ),
    SMatchKind(:final scrutinee, :final motive, :final cases) => SMatchKind(
      SExpr(shape(scrutinee), DoxaSpan.synthetic),
      motive == null ? null : SExpr(shape(motive), DoxaSpan.synthetic),
      [
        for (final arm in cases)
          switch (arm) {
            SMatchCase(:final ctor, :final binders, :final body) => SMatchCase(
              ctor,
              binders,
              SExpr(shape(body), DoxaSpan.synthetic),
              DoxaSpan.synthetic,
            ),
            SWildcardCase(:final body) => SWildcardCase(
              SExpr(shape(body), DoxaSpan.synthetic),
              DoxaSpan.synthetic,
            ),
          },
      ],
    ),
    SQuotKind(:final carrier, :final relation) => SQuotKind(
      SExpr(shape(carrier), DoxaSpan.synthetic),
      SExpr(shape(relation), DoxaSpan.synthetic),
    ),
    SQuotMkKind(:final arg) => SQuotMkKind(
      SExpr(shape(arg), DoxaSpan.synthetic),
    ),
    SQuotLiftKind(:final fn, :final proof) => SQuotLiftKind(
      SExpr(shape(fn), DoxaSpan.synthetic),
      SExpr(shape(proof), DoxaSpan.synthetic),
    ),
    SQuotSoundKind(:final proof) => SQuotSoundKind(
      SExpr(shape(proof), DoxaSpan.synthetic),
    ),
    SQuotIndKind(:final proof) => SQuotIndKind(
      SExpr(shape(proof), DoxaSpan.synthetic),
    ),
    SByKind() => k,
    SCalcHoleKind() => k,
    SCalcKind(:final steps) => SCalcKind([
      for (final step in steps)
        SCalcStep(
          SExpr(shape(step.lhs), DoxaSpan.synthetic),
          SExpr(shape(step.rhs), DoxaSpan.synthetic),
          SExpr(shape(step.proof), DoxaSpan.synthetic),
          DoxaSpan.synthetic,
        ),
    ]),
    SIntersectionKind() => k,
  };
}

void main() {
  group('atoms', () {
    test('identifier', () {
      final r = unwrap(parseExpr('foo'));
      expect(r.kind, const SIdentKind('foo'));
      expect(r.span.start, 0);
      expect(r.span.end, 3);
    });

    test('Type without level', () {
      final r = unwrap(parseExpr('Type'));
      expect(r.kind, const STypeKind(null));
    });

    test('Type 3', () {
      final r = unwrap(parseExpr('Type 3'));
      expect(r.kind, const STypeKind(3));
    });

    test('Type with level variable', () {
      final r = unwrap(parseExpr('Type u'));
      expect(r.kind, const STypeKind(null, levelExpr: SLevelVar('u')));
    });

    test('Type with parenthesized level expression', () {
      final r = unwrap(parseExpr('Type (max (succ u) (imax v 2))'));
      expect(
        r.kind,
        const STypeKind(
          null,
          levelExpr: SLevelMax(
            SLevelSucc(SLevelVar('u')),
            SLevelImax(SLevelVar('v'), SLevelConst(2)),
          ),
        ),
      );
    });

    test('explicit level application', () {
      final r = unwrap(parseExpr('id.{0, succ u, max v 2}'));
      final kind = r.kind as SLevelAppKind;
      expect(kind.target.kind, const SIdentKind('id'));
      expect(kind.levels, const [
        SLevelConst(0),
        SLevelSucc(SLevelVar('u')),
        SLevelMax(SLevelVar('v'), SLevelConst(2)),
      ]);
    });

    test('empty explicit level application parses as the bare name', () {
      final r = unwrap(parseExpr('id.{}'));
      expect(r.kind, const SIdentKind('id'));
    });

    test('declaration level parameters parse', () {
      final val =
          unwrap(
                parseProgram('val id.{u, v}: Type u := Type u'),
              ).decls.single.kind
              as SValKind;
      expect(val.levelParams, ['u', 'v']);
      final alias =
          unwrap(parseProgram('type T.{u} = Type u')).decls.single.kind
              as STypeAliasKind;
      expect(alias.levelParams, ['u']);
      final data =
          unwrap(
                parseProgram(
                  'data Box.{u}[A: Type u] : Type u { box: A -> Box A; }',
                ),
              ).decls.single.kind
              as SDataKind;
      expect(data.levelParams, ['u']);
      final fun =
          unwrap(
                parseProgram('fun id.{u}[A: Type u](x: A): A := x'),
              ).decls.single.kind
              as SFunKind;
      expect(fun.levelParams, ['u']);
    });

    test('parenthesized identifier', () {
      final r = unwrap(parseExpr('(foo)'));
      expect(r.kind, const SIdentKind('foo'));
    });

    test('reserved word as identifier fails', () {
      expectParseError(parseExpr('val'));
      expectParseError(parseExpr('fun'));
    });

    test('"value" is NOT the keyword "val"', () {
      final r = unwrap(parseExpr('value'));
      expect(r.kind, const SIdentKind('value'));
    });
  });

  group('application (left-associative via pratt)', () {
    test('f x', () {
      final r = unwrap(parseExpr('f x'));
      expect(
        shape(r),
        const SAppKind(
          SExpr(SIdentKind('f'), DoxaSpan.synthetic),
          SExpr(SIdentKind('x'), DoxaSpan.synthetic),
        ),
      );
    });

    test('f x y is left-associative: ((f x) y)', () {
      final r = unwrap(parseExpr('f x y'));
      final s = shape(r);
      // Outer is SApp(SApp(f, x), y)
      expect(s, isA<SAppKind>());
      final outer = s as SAppKind;
      expect(outer.arg.kind, const SIdentKind('y'));
      expect(outer.fn.kind, isA<SAppKind>());
      final inner = outer.fn.kind as SAppKind;
      expect(inner.fn.kind, const SIdentKind('f'));
      expect(inner.arg.kind, const SIdentKind('x'));
    });

    test('application with parenthesized atom', () {
      final r = unwrap(parseExpr('f (g x)'));
      final s = shape(r) as SAppKind;
      expect(s.fn.kind, const SIdentKind('f'));
      expect(s.arg.kind, isA<SAppKind>());
    });

    test('long application chain folds left', () {
      final names = List.generate(20, (i) => 'a$i');
      final r = unwrap(parseExpr(names.join(' ')));
      // Walk the tree leftward collecting idents.
      final collected = <String>[];
      SExprKind k = r.kind;
      while (k is SAppKind) {
        final arg = k.arg.kind;
        if (arg is SIdentKind) collected.add(arg.name);
        k = k.fn.kind;
      }
      if (k is SIdentKind) collected.add(k.name);
      // collected is in right-to-left order of the original list.
      expect(collected.reversed.toList(), names);
    });
  });

  group('arrows and binders', () {
    test('non-dependent arrow A -> B', () {
      final r = unwrap(parseExpr('A -> B'));
      final k = r.kind as SPiKind;
      expect(k.param, isNull);
      expect(k.domain.kind, const SIdentKind('A'));
      expect(k.codomain.kind, const SIdentKind('B'));
    });

    test('right-associative: A -> B -> C', () {
      final r = unwrap(parseExpr('A -> B -> C'));
      final outer = r.kind as SPiKind;
      expect(outer.param, isNull);
      expect(outer.domain.kind, const SIdentKind('A'));
      final inner = outer.codomain.kind as SPiKind;
      expect(inner.param, isNull);
      expect(inner.domain.kind, const SIdentKind('B'));
      expect(inner.codomain.kind, const SIdentKind('C'));
    });

    test('dependent Pi (A: Type) -> A', () {
      final r = unwrap(parseExpr('(A: Type) -> A'));
      final k = r.kind as SPiKind;
      expect(k.param, 'A');
      expect(k.domain.kind, const STypeKind(null));
      expect(k.codomain.kind, const SIdentKind('A'));
    });

    test('lambda (x: Type) => x', () {
      final r = unwrap(parseExpr('(x: Type) => x'));
      final k = r.kind as SLamKind;
      expect(k.param, 'x');
      expect(k.domain?.kind, const STypeKind(null));
      expect(k.body.kind, const SIdentKind('x'));
    });

    test('nested lambda', () {
      final r = unwrap(parseExpr('(A: Type) => (x: A) => x'));
      final outer = r.kind as SLamKind;
      expect(outer.param, 'A');
      final inner = outer.body.kind as SLamKind;
      expect(inner.param, 'x');
    });

    test('unannotated lambda (x) => x', () {
      final r = unwrap(parseExpr('(x) => x'));
      final k = r.kind as SLamKind;
      expect(k.param, 'x');
      expect(k.domain, isNull);
      expect(k.body.kind, const SIdentKind('x'));
    });

    test('parenthesized atom (x) is not a lambda', () {
      // `(x)` not followed by `=>` must backtrack to a parenthesized
      // atom, not parse as a domain-less binder.
      final r = unwrap(parseExpr('(x)'));
      expect(r.kind, const SIdentKind('x'));
    });
  });

  group('equality notation', () {
    test('a = b parses to an SEqKind', () {
      final e = unwrap(parseExpr('a = b'));
      final k = e.kind as SEqKind;
      expect(k.lhs.kind, const SIdentKind('a'));
      expect(k.rhs.kind, const SIdentKind('b'));
    });

    test('= binds looser than arithmetic and comparisons', () {
      final e = unwrap(parseExpr('a + b = b + a'));
      final k = e.kind as SEqKind;
      expect(k.lhs.kind, isA<SAppKind>());
      expect(k.rhs.kind, isA<SAppKind>());
    });

    test('= binds tighter than ->', () {
      final e = unwrap(parseExpr('a = b -> c = d'));
      final pi = e.kind as SPiKind;
      expect(pi.param, isNull);
      expect(pi.domain.kind, isA<SEqKind>());
      expect(pi.codomain.kind, isA<SEqKind>());
    });

    test('dependent binders put the equality in the codomain', () {
      final e = unwrap(parseExpr('(a: Nat) -> (b: Nat) -> a + b = b + a'));
      var cur = e.kind as SPiKind;
      expect(cur.domain.kind, const SIdentKind('Nat'));
      cur = cur.codomain.kind as SPiKind;
      expect(cur.domain.kind, const SIdentKind('Nat'));
      expect(cur.codomain.kind, isA<SEqKind>());
    });

    test('a chained equality is rejected', () {
      expectParseError(parseExpr('a = b = c'));
    });

    test('== is still the equals application', () {
      final e = unwrap(parseExpr('a == b'));
      final k = e.kind as SAppKind;
      expect((k.fn.kind as SAppKind).fn.kind, const SIdentKind('equals'));
    });

    test('a calc chain keeps its relation = and proof :=', () {
      final e = unwrap(parseExpr('calc(a = b := h; _ = c := k)'));
      final calc = e.kind as SCalcKind;
      expect(calc.steps, hasLength(2));
      expect(calc.steps[0].lhs.kind, const SIdentKind('a'));
      expect(calc.steps[0].rhs.kind, const SIdentKind('b'));
      expect(calc.steps[1].lhs.kind, isA<SCalcHoleKind>());
      expect(calc.steps[1].rhs.kind, const SIdentKind('c'));
    });

    test('an equality used as an argument needs parentheses', () {
      final e = unwrap(parseExpr('f (a = b)'));
      final app = e.kind as SAppKind;
      expect(app.arg.kind, isA<SEqKind>());
      expectParseError(parseExpr('f a = b = c'));
    });
  });

  group('append notation', () {
    test('xs ++ ys parses to an SAppendKind', () {
      final e = unwrap(parseExpr('xs ++ ys'));
      final k = e.kind as SAppendKind;
      expect(k.lhs.kind, const SIdentKind('xs'));
      expect(k.rhs.kind, const SIdentKind('ys'));
    });

    test('++ is right-associative', () {
      final e = unwrap(parseExpr('a ++ b ++ c'));
      final k = e.kind as SAppendKind;
      expect(k.lhs.kind, const SIdentKind('a'));
      final rhs = k.rhs.kind as SAppendKind;
      expect(rhs.lhs.kind, const SIdentKind('b'));
      expect(rhs.rhs.kind, const SIdentKind('c'));
    });

    test('++ binds looser than + and tighter than == and =', () {
      final cmp = unwrap(parseExpr('a + b ++ c == d')).kind as SAppKind;
      final cmpLhs = (cmp.fn.kind as SAppKind).arg.kind as SAppendKind;
      expect(cmpLhs.lhs.kind, isA<SAppKind>());
      expect(cmpLhs.rhs.kind, const SIdentKind('c'));

      final eq = unwrap(parseExpr('a ++ b = c')).kind as SEqKind;
      expect(eq.lhs.kind, isA<SAppendKind>());
      expect(eq.rhs.kind, const SIdentKind('c'));
    });

    test('++ binds tighter than ->', () {
      final pi = unwrap(parseExpr('a ++ b -> c')).kind as SPiKind;
      expect(pi.domain.kind, isA<SAppendKind>());
      expect(pi.codomain.kind, const SIdentKind('c'));
    });

    test('a calc endpoint can spell append', () {
      final e = unwrap(parseExpr('calc(xs ++ ys = zs := h)'));
      final calc = e.kind as SCalcKind;
      expect(calc.steps.single.lhs.kind, isA<SAppendKind>());
      expect(calc.steps.single.rhs.kind, const SIdentKind('zs'));
    });

    test('the explicit append application is unchanged', () {
      final e = unwrap(parseExpr('append xs ys'));
      expect(e.kind, isA<SAppKind>());
    });
  });

  group('declarations', () {
    test('val x := y', () {
      final r = unwrap(parseProgram('val x := y'));
      expect(r.decls, hasLength(1));
      final d = r.decls[0].kind as SValKind;
      expect(d.name, 'x');
      expect(d.type, isNull);
      expect(d.body.kind, const SIdentKind('y'));
    });

    test('val with type annotation', () {
      final r = unwrap(parseProgram('val x: Type := Type'));
      final d = r.decls[0].kind as SValKind;
      expect(d.name, 'x');
      expect(d.type?.kind, const STypeKind(null));
      expect(d.body.kind, const STypeKind(null));
    });

    test('type alias', () {
      final r = unwrap(parseProgram('type T = Type'));
      final d = r.decls[0].kind as STypeAliasKind;
      expect(d.name, 'T');
    });

    test('the legacy val/fun/theorem definition separator is rejected', () {
      expectProgramError(parseProgram('val x: Type = Type'));
      expectProgramError(parseProgram('val x = Type'));
      expectProgramError(parseProgram('fun id(x: A): A = x'));
      expectProgramError(parseProgram('theorem t : Type = Type'));
      expectParseError(parseExpr('{ val x: Type = Type; x }'));
      // `have h : P = p` is not the old separator: with `=` as equality it
      // is a `have` of type `P = p` with no proof. The migrated spelling is
      // `have h : P := p`.
    });

    test('fun with params', () {
      final r = unwrap(parseProgram('fun id(x: A): A := x'));
      final d = r.decls[0].kind as SFunKind;
      expect(d.name, 'id');
      expect(d.typeParams, isEmpty);
      expect(d.params, hasLength(1));
      expect(d.params[0].$1, 'x');
      expect(d.params[0].$2.kind, const SIdentKind('A'));
      expect(d.returnType.kind, const SIdentKind('A'));
      expect(d.body.kind, const SIdentKind('x'));
    });

    test('fun with type params', () {
      final r = unwrap(parseProgram('fun id[A: Type](x: A): A := x'));
      final d = r.decls[0].kind as SFunKind;
      expect(d.typeParams, hasLength(1));
      expect(d.typeParams[0].name, 'A');
      expect(d.typeParams[0].kind?.kind, const STypeKind(null));
      expect(d.typeParams[0].isImplicit, isFalse);
    });

    test('fun with implicit type params', () {
      final r = unwrap(parseProgram('fun id{A: Type}(x: A): A := x'));
      final d = r.decls[0].kind as SFunKind;
      expect(d.typeParams, hasLength(1));
      expect(d.typeParams[0].name, 'A');
      expect(d.typeParams[0].kind?.kind, const STypeKind(null));
      expect(d.typeParams[0].isImplicit, isTrue);
    });

    test('fun mixing explicit and implicit type params', () {
      final r = unwrap(parseProgram('fun f[A: Type]{B: Type}(x: A): B := x'));
      final d = r.decls[0].kind as SFunKind;
      expect(d.typeParams, hasLength(2));
      expect(d.typeParams[0].name, 'A');
      expect(d.typeParams[0].isImplicit, isFalse);
      expect(d.typeParams[1].name, 'B');
      expect(d.typeParams[1].isImplicit, isTrue);
    });

    test('fun with multiple names in implicit group', () {
      final r = unwrap(parseProgram('fun g{A: Type, B: Type}(x: A): B := x'));
      final d = r.decls[0].kind as SFunKind;
      expect(d.typeParams, hasLength(2));
      expect(d.typeParams[0].name, 'A');
      expect(d.typeParams[0].isImplicit, isTrue);
      expect(d.typeParams[1].name, 'B');
      expect(d.typeParams[1].isImplicit, isTrue);
    });

    test('multiple declarations', () {
      final r = unwrap(parseProgram('val x := y val z := w'));
      expect(r.decls, hasLength(2));
    });

    test('missing declaration body reports one expression expectation', () {
      final result = parseProgram('val value : Type :=\n');

      expect(result, isA<Partial<ParseError, SProgram>>());
      expect(result.valueOrNull!.decls, isEmpty);
      expect(
        result.errors.whereType<CustomError>().map((error) => error.message),
        contains('expected an expression'),
      );
    });

    test('a malformed declaration keeps the declarations around it', () {
      final result = parseProgram(
        'val good : Type := Type\n'
        'val bad : Type :=\n'
        'val after : Type := Type\n',
      );

      expect(result, isA<Partial<ParseError, SProgram>>());
      final decls = result.valueOrNull!.decls;
      expect(decls, hasLength(2));
      expect((decls[0].kind as SValKind).name, 'good');
      expect((decls[1].kind as SValKind).name, 'after');
      expect(result.errors, isNotEmpty);
    });

    test('recovery resumes at another declaration start', () {
      final result = parseProgram(
        'val bad : Type :=\n'
        'fun identity(x: Type): Type := x\n',
      );

      expect(result, isA<Partial<ParseError, SProgram>>());
      final decls = result.valueOrNull!.decls;
      expect(decls, hasLength(1));
      expect((decls.single.kind as SFunKind).name, 'identity');
      expect(result.errors, isNotEmpty);
    });

    test('reads leading imports before a later incomplete declaration', () {
      final imports = parseLeadingImports(
        'import "dependency.doxa"\nval value : Type :=\n',
      );

      expect(imports, hasLength(1));
      expect((imports.single.kind as SImportKind).path, 'dependency.doxa');
    });
  });

  group('comments and whitespace', () {
    test('line comment is skipped', () {
      final r = unwrap(parseExpr('// leading\n foo'));
      expect(r.kind, const SIdentKind('foo'));
    });

    test('block comment is skipped', () {
      final r = unwrap(parseExpr('/* block */ foo'));
      expect(r.kind, const SIdentKind('foo'));
    });

    test('nested block comment', () {
      final r = unwrap(parseExpr('/* outer /* inner */ still outer */ foo'));
      expect(r.kind, const SIdentKind('foo'));
    });

    test('mixed whitespace and comments', () {
      final r = unwrap(parseExpr('// first\n  /* block */ foo\n // trailing'));
      expect(r.kind, const SIdentKind('foo'));
    });
  });

  group('spans', () {
    test('simple ident span covers the identifier', () {
      final r = unwrap(parseExpr('hello'));
      expect(r.span, const DoxaSpan(0, 5));
    });

    test('ident span excludes trailing whitespace', () {
      final r = unwrap(parseExpr('hello '));
      expect(r.span, const DoxaSpan(0, 5));
    });

    test('application span covers both subterms', () {
      final r = unwrap(parseExpr('f x'));
      expect(r.span.start, 0);
      expect(r.span.end, 3);
    });

    test('lambda span covers everything from ( to body end', () {
      final r = unwrap(parseExpr('(x: A) => x'));
      expect(r.span.start, 0);
      expect(r.span.end, 11);
    });

    test('binder spans cover identifier tokens', () {
      final lambda = unwrap(parseExpr('(x: A) => x')).kind as SLamKind;
      final pi = unwrap(parseExpr('(x: A) -> x')).kind as SPiKind;
      final fun =
          unwrap(
                parseProgram('fun id[A: Type](value: A) : A := value'),
              ).decls.single.kind
              as SFunKind;

      expect(lambda.paramSpan, const DoxaSpan(1, 2));
      expect(pi.paramSpan, const DoxaSpan(1, 2));
      expect(fun.typeParams.single.span, const DoxaSpan(7, 8));
      expect(fun.paramSpans.single, const DoxaSpan(16, 21));
    });
  });
}
