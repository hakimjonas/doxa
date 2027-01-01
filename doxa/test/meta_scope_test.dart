/// Inlining an open solved meta under binders added after its declaration
/// shifts the escaped indices; inlining at or above its declaration level
/// does not, and below it leaves the meta untouched.
library;

import 'package:doxa/src/ctx.dart';
import 'package:doxa/src/env.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/meta.dart';
import 'package:doxa/src/registry.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:test/test.dart';

CNil _base(MetaContext metas) => CNil.withRegistries(
  dataDecls: const <DataDecl>[],
  topBindings: const <String, TopBindingEntry>{},
  metas: metas,
);

void main() {
  group('meta scope at inlining', () {
    test('an open solution is shifted under an added binder', () {
      final metas = MetaContext();
      final base = _base(metas);
      final ctx = base.extend(const VType(LLevel(0)));
      final m = metas.freshTermMeta(const VType(LLevel(0)), ctx);
      metas.solve(m, const TBound(0));
      // Two binders are entered; the meta was declared under one.
      final term = TLam(
        const TType(LLevel(0)),
        TLam(const TType(LLevel(0)), TMeta(m)),
      );

      final inlined = inlineSolvedMetas(term, metas, outerDepth: 0);

      final outer = inlined as TLam;
      final inner = outer.body as TLam;
      expect(inner.body, const TBound(1));
      expect(() => infer(base, inlined), returnsNormally);
    });

    test('the same solution at its declaration level is unchanged', () {
      final metas = MetaContext();
      final base = _base(metas);
      final ctx = base.extend(const VType(LLevel(0)));
      final m = metas.freshTermMeta(const VType(LLevel(0)), ctx);
      metas.solve(m, const TBound(0));
      final term = TLam(const TType(LLevel(0)), TMeta(m));

      final inlined = inlineSolvedMetas(term, metas, outerDepth: 0);

      final outer = inlined as TLam;
      expect(outer.body, const TBound(0));
    });

    test('an ambient below the declaration level leaves the meta', () {
      final metas = MetaContext();
      final base = _base(metas);
      final ctx = base.extend(const VType(LLevel(0)));
      final m = metas.freshTermMeta(const VType(LLevel(0)), ctx);
      metas.solve(m, const TBound(0));

      final inlined = inlineSolvedMetas(TMeta(m), metas, outerDepth: 0);

      expect(inlined, isA<TMeta>());
      expect((inlined as TMeta).id, m);
    });

    test('the caller-supplied ambient drives the shift', () {
      // A caller holding a term quoted at level 2 must pass outerDepth: 2.
      // Omitting it (0) is below the declaration level and leaves the meta.
      final metas = MetaContext();
      final base = _base(metas);
      final ctx = base.extend(const VType(LLevel(0)));
      final m = metas.freshTermMeta(const VType(LLevel(0)), ctx);
      metas.solve(m, const TBound(0));

      final shifted = inlineSolvedMetas(TMeta(m), metas, outerDepth: 2);
      expect(shifted, const TBound(1));

      final untouched = inlineSolvedMetas(TMeta(m), metas);
      expect(untouched, isA<TMeta>());
      expect((untouched as TMeta).id, m);
    });

    test('an open lambda-wrapped bare-meta chain keeps its ambient', () {
      final metas = MetaContext();
      final base = _base(metas);
      final ctx1 = base.extend(const VType(LLevel(0)));
      final ctx2 = ctx1.extend(const VType(LLevel(0)));
      final m1 = metas.freshTermMeta(const VType(LLevel(0)), ctx1);
      final m2 = metas.freshTermMeta(const VType(LLevel(0)), ctx2);
      metas.solve(m2, const TBound(1), openAtLocalCtx: true);
      metas.solve(
        m1,
        TLam(const TType(LLevel(0)), TMeta(m2)),
        openAtLocalCtx: true,
      );

      final inlined = inlineSolvedMetas(TMeta(m1), metas, outerDepth: 1);

      expect(firstMetaIdIn(inlined), isNull);
      expect(inlined, const TLam(TType(LLevel(0)), TBound(1)));
    });

    test('a closed-over-context lambda chain keeps root ambient 0', () {
      final metas = MetaContext();
      final base = _base(metas);
      final ctx2 = base
          .extend(const VType(LLevel(0)))
          .extend(const VType(LLevel(0)));
      final ctx3 = ctx2.extend(const VType(LLevel(0)));
      final m = metas.freshTermMeta(const VType(LLevel(0)), ctx2);
      final main = metas.freshTermMeta(const VType(LLevel(0)), ctx3);
      metas.solve(main, const TBound(0), openAtLocalCtx: true);
      metas.solve(
        m,
        closeTermOverCtx(TLam(const TType(LLevel(0)), TMeta(main)), ctx2),
      );

      final inlined = inlineSolvedMetas(
        TLam(const TType(LLevel(0)), TLam(const TType(LLevel(0)), TMeta(m))),
        metas,
      );

      expect(firstMetaIdIn(inlined), isNull);
      var current = inlined;
      for (var i = 0; i < 5; i++) {
        expect(current, isA<TLam>(), reason: 'binder $i');
        current = (current as TLam).body;
      }
      expect(current, const TBound(0));
    });
  });
}
