/// General Miller / Abel-Pientka flex-flex intersection and pruning.
library;

import 'package:doxa/src/ctx.dart';
import 'package:doxa/src/env.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/meta.dart';
import 'package:doxa/src/registry.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:test/test.dart';

Term _typePiChain(int arity) {
  Term t = const TType(LLevel(0));
  for (var i = 0; i < arity; i++) {
    t = TPi(const TType(LLevel(0)), t);
  }
  return t;
}

Value _metaApplied(int id, List<int> levels) {
  var v = eval(TMeta(id), const ENil());
  for (final level in levels) {
    v = apply(v, VNeutral(NVar(level)));
  }
  return v;
}

void main() {
  group('General flex-flex intersection', () {
    test('different metas with non-prefix shared variables in permutation', () {
      final metas = MetaContext();
      final typeA = eval(_typePiChain(3), const ENil());
      final typeB = eval(_typePiChain(3), const ENil());
      final a = metas.freshTermMeta(typeA, const CNil());
      final b = metas.freshTermMeta(typeB, const CNil());
      // ?a x0 x1 x2 ≡ ?b x2 x0 x1 : shared variables in non-prefix order.
      final va = _metaApplied(a, [0, 1, 2]);
      final vb = _metaApplied(b, [2, 0, 1]);
      final r = conv(3, va, vb, metas: metas);
      expect(r, isA<ConvOk>());
      expect(metas.isSolved(a), isTrue);
      expect(metas.isSolved(b), isTrue);
      expect(metas.length, 3);
      // Applying both solved sides to their spines yields the same
      // intersection application ?gamma x0 x2.
      final sa = eval(metas.solutionOf(a), const ENil());
      final sb = eval(metas.solutionOf(b), const ENil());
      var appliedA = sa;
      for (final v in [
        const VNeutral(NVar(0)),
        const VNeutral(NVar(1)),
        const VNeutral(NVar(2)),
      ]) {
        appliedA = apply(appliedA, v);
      }
      var appliedB = sb;
      for (final v in [
        const VNeutral(NVar(2)),
        const VNeutral(NVar(0)),
        const VNeutral(NVar(1)),
      ]) {
        appliedB = apply(appliedB, v);
      }
      expect(conv(3, appliedA, appliedB), isA<ConvOk>());
    });

    test('empty shared-variable intersection allocates a constant meta', () {
      final metas = MetaContext();
      final typeA = eval(_typePiChain(2), const ENil());
      final typeB = eval(_typePiChain(2), const ENil());
      final a = metas.freshTermMeta(typeA, const CNil());
      final b = metas.freshTermMeta(typeB, const CNil());
      // Subset spines [x0] and [x1] share no variable; both leave the
      // remaining one-Pi result type, so the constant intersection meta
      // inhabits Type0 -> Type0.
      final r = conv(
        2,
        _metaApplied(a, [0]),
        _metaApplied(b, [1]),
        metas: metas,
      );
      expect(r, isA<ConvOk>());
      expect(metas.isSolved(a), isTrue);
      expect(metas.isSolved(b), isTrue);
      expect(metas.length, 3);
      expect(metas.solutionOf(a), const TLam(TType(LLevel(0)), TMeta(2)));
      expect(metas.solutionOf(b), const TLam(TType(LLevel(0)), TMeta(2)));
    });

    test('pruning rejects a rigid term retaining an unavailable variable', () {
      final metas = MetaContext();
      final metaType = eval(_typePiChain(2), const ENil());
      final m = metas.freshTermMeta(metaType, const CNil());
      final n = metas.freshTermMeta(
        eval(_typePiChain(1), const ENil()),
        const CNil(),
      );
      // Rigid wrapper `tag (?n x1)` keeps x1, which is not in ?m's spine.
      final rigid = VData('Tag', <Value>[
        _metaApplied(n, [1]),
      ]);
      final r = conv(2, _metaApplied(m, [0]), rigid, metas: metas);
      expect(r, isA<ConvMismatch>());
      expect(metas.isSolved(m), isFalse);
    });

    test('same-meta diverging spines uses aligned general solution', () {
      final metas = MetaContext();
      final typeM = eval(_typePiChain(2), const ENil());
      final m = metas.freshTermMeta(typeM, const CNil());
      // ?m x0 x1 ≡ ?m x0 x2 : aligned position 0 carries x0.
      final r = conv(
        3,
        _metaApplied(m, [0, 1]),
        _metaApplied(m, [0, 2]),
        metas: metas,
      );
      expect(r, isA<ConvOk>());
      expect(metas.isSolved(m), isTrue);
      expect(metas.length, 2);
      expect(
        metas.solutionOf(m),
        const TLam(
          TType(LLevel(0)),
          TLam(TType(LLevel(0)), TApp(TMeta(1), TBound(1))),
        ),
      );
    });

    test('same-meta with no aligned variable falls back to const approx', () {
      final metas = MetaContext();
      final typeM = eval(_typePiChain(1), const ENil());
      final m = metas.freshTermMeta(typeM, const CNil());
      final r = conv(
        2,
        _metaApplied(m, [1]),
        _metaApplied(m, [0]),
        metas: metas,
      );
      expect(r, isA<ConvOk>());
      expect(metas.isSolved(m), isTrue);
      expect(metas.solutionOf(m), const TLam(TType(LLevel(0)), TMeta(1)));
    });

    test('const approximation restores snapshot on failed validation', () {
      final metas = MetaContext();
      // An artificial domain value with an out-of-scope variable makes
      // the constant-approximation candidate fail validation.
      const typeM = VPi(VNeutral(NVar(0)), Closure(ENil(), TType(LLevel(0))));
      final m = metas.freshTermMeta(typeM, const CNil());
      final base = eval(TMeta(m), const ENil());
      final v1 = apply(base, const VNeutral(NVar(0)));
      final v2 = apply(base, const VNeutral(NVar(1)));
      final r = conv(2, v1, v2, metas: metas);
      expect(r, isA<ConvMismatch>());
      expect(metas.length, 1);
      expect(metas.constraints, isEmpty);
      expect(metas.isSolved(m), isFalse);
    });

    test('flex-flex validation postponement records a deferred equation', () {
      final metas = MetaContext();
      final base = CNil.withRegistries(
        dataDecls: const <DataDecl>[],
        topBindings: const <String, TopBindingEntry>{},
        metas: metas,
      );
      final ctx1 = base.extend(const VType(LLevel(0)));
      final k2 = metas.freshTermMeta(const VType(LLevel(0)), ctx1);
      final m2Type = eval(
        const TPi(TType(LLevel(0)), TType(LLevel(0))),
        const ENil(),
      );
      final m2 = metas.freshTermMeta(m2Type, const CNil());
      // A domain that is itself an unsolved non-pattern meta application;
      // checking a candidate solution against it postpones.
      final domain = VNeutral(NApp(NMeta(m2), VNeutral(NMeta(k2))));
      final typeA = VPi(domain, const Closure(ENil(), TType(LLevel(0))));
      final a = metas.freshTermMeta(typeA, const CNil());
      final b = metas.freshTermMeta(typeA, const CNil());
      final r = conv(
        1,
        _metaApplied(a, [0]),
        _metaApplied(b, [0]),
        metas: metas,
      );
      expect(r, isA<ConvPostponed>());
      expect(metas.isSolved(a), isFalse);
      expect(metas.isSolved(b), isFalse);
      expect(metas.constraints, hasLength(1));
      final c = metas.constraints.single as TermPostponedConstraint;
      expect(c.kind, PostponedConstraintKind.deferredUnificationEquation);
      expect(c.reason, contains('validation postponed'));
    });

    test('same-meta validation postponement records a deferred equation', () {
      final metas = MetaContext();
      final base = CNil.withRegistries(
        dataDecls: const <DataDecl>[],
        topBindings: const <String, TopBindingEntry>{},
        metas: metas,
      );
      final ctx1 = base.extend(const VType(LLevel(0)));
      final k2 = metas.freshTermMeta(const VType(LLevel(0)), ctx1);
      final m2Type = eval(
        const TPi(TType(LLevel(0)), TType(LLevel(0))),
        const ENil(),
      );
      final m2 = metas.freshTermMeta(m2Type, const CNil());
      final domain = VNeutral(NApp(NMeta(m2), VNeutral(NMeta(k2))));
      final typeM = VPi(
        domain,
        const Closure(
          ENil(),
          TPi(TType(LLevel(0)), TPi(TType(LLevel(0)), TType(LLevel(0)))),
        ),
      );
      final m = metas.freshTermMeta(typeM, const CNil());
      final r = conv(
        3,
        _metaApplied(m, [0, 1, 2]),
        _metaApplied(m, [0, 2, 1]),
        metas: metas,
      );
      expect(r, isA<ConvPostponed>());
      expect(metas.isSolved(m), isFalse);
      expect(metas.constraints, hasLength(1));
      final c = metas.constraints.single as TermPostponedConstraint;
      expect(c.kind, PostponedConstraintKind.deferredUnificationEquation);
      expect(c.reason, contains('same-meta solution validation postponed'));
    });

    test('different metas with incompatible domains fail validation', () {
      final metas = MetaContext();
      const nat = VData('Nat', <Value>[]);
      const boolType = VData('Bool', <Value>[]);
      final base = CNil.withRegistries(
        dataDecls: const <DataDecl>[],
        topBindings: const <String, TopBindingEntry>{},
        metas: metas,
      );
      final ctxA = base.extend(nat);
      final ctxB = base.extend(boolType);
      final typeA = eval(
        const TPi(TData('Nat', []), TData('Nat', [])),
        const ENil(),
      );
      final typeB = eval(
        const TPi(TData('Bool', []), TData('Nat', [])),
        const ENil(),
      );
      final a = metas.freshTermMeta(typeA, ctxA);
      final b = metas.freshTermMeta(typeB, ctxB);
      final r = conv(
        1,
        VNeutral(NApp(NMeta(a), const VNeutral(NVar(0)))),
        VNeutral(NApp(NMeta(b), const VNeutral(NVar(0)))),
        metas: metas,
      );
      expect(r, isA<ConvMismatch>());
      expect(metas.isSolved(a), isFalse);
      expect(metas.isSolved(b), isFalse);
    });
  });
}
