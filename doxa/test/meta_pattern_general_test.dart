/// General Miller pattern unification: arbitrary distinct-variable spines.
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

Value _applySpine(Value base, List<int> levels) {
  var v = base;
  for (final level in levels) {
    v = apply(v, VNeutral(NVar(level)));
  }
  return v;
}

void main() {
  group('General flex-rigid spines', () {
    test('permutation spine [2, 0, 1] solves with real domains', () {
      final metas = MetaContext();
      final metaType = eval(_typePiChain(3), const ENil());
      final id = metas.freshTermMeta(metaType, const CNil());
      final applied = _applySpine(eval(TMeta(id), const ENil()), [2, 0, 1]);
      const target = VNeutral(NVar(0));
      final r = conv(3, applied, target, metas: metas);
      expect(r, isA<ConvOk>());
      expect(metas.isSolved(id), isTrue);
      expect(
        metas.solutionOf(id),
        const TLam(
          TType(LLevel(0)),
          TLam(TType(LLevel(0)), TLam(TType(LLevel(0)), TBound(1))),
        ),
      );
      // Re-applying the solution to the same spine reproduces the target.
      final solV = eval(metas.solutionOf(id), const ENil());
      final back = _applySpine(solV, [2, 0, 1]);
      expect(conv(3, back, target, metas: metas), isA<ConvOk>());
    });

    test('cyclic spine [1, 2, 0] solves', () {
      final metas = MetaContext();
      final metaType = eval(_typePiChain(3), const ENil());
      final id = metas.freshTermMeta(metaType, const CNil());
      final applied = _applySpine(eval(TMeta(id), const ENil()), [1, 2, 0]);
      const target = VNeutral(NVar(2));
      final r = conv(3, applied, target, metas: metas);
      expect(r, isA<ConvOk>());
      expect(metas.isSolved(id), isTrue);
      // x2 is at spine position 1, so inside a 3-λ chain it is TBound(1).
      expect(
        metas.solutionOf(id),
        const TLam(
          TType(LLevel(0)),
          TLam(TType(LLevel(0)), TLam(TType(LLevel(0)), TBound(1))),
        ),
      );
    });

    test('subset spine [2] solves against a function-typed top binding', () {
      final metas = MetaContext();
      final fnType = eval(
        const TPi(TType(LLevel(0)), TPi(TType(LLevel(0)), TType(LLevel(0)))),
        const ENil(),
      );
      final topBindings = <String, TopBindingEntry>{
        'f': TopBindingEntry(fnType, const VNeutral(NTop('f'))),
      };
      final base = CNil.withRegistries(
        dataDecls: const <DataDecl>[],
        topBindings: topBindings,
        metas: metas,
      );
      final metaType = eval(_typePiChain(3), const ENil());
      final id = metas.freshTermMeta(metaType, base);
      final applied = _applySpine(eval(TMeta(id), const ENil()), [2]);
      final r = conv(
        3,
        applied,
        const VNeutral(NTop('f')),
        metas: metas,
        topBindings: topBindings,
      );
      expect(r, isA<ConvOk>());
      expect(metas.isSolved(id), isTrue);
      final sol = metas.solutionOf(id) as TLam;
      expect(sol.domain, const TType(LLevel(0)));
      expect(sol.body, const TTop('f'));
    });

    test('non-canonical two-element permutation [2, 0] solves', () {
      final metas = MetaContext();
      final fnType = eval(
        const TPi(TType(LLevel(0)), TType(LLevel(0))),
        const ENil(),
      );
      final topBindings = <String, TopBindingEntry>{
        'f': TopBindingEntry(fnType, const VNeutral(NTop('f'))),
      };
      final base = CNil.withRegistries(
        dataDecls: const <DataDecl>[],
        topBindings: topBindings,
        metas: metas,
      );
      final metaType = eval(_typePiChain(3), const ENil());
      final id = metas.freshTermMeta(metaType, base);
      final applied = _applySpine(eval(TMeta(id), const ENil()), [2, 0]);
      final r = conv(
        3,
        applied,
        const VNeutral(NTop('f')),
        metas: metas,
        topBindings: topBindings,
      );
      expect(r, isA<ConvOk>());
      expect(metas.isSolved(id), isTrue);
      expect(
        metas.solutionOf(id),
        const TLam(TType(LLevel(0)), TLam(TType(LLevel(0)), TTop('f'))),
      );
    });

    test('dependent telescope domain comes from the real telescope', () {
      final metas = MetaContext();
      // (A: Type0) -> (x: A) -> A
      final metaType = eval(
        const TPi(TType(LLevel(0)), TPi(TBound(0), TBound(1))),
        const ENil(),
      );
      final id = metas.freshTermMeta(metaType, const CNil());
      final applied = _applySpine(eval(TMeta(id), const ENil()), [0, 1]);
      // x is level 1 in the ambient context; the result has type A.
      final r = conv(2, applied, const VNeutral(NVar(1)), metas: metas);
      expect(r, isA<ConvOk>());
      expect(metas.isSolved(id), isTrue);
      // λ(A: Type0). λ(x: A). x
      expect(
        metas.solutionOf(id),
        const TLam(TType(LLevel(0)), TLam(TBound(0), TBound(0))),
      );
    });

    test('spine variable beyond the telescope is rejected', () {
      final metas = MetaContext();
      final metaType = eval(_typePiChain(2), const ENil());
      final id = metas.freshTermMeta(metaType, const CNil());
      final applied = _applySpine(eval(TMeta(id), const ENil()), [2]);
      final r = conv(3, applied, const VNeutral(NVar(0)), metas: metas);
      expect(r, isA<ConvMismatch>());
      expect(metas.isSolved(id), isFalse);
    });
  });

  group('General spine scope and occurs checks', () {
    test('rigid side referencing a variable outside a permutation spine', () {
      final metas = MetaContext();
      final metaType = eval(_typePiChain(3), const ENil());
      final id = metas.freshTermMeta(metaType, const CNil());
      final applied = _applySpine(eval(TMeta(id), const ENil()), [0, 2]);
      // x1 is outside the spine [x0, x2].
      final r = conv(3, applied, const VNeutral(NVar(1)), metas: metas);
      expect(r, isA<ConvMismatch>());
      expect(metas.isSolved(id), isFalse);
    });

    test('rigid side referencing a variable outside the meta context', () {
      final metas = MetaContext();
      final metaType = eval(_typePiChain(2), const ENil());
      final id = metas.freshTermMeta(metaType, const CNil());
      final applied = _applySpine(eval(TMeta(id), const ENil()), [1, 0]);
      // x2 is not in the pattern spine or the meta's empty local context.
      final r = conv(3, applied, const VNeutral(NVar(2)), metas: metas);
      expect(r, isA<ConvMismatch>());
      expect(metas.isSolved(id), isFalse);
    });

    test('occurs check rejects a general-spine solution mentioning itself', () {
      final metas = MetaContext();
      final metaType = eval(_typePiChain(3), const ENil());
      final id = metas.freshTermMeta(metaType, const CNil());
      final metaV = eval(TMeta(id), const ENil());
      final applied = _applySpine(metaV, [2, 0, 1]);
      final rigid = VData('Tag', <Value>[metaV]);
      final r = conv(3, applied, rigid, metas: metas);
      expect(r, isA<ConvMismatch>());
      expect(metas.isSolved(id), isFalse);
    });
  });
}
