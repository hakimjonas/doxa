/// The bounded level substitution: an absent target does not open a binder,
/// a present target still substitutes under it, and the optimized substitution
/// agrees with the eager one on representative values.
library;

import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/checker.dart';
import 'package:doxa_checker/src/term.dart';
import 'package:doxa_checker/src/value.dart';
import 'package:test/test.dart';

void main() {
  late Globals globals;

  setUpAll(() {
    globals = loadArtifact('test/fixtures/toy.export.json').globals;
  });

  const dataId = 'toy/Toy';
  const eqId = 'doxa_stdlib/stdlib/prelude/Eq';
  const zero = VConstr(dataId, 'zero', <Value>[]);

  Ctx ctxAt(int level) => Ctx(
    [for (var i = 0; i < level; i++) const VType(LConst(0))],
    [for (var i = 0; i < level; i++) VNeutral(NVar(i), const <Value>[])],
    globals,
  );

  /// A shared value with [depth] doubling levels, so its tree has about
  /// `2^(depth + 1)` nodes.
  Value shared(int depth, Value leaf) {
    var value = leaf;
    for (var i = 0; i < depth; i++) {
      value = VNeutral(const NTop('probe/shared'), [value, value]);
    }
    return value;
  }

  /// A lambda that reads the captured value at [env] position 0 through its
  /// body `?1`. Opening it copies that captured value.
  VLam reader(Value captured) => VLam(
    const VType(LConst(0)),
    TermClosure(const TBound(1), Env([captured], globals)),
  );

  group('the bound', () {
    test('does not open a binder that cannot read the target', () {
      final huge = shared(22, const VProp());
      final value = reader(huge);
      debugSubstitutionVisits = 0;
      final result = debugSubstituteAt(value, 40, const VProp(), 0);
      // Before the bound this substitution visited 8,388,609 nodes: it opened
      // the binder, evaluated the captured value, and copied its 2^23 - 1
      // nodes. The bound skips the binder.
      expect(debugSubstitutionVisits, lessThan(2000));
      expect(apply(result, const VProp()), same(huge));
    });

    test('keeps the eager substitution when the body reads the target', () {
      const target = VNeutral(NVar(3), <Value>[]);
      final value = reader(target);
      final result = debugSubstituteAt(value, 3, zero, 0);
      expect(conv(ctxAt(4), apply(result, const VProp()), zero), isTrue);
    });

    test('keeps the eager substitution for an opaque closure', () {
      final value = VLam(const VType(LConst(0)), FnClosure((arg) => arg));
      debugSubstitutionVisits = 0;
      debugSubstituteAt(value, 3, zero, 0);
      // The FnClosure cannot be inspected, so the binder is opened.
      expect(debugSubstitutionVisits, greaterThan(1));
    });
  });

  test('a projection substitutes its expression', () {
    const target = VNeutral(NVar(2), <Value>[]);
    const replacement = VNeutral(NVar(0), <Value>[]);
    const value = VNeutral(NProj(target, 'field'), [target]);
    final optimized = debugSubstituteAt(value, 2, replacement, 3);
    final eager = _eagerSubstitute(value, 2, replacement, 3);
    expect(conv(ctxAt(4), optimized, eager), isTrue);
    expect(conv(ctxAt(4), eager, optimized), isTrue);
  });

  group('the checker call sites', () {
    /// A value with a large captured part the binder does not read. Opening
    /// the binder would copy that part.
    VLam hugeLambda() => reader(shared(15, const VProp()));

    test('the application branch skips a target-free type', () {
      final expected = VData(eqId, [
        const VData(dataId, <Value>[]),
        hugeLambda(),
        hugeLambda(),
      ]);
      final ctx = Ctx(
        [const VProp(), expected],
        [const VProp(), const VNeutral(NVar(0), <Value>[])],
        globals,
      );
      debugSubstitutionVisits = 0;
      // Before the bound this check visited 262,146 nodes: one captured value
      // was opened and copied twice.
      // ((x: Prop) => ?1) ?1 checks the body against the application type
      // with the lambda binder substituted.
      checkType(ctx, const TApp(TLam(TProp(), TBound(1)), TBound(1)), expected);
      expect(debugSubstitutionVisits, lessThan(5000));
    });

    test('the type-motive arm skips a target-free expected type', () {
      final expected = VData(eqId, [
        const VData(dataId, <Value>[]),
        hugeLambda(),
        hugeLambda(),
      ]);
      final ctx = Ctx(
        [expected, const VData(dataId, <Value>[])],
        [expected, const VNeutral(NVar(1), <Value>[])],
        globals,
      );
      const match = TMatch(TBound(0), TBound(1), [
        MatchCase('zero', 0, TBound(1)),
        MatchCase('succ', 1, TBound(2)),
      ]);
      debugSubstitutionVisits = 0;
      // Before the bound the two arms visited 524,292 nodes: the expected type
      // was lifted and copied once per arm.
      checkType(ctx, match, expected);
      expect(debugSubstitutionVisits, lessThan(5000));
    });
  });

  group('equivalence with the eager substitution', () {
    const targetLevel = 2;
    const target = VNeutral(NVar(targetLevel), <Value>[]);
    const replacement = zero;

    Map<String, Value> values() => <String, Value>{
      'a lambda reading the target': reader(target),
      'a lambda ignoring the target': VLam(
        const VType(LConst(0)),
        TermClosure(const TBound(0), Env(const <Value>[], globals)),
      ),
      'a lambda holding an unread target': VLam(
        const VType(LConst(0)),
        TermClosure(const TBound(0), Env([target], globals)),
      ),
      'nested lambdas reading the target': VLam(
        const VType(LConst(0)),
        TermClosure(const TBound(1), Env([reader(target)], globals)),
      ),
      'a match with arm environments': VMatch(
        target,
        [
          VMatchArm(
            'zero',
            0,
            const TBound(0),
            Env([target, const VNeutral(NVar(0), <Value>[])], globals),
          ),
          VMatchArm(
            'succ',
            1,
            const TBound(1),
            Env([const VNeutral(NVar(1), <Value>[])], globals),
          ),
        ],
        level: 3,
        spine: [target],
      ),
      'a constructor': VConstr(dataId, 'succ', [target, shared(2, target)]),
      'a data type': const VData(eqId, [target, target]),
      'a value with a shared target-free part': VNeutral(
        const NTop('probe/shared'),
        [reader(const VProp()), shared(3, target)],
      ),
    };

    final names = <String>[
      'a lambda reading the target',
      'a lambda ignoring the target',
      'a lambda holding an unread target',
      'nested lambdas reading the target',
      'a match with arm environments',
      'a constructor',
      'a data type',
      'a value with a shared target-free part',
    ];
    for (final name in names) {
      test(name, () {
        final value = values()[name]!;
        final ctx = ctxAt(4);
        final optimized = debugSubstituteAt(
          value,
          targetLevel,
          replacement,
          targetLevel + 1,
        );
        final eager = _eagerSubstitute(
          value,
          targetLevel,
          replacement,
          targetLevel + 1,
        );
        expect(conv(ctx, optimized, eager), isTrue);
        expect(conv(ctx, eager, optimized), isTrue);
      });
    }
  });
}

/// The substitution without the binder bound, copied from the checker before
/// the bound was added. The equivalence tests compare against this.
Value _eagerSubstitute(
  Value value,
  int targetLevel,
  Value replacement,
  int level,
) {
  switch (value) {
    case VType() || VProp() || VSProp() || VUnknown() || VProofType():
      return value;
    case VNeutral(:final head, :final args):
      final newArgs = [
        for (final arg in args)
          _eagerSubstitute(arg, targetLevel, replacement, level),
      ];
      if (head is NVar && head.level == targetLevel) {
        var result = replacement;
        for (final arg in newArgs) {
          result = apply(result, arg);
        }
        return result;
      }
      if (head is NProj) {
        return VNeutral(
          NProj(
            _eagerSubstitute(head.expr, targetLevel, replacement, level),
            head.field,
          ),
          newArgs,
        );
      }
      if (head is NQuotLift) {
        return VNeutral(
          NQuotLift(
            _eagerSubstitute(head.fn, targetLevel, replacement, level),
            _eagerSubstitute(head.proof, targetLevel, replacement, level),
          ),
          newArgs,
        );
      }
      if (head is NQuotInd) {
        return VNeutral(
          NQuotInd(
            _eagerSubstitute(head.motive, targetLevel, replacement, level),
            _eagerSubstitute(head.proof, targetLevel, replacement, level),
          ),
          newArgs,
        );
      }
      return VNeutral(head, newArgs);
    case VData(:final name, :final args):
      return VData(name, [
        for (final arg in args)
          _eagerSubstitute(arg, targetLevel, replacement, level),
      ]);
    case VConstr(:final dataName, :final ctorName, :final args):
      return VConstr(dataName, ctorName, [
        for (final arg in args)
          _eagerSubstitute(arg, targetLevel, replacement, level),
      ]);
    case VProof(:final type, :final term, :final env):
      return VProof(
        _eagerSubstitute(type, targetLevel, replacement, level),
        term,
        Env([
          for (final value in env.locals)
            _eagerSubstitute(value, targetLevel, replacement, level),
        ], env.globals),
      );
    case VFun(:final def, :final spine):
      return VFun(def, [
        for (final arg in spine)
          _eagerSubstitute(arg, targetLevel, replacement, level),
      ]);
    case VMatch(
      :final scrutinee,
      :final cases,
      :final spine,
      level: final matchLevel,
    ):
      return VMatch(
        _eagerSubstitute(scrutinee, targetLevel, replacement, level),
        [
          for (final arm in cases)
            VMatchArm(
              arm.ctorName,
              arm.nBinders,
              arm.body,
              Env([
                for (final local in arm.env.locals)
                  _eagerSubstitute(local, targetLevel, replacement, level),
              ], arm.env.globals),
            ),
        ],
        level: matchLevel,
        spine: [
          for (final arg in spine)
            _eagerSubstitute(arg, targetLevel, replacement, level),
        ],
      );
    case VLam(:final domain, :final body, :final implicit):
      final fresh = VNeutral(NVar(level), const <Value>[]);
      final opened = _eagerSubstitute(
        body.apply(fresh),
        targetLevel,
        replacement,
        level + 1,
      );
      return VLam(
        _eagerSubstitute(domain, targetLevel, replacement, level),
        FnClosure((arg) => _eagerSubstitute(opened, level, arg, level)),
        implicit: implicit,
      );
    case VPi(:final domain, :final codomain, :final implicit):
      final fresh = VNeutral(NVar(level), const <Value>[]);
      final opened = _eagerSubstitute(
        codomain.apply(fresh),
        targetLevel,
        replacement,
        level + 1,
      );
      return VPi(
        _eagerSubstitute(domain, targetLevel, replacement, level),
        FnClosure((arg) => _eagerSubstitute(opened, level, arg, level)),
        implicit: implicit,
      );
    case VQuot(:final carrier, :final relation, :final sort):
      return VQuot(
        _eagerSubstitute(carrier, targetLevel, replacement, level),
        _eagerSubstitute(relation, targetLevel, replacement, level),
        _eagerSubstitute(sort, targetLevel, replacement, level),
      );
    case VQuotMk(:final arg, :final sort):
      return VQuotMk(
        _eagerSubstitute(arg, targetLevel, replacement, level),
        _eagerSubstitute(sort, targetLevel, replacement, level),
      );
    case VQuotLift(:final fn, :final proof):
      return VQuotLift(
        _eagerSubstitute(fn, targetLevel, replacement, level),
        _eagerSubstitute(proof, targetLevel, replacement, level),
      );
    case VQuotSound(:final lhs, :final rhs, :final proof):
      return VQuotSound(
        _eagerSubstitute(lhs, targetLevel, replacement, level),
        _eagerSubstitute(rhs, targetLevel, replacement, level),
        _eagerSubstitute(proof, targetLevel, replacement, level),
      );
    case VQuotInd(:final motive, :final proof):
      return VQuotInd(
        _eagerSubstitute(motive, targetLevel, replacement, level),
        _eagerSubstitute(proof, targetLevel, replacement, level),
      );
  }
}
