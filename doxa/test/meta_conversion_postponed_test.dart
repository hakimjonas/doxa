/// Conversion components after a postponed sub-comparison must still run.
library;

import 'package:doxa/src/ctx.dart';
import 'package:doxa/src/env.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/meta.dart';
import 'package:doxa/src/registry.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:test/test.dart';

({MetaContext metas, Value metaApp, Value x0}) _postponedDomainFixture() {
  final metas = MetaContext();
  final base = CNil.withRegistries(
    dataDecls: const <DataDecl>[],
    topBindings: const <String, TopBindingEntry>{},
    metas: metas,
  );
  final ctx1 = base.extend(const VType(LLevel(0)));
  final k = metas.freshTermMeta(const VType(LLevel(0)), ctx1);
  final mType = eval(
    const TPi(TType(LLevel(0)), TType(LLevel(0))),
    const ENil(),
  );
  final m = metas.freshTermMeta(mType, const CNil());
  return (
    metas: metas,
    metaApp: VNeutral(NApp(NMeta(m), VNeutral(NMeta(k)))),
    x0: const VNeutral(NVar(0)),
  );
}

VMatch _match({
  required Value scrutinee,
  required Value? motive,
  required Term armBody,
}) => VMatch(scrutinee, motive, <VMatchCase>[
  VMatchCase('c', 0, armBody, const <String?>[null]),
], const ENil().extend(const VNeutral(NVar(0))));

void main() {
  group('Postponed conversions keep later comparisons', () {
    test('Pi conversion compares codomains after a postponed domain', () {
      final f = _postponedDomainFixture();
      final got = VPi(f.metaApp, const Closure(ENil(), TType(LLevel(0))));
      final expected = VPi(f.x0, const Closure(ENil(), TType(LLevel(1))));
      final r = conv(1, got, expected, metas: f.metas);
      expect(r, isA<ConvMismatch>());
    });

    test('Pi subtype compares codomains after a postponed domain', () {
      final f = _postponedDomainFixture();
      final got = VPi(f.metaApp, const Closure(ENil(), TType(LLevel(1))));
      final expected = VPi(f.x0, const Closure(ENil(), TType(LLevel(0))));
      final r = subtype(1, got, expected, metas: f.metas);
      expect(r, isA<ConvMismatch>());
    });

    test('Pi conversion with matching codomains stays postponed', () {
      final f = _postponedDomainFixture();
      final got = VPi(f.metaApp, const Closure(ENil(), TType(LLevel(0))));
      final expected = VPi(f.x0, const Closure(ENil(), TType(LLevel(0))));
      final r = conv(1, got, expected, metas: f.metas);
      expect(r, isA<ConvPostponed>());
      expect(f.metas.constraints, hasLength(1));
    });
  });

  group('Postponed match arms keep motive and scrutinee checks', () {
    test('a postponed arm does not skip a mismatching motive', () {
      final metas = MetaContext();
      final base = CNil.withRegistries(
        dataDecls: const <DataDecl>[],
        topBindings: const <String, TopBindingEntry>{},
        metas: metas,
      );
      final ctx1 = base.extend(const VType(LLevel(0)));
      final k = metas.freshTermMeta(const VType(LLevel(0)), ctx1);
      final mType = eval(
        const TPi(TType(LLevel(0)), TType(LLevel(0))),
        const ENil(),
      );
      final m = metas.freshTermMeta(mType, const CNil());
      final got = _match(
        scrutinee: const VNeutral(NVar(0)),
        motive: const VType(LLevel(0)),
        armBody: TApp(TMeta(m), TMeta(k)),
      );
      final expected = _match(
        scrutinee: const VNeutral(NVar(0)),
        motive: const VType(LLevel(1)),
        armBody: const TBound(0),
      );
      final r = conv(1, got, expected, metas: metas);
      expect(r, isA<ConvMismatch>());
    });

    test('a postponed arm does not skip a mismatching scrutinee', () {
      final metas = MetaContext();
      final base = CNil.withRegistries(
        dataDecls: const <DataDecl>[],
        topBindings: const <String, TopBindingEntry>{},
        metas: metas,
      );
      final ctx1 = base.extend(const VType(LLevel(0)));
      final k = metas.freshTermMeta(const VType(LLevel(0)), ctx1);
      final mType = eval(
        const TPi(TType(LLevel(0)), TType(LLevel(0))),
        const ENil(),
      );
      final m = metas.freshTermMeta(mType, const CNil());
      final got = _match(
        scrutinee: const VNeutral(NVar(0)),
        motive: null,
        armBody: TApp(TMeta(m), TMeta(k)),
      );
      final expected = _match(
        scrutinee: const VNeutral(NVar(1)),
        motive: null,
        armBody: const TBound(0),
      );
      final r = conv(1, got, expected, metas: metas);
      expect(r, isA<ConvMismatch>());
    });

    test('a postponed arm with matching motive/scrutinee stays postponed', () {
      final metas = MetaContext();
      final base = CNil.withRegistries(
        dataDecls: const <DataDecl>[],
        topBindings: const <String, TopBindingEntry>{},
        metas: metas,
      );
      final ctx1 = base.extend(const VType(LLevel(0)));
      final k = metas.freshTermMeta(const VType(LLevel(0)), ctx1);
      final mType = eval(
        const TPi(TType(LLevel(0)), TType(LLevel(0))),
        const ENil(),
      );
      final m = metas.freshTermMeta(mType, const CNil());
      final got = _match(
        scrutinee: const VNeutral(NVar(0)),
        motive: null,
        armBody: TApp(TMeta(m), TMeta(k)),
      );
      final expected = _match(
        scrutinee: const VNeutral(NVar(0)),
        motive: null,
        armBody: const TBound(0),
      );
      final r = conv(1, got, expected, metas: metas);
      expect(r, isA<ConvPostponed>());
      expect(metas.constraints, hasLength(1));
    });
  });
}
