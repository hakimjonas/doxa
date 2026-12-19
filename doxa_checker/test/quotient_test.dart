/// Quotient decoding, evaluation, conversion, and typing in the independent
/// checker.
library;

import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/artifact.dart' show canonicalJson, decodeTerm;
import 'package:doxa_checker/src/checker.dart'
    show Ctx, checkType, conv, inferType;
import 'package:doxa_checker/src/env.dart';
import 'package:doxa_checker/src/term.dart';
import 'package:doxa_checker/src/value.dart';
import 'package:test/test.dart';

const _natId = 'test/Nat';
const _propId = 'test/P';
const _spropId = 'test/SP';
const _eqId = 'doxa_stdlib/stdlib/prelude/Eq';

DataDecl _dataDecl(
  String name,
  Term sort,
  List<CtorDecl> ctors, {
  List<TelescopeEntry> params = const <TelescopeEntry>[],
  int levelParamCount = 0,
}) {
  final id = 'test/$name';
  return DataDecl(
    id: id,
    module: 'test',
    params: params,
    indices: const <TelescopeEntry>[],
    sort: sort,
    ctors: ctors,
    paramsCovariant: [for (final _ in params) false],
    fieldNames: const <String>[],
    levelParamCount: levelParamCount,
  );
}

CtorDecl _ctor(
  String dataName,
  String name,
  Term type,
  List<TelescopeEntry> args,
) => CtorDecl(
  dataName: dataName,
  name: name,
  args: args,
  resultIndices: const <Term>[],
  resultParams: const <Term>[],
  type: type,
);

Globals _globals() {
  const nat = TData(_natId, <Term>[]);
  const prop = TData(_propId, <Term>[]);
  const sprop = TData(_spropId, <Term>[]);
  final natDecl = _dataDecl('Nat', const TType(LConst(0)), [
    _ctor(_natId, 'zero', nat, const <TelescopeEntry>[]),
    _ctor(
      _natId,
      'succ',
      const TPi(TData(_natId, <Term>[]), TData(_natId, <Term>[])),
      const <TelescopeEntry>[TelescopeEntry('n', TData(_natId, <Term>[]))],
    ),
  ]);
  final propDecl = _dataDecl('P', const TProp(), [
    _ctor(_propId, 'p', prop, const <TelescopeEntry>[]),
  ]);
  final spropDecl = _dataDecl('SP', const TSProp(), [
    _ctor(_spropId, 'sp', sprop, const <TelescopeEntry>[]),
  ]);
  const eq = DataDecl(
    id: _eqId,
    module: 'doxa_stdlib/stdlib/prelude',
    params: <TelescopeEntry>[TelescopeEntry('A', TType(LVar(0)))],
    indices: <TelescopeEntry>[],
    sort: TProp(),
    ctors: <CtorDecl>[],
    paramsCovariant: <bool>[true],
    fieldNames: <String>[],
    levelParamCount: 1,
  );
  final data = {
    natDecl.id: natDecl,
    propDecl.id: propDecl,
    spropDecl.id: spropDecl,
    eq.id: eq,
  };
  return Globals(
    defs: const <String, TopDef>{},
    data: data,
    ctors: {
      for (final d in data.values) d.id: {for (final c in d.ctors) c.name: c},
    },
    groups: const <String, Group>{},
  );
}

final Globals _g = _globals();
final Env _emptyEnv = Env(const <Value>[], _g);

const Term _natT = TData(_natId, <Term>[]);
const Term _propT = TData(_propId, <Term>[]);
const Term _spropT = TData(_spropId, <Term>[]);
const Term _zero = TConstr(_natId, 'zero', <Term>[]);
const Term _succZero = TConstr(_natId, 'succ', <Term>[_zero]);
const Term _p = TConstr(_propId, 'p', <Term>[]);
const Term _sp = TConstr(_spropId, 'sp', <Term>[]);

const Term _relNat = TLam(_natT, TLam(_natT, _propT));
const Term _quotNat = TQuot(_natT, _relNat, TType(LConst(0)));

Value _eval(Term term) => eval(term, _emptyEnv);

Ctx _ctx({
  List<Value> types = const <Value>[],
  List<Value> locals = const <Value>[],
}) => Ctx(types, locals, _g);

String? _checkKind(Term term, Value expected, {Ctx? ctx}) {
  try {
    checkType(ctx ?? _ctx(), term, expected);
    return null;
  } on CheckerError catch (error) {
    return error.kind;
  }
}

String? _inferKind(Term term, {Ctx? ctx}) {
  try {
    inferType(ctx ?? _ctx(), term);
    return null;
  } on CheckerError catch (error) {
    return error.kind;
  }
}

const VData _natV = VData(_natId, <Value>[]);
const VData _propV = VData(_propId, <Value>[]);
const VData _spropV = VData(_spropId, <Value>[]);
const VConstr _zeroV = VConstr(_natId, 'zero', <Value>[]);
const VConstr _succZeroV = VConstr(_natId, 'succ', <Value>[_zeroV]);
const VConstr _pV = VConstr(_propId, 'p', <Value>[]);
const VConstr _spV = VConstr(_spropId, 'sp', <Value>[]);

VQuot _quotValue({Value? carrier, Value? relation, Value? sort}) => VQuot(
  carrier ?? _natV,
  relation ??
      VLam(_natV, FnClosure((_) => VLam(_natV, FnClosure((_) => _propV)))),
  sort ?? const VType(LConst(0)),
);

VData _eqValue(Value carrier, Value lhs, Value rhs, {Level? level}) =>
    VData(_eqId, [carrier, lhs, rhs], levels: [level ?? const LConst(0)]);

void main() {
  group('decoding', () {
    test('inline quotient terms decode', () {
      expect(
        decodeTerm({
          'tag': 'quot',
          'carrier': {'tag': 'data', 'id': _natId, 'args': <Object?>[]},
          'relation': {'tag': 'bound', 'index': 0},
          'sort': {'tag': 'prop'},
        }),
        const TQuot(TData(_natId, <Term>[]), TBound(0), TProp()),
      );
      expect(
        decodeTerm({
          'tag': 'quotMk',
          'arg': {'tag': 'bound', 'index': 0},
          'sort': {'tag': 'sprop'},
        }),
        const TQuotMk(TBound(0), TSProp()),
      );
      expect(
        decodeTerm({
          'tag': 'quotLift',
          'fn': {'tag': 'bound', 'index': 0},
          'proof': {'tag': 'bound', 'index': 1},
        }),
        const TQuotLift(TBound(0), TBound(1)),
      );
      expect(
        decodeTerm({
          'tag': 'quotSound',
          'lhs': {'tag': 'bound', 'index': 0},
          'rhs': {'tag': 'bound', 'index': 1},
          'proof': {'tag': 'bound', 'index': 2},
        }),
        const TQuotSound(TBound(0), TBound(1), TBound(2)),
      );
      expect(
        decodeTerm({
          'tag': 'quotInd',
          'motive': {'tag': 'bound', 'index': 0},
          'proof': {'tag': 'bound', 'index': 1},
        }),
        const TQuotInd(TBound(0), TBound(1)),
      );
    });

    test(
      'the positive fixture carries compact tags 12, 13, 14, 15, and 18',
      () {
        final decoded =
            jsonDecode(
                  File(
                    'test/fixtures/quotient_pair.export.json',
                  ).readAsStringSync(),
                )
                as Map<String, Object?>;
        final core = decoded['core']! as Map<String, Object?>;
        final subterms =
            (core['subterms']! as List<Object?>).cast<List<Object?>>();
        final tags = {for (final node in subterms) node.first};
        expect(tags, containsAll(<int>[12, 13, 14, 15, 18]));
      },
    );

    test('a malformed quotInd subterm node is rejected', () {
      final decoded =
          jsonDecode(
                File(
                  'test/fixtures/quotient_pair.export.json',
                ).readAsStringSync(),
              )
              as Map<String, Object?>;
      final core = decoded['core']! as Map<String, Object?>;
      final subterms =
          (core['subterms']! as List<Object?>).cast<List<Object?>>();
      final index = subterms.indexWhere((node) => node.first == 18);
      expect(index >= 0, isTrue);
      final node = subterms[index];
      subterms[index] = [18, node[1]];
      final manifest = decoded['manifest']! as Map<String, Object?>;
      manifest['coreSha256'] =
          sha256.convert(utf8.encode(canonicalJson(core))).toString();
      final dir = Directory.systemTemp.createTempSync('doxa-quot-bad-');
      addTearDown(() => dir.deleteSync(recursive: true));
      final path = '${dir.path}/artifact.json';
      File(path).writeAsStringSync(jsonEncode(decoded));
      expect(
        () => loadArtifact(path),
        throwsA(
          isA<CheckerError>().having(
            (error) => error.kind,
            'kind',
            'MalformedSubterm',
          ),
        ),
      );
    });
  });

  group('evaluation, application, and quotation', () {
    test('quote round-trips all five quotient term forms', () {
      final terms = <Term>[
        _quotNat,
        const TQuotMk(_zero, TType(LConst(0))),
        const TQuotLift(
          TLam(_natT, _zero),
          TLam(_natT, TLam(_natT, TLam(_propT, _p))),
        ),
        const TQuotSound(_zero, _succZero, _p),
        const TQuotInd(TLam(_quotNat, _propT), TLam(_natT, _p)),
      ];
      for (final term in terms) {
        final value = _eval(term);
        expect(quote(value, 0), term, reason: '$term');
      }
    });

    test('a stuck lift quotes back to lift f h q', () {
      const lift = TQuotLift(
        TLam(_natT, _zero),
        TLam(_natT, TLam(_natT, TLam(_propT, _p))),
      );
      final value = apply(_eval(lift), const VNeutral(NVar(0), <Value>[]));
      expect(value, isA<VNeutral>());
      final neutral = value as VNeutral;
      expect(neutral.head, isA<NQuotLift>());
      expect(quote(value, 1), const TApp(lift, TBound(0)));
    });

    test('a stuck Quot.ind quotes back to Quot.ind P h q', () {
      const ind = TQuotInd(TLam(_quotNat, _propT), TLam(_natT, _p));
      final value = apply(_eval(ind), const VNeutral(NVar(0), <Value>[]));
      expect(value, isA<VNeutral>());
      final neutral = value as VNeutral;
      expect(neutral.head, isA<NQuotInd>());
      expect(quote(value, 1), const TApp(ind, TBound(0)));
    });

    test('lift computes on a quotient injection', () {
      final fn = VLam(
        _natV,
        FnClosure((x) => VConstr(_natId, 'succ', <Value>[x])),
      );
      final lift = VQuotLift(fn, _pV);
      final result = apply(lift, const VQuotMk(_zeroV, VType(LConst(0))));
      expect(result, isA<VConstr>());
      final constr = result as VConstr;
      expect(constr.ctorName, 'succ');
      expect(constr.args.single, _zeroV);
    });

    test('Quot.ind computes on a quotient injection', () {
      final proof = VLam(_natV, FnClosure((_) => _pV));
      final ind = VQuotInd(_pV, proof);
      final result = apply(ind, const VQuotMk(_zeroV, VType(LConst(0))));
      expect(result, isA<VConstr>());
      expect((result as VConstr).ctorName, 'p');
    });

    test('VQuot, VQuotMk, and VQuotSound are not functions', () {
      for (final value in <Value>[
        _quotValue(),
        const VQuotMk(_zeroV, VType(LConst(0))),
        const VQuotSound(_zeroV, _succZeroV, _pV),
      ]) {
        expect(
          () => apply(value, _zeroV),
          throwsA(
            isA<CheckerError>().having(
              (error) => error.kind,
              'kind',
              'NotAFunction',
            ),
          ),
        );
      }
    });
  });

  group('conversion', () {
    final ctx = _ctx();

    test('VQuot compares carrier, relation, and sort', () {
      final q = _quotValue();
      expect(conv(ctx, q, _quotValue()), isTrue);
      expect(conv(ctx, q, _quotValue(carrier: _propV)), isFalse);
      final otherRel = VLam(
        _natV,
        FnClosure((_) => VLam(_natV, FnClosure((_) => const VProp()))),
      );
      expect(conv(ctx, q, _quotValue(relation: otherRel)), isFalse);
      expect(conv(ctx, q, _quotValue(sort: const VType(LConst(1)))), isFalse);
    });

    test('VQuotMk at Type compares levels and arguments', () {
      const a = VQuotMk(_zeroV, VType(LConst(0)));
      expect(conv(ctx, a, const VQuotMk(_zeroV, VType(LConst(0)))), isTrue);
      expect(
        conv(ctx, a, const VQuotMk(_succZeroV, VType(LConst(0)))),
        isFalse,
      );
      expect(conv(ctx, a, const VQuotMk(_zeroV, VType(LConst(1)))), isFalse);
    });

    test(
      'VQuotMk at Prop and SProp uses irrelevance; mixed sorts mismatch',
      () {
        const propA = VQuotMk(_zeroV, VProp());
        const propB = VQuotMk(_succZeroV, VProp());
        const spropA = VQuotMk(_zeroV, VSProp());
        const spropB = VQuotMk(_succZeroV, VSProp());
        expect(conv(ctx, propA, propB), isTrue);
        expect(conv(ctx, spropA, spropB), isTrue);
        expect(conv(ctx, propA, spropA), isFalse);
        expect(
          conv(ctx, propA, const VQuotMk(_zeroV, VType(LConst(0)))),
          isFalse,
        );
      },
    );

    test('VQuotLift compares functions and ignores the proof', () {
      final fn = VLam(_natV, FnClosure((_) => _zeroV));
      final other = VLam(_natV, FnClosure((_) => _succZeroV));
      expect(
        conv(
          ctx,
          VQuotLift(fn, _pV),
          VQuotLift(fn, const VConstr(_propId, 'p', <Value>[])),
        ),
        isTrue,
      );
      expect(conv(ctx, VQuotLift(fn, _pV), VQuotLift(other, _pV)), isFalse);
    });

    test('VQuotInd compares motives and ignores the proof', () {
      final motive = VLam(_quotValue(), FnClosure((_) => _propV));
      final other = VLam(_quotValue(), FnClosure((_) => _spropV));
      expect(conv(ctx, VQuotInd(motive, _pV), VQuotInd(motive, _pV)), isTrue);
      expect(conv(ctx, VQuotInd(motive, _pV), VQuotInd(other, _pV)), isFalse);
    });

    test('VQuotSound conversion is proof irrelevance', () {
      const soundA = VQuotSound(_zeroV, _succZeroV, _pV);
      const soundB = VQuotSound(_succZeroV, _succZeroV, _pV);
      expect(conv(ctx, soundA, soundB), isTrue);
      // A Quot.sound proof converts with another proof of a Prop-sorted
      // equality.
      const eqProof = VConstr(_eqId, 'refl', <Value>[]);
      expect(conv(ctx, soundA, eqProof), isTrue);
    });

    test('proof irrelevance for quotient injections leaves Type distinct', () {
      expect(
        conv(
          ctx,
          const VQuotMk(_zeroV, VProp()),
          const VQuotMk(_succZeroV, VProp()),
        ),
        isTrue,
      );
      expect(
        conv(
          ctx,
          const VQuotMk(_zeroV, VSProp()),
          const VQuotMk(_succZeroV, VSProp()),
        ),
        isTrue,
      );
      expect(
        conv(
          ctx,
          const VQuotMk(_zeroV, VType(LConst(0))),
          const VQuotMk(_succZeroV, VType(LConst(0))),
        ),
        isFalse,
      );
    });
  });

  group('typing', () {
    final typeLevel = _quotValue();
    final proofPiType = VPi(_natV, FnClosure((_) => _propV));
    final eqType = _eqValue(_natV, _zeroV, _zeroV);

    test(
      'TQuot inference returns the carrier sort for Type, Prop, and SProp',
      () {
        final ctx = _ctx();
        final typeSort = inferType(ctx, _quotNat);
        expect(typeSort, isA<VType>());
        expect(levelEq((typeSort as VType).level, const LConst(0)), isTrue);
        const propQuot = TQuot(
          _propT,
          TLam(_propT, TLam(_propT, _propT)),
          TProp(),
        );
        expect(inferType(ctx, propQuot), isA<VProp>());
        const spropQuot = TQuot(
          _spropT,
          TLam(_spropT, TLam(_spropT, _propT)),
          TSProp(),
        );
        expect(inferType(ctx, spropQuot), isA<VSProp>());
      },
    );

    test(
      'TQuot rejects a non-type carrier, wrong stored sort, and non-relation',
      () {
        expect(
          _inferKind(const TQuot(_zero, _relNat, TType(LConst(0)))),
          'NotAType',
        );
        expect(
          _inferKind(const TQuot(_natT, _relNat, TProp())),
          'TypeMismatch',
        );
        const badRel = TLam(_natT, TLam(_natT, _natT));
        expect(
          _inferKind(const TQuot(_natT, badRel, TType(LConst(0)))),
          'TypeMismatch',
        );
      },
    );

    test('TQuotMk checks against a quotient type', () {
      final ctx = _ctx();
      expect(
        _checkKind(const TQuotMk(_zero, TType(LConst(0))), typeLevel, ctx: ctx),
        isNull,
      );
      expect(
        _checkKind(const TQuotMk(_zero, TType(LConst(0))), _natV, ctx: ctx),
        'NotAQuotient',
      );
      expect(
        _checkKind(const TQuotMk(_zero, TProp()), typeLevel, ctx: ctx),
        'TypeMismatch',
      );
      final propQuot = VQuot(
        _propV,
        VLam(_propV, FnClosure((_) => VLam(_propV, FnClosure((_) => _propV)))),
        const VProp(),
      );
      expect(
        _checkKind(const TQuotMk(_zero, TProp()), propQuot, ctx: ctx),
        'TypeMismatch',
      );
    });

    test('TQuotLift checks and computes', () {
      final ctx = _ctx(
        types: [eqType],
        locals: [const VNeutral(NVar(0), <Value>[])],
      );
      final expected = VPi(typeLevel, TermClosure(_natT, _emptyEnv));
      const lift = TQuotLift(
        TLam(_natT, _zero),
        TLam(_natT, TLam(_natT, TLam(_propT, TBound(3)))),
      );
      expect(_checkKind(lift, expected, ctx: ctx), isNull);
      // The lift value computes on an injection.
      final value = eval(lift, Env([eqType], _g));
      final result = apply(value, const VQuotMk(_zeroV, VType(LConst(0))));
      expect(result, isA<VConstr>());
      expect((result as VConstr).ctorName, 'zero');
    });

    test(
      'TQuotLift rejects malformed expected shapes and dependent results',
      () {
        final ctx = _ctx(
          types: [eqType],
          locals: [const VNeutral(NVar(0), <Value>[])],
        );
        const lift = TQuotLift(
          TLam(_natT, _zero),
          TLam(_natT, TLam(_natT, TLam(_propT, TBound(3)))),
        );
        expect(_checkKind(lift, _natV, ctx: ctx), 'NotAFunction');
        expect(
          _checkKind(lift, VPi(_natV, TermClosure(_natT, _emptyEnv)), ctx: ctx),
          'NotAQuotient',
        );
        expect(
          _checkKind(
            lift,
            VPi(typeLevel, TermClosure(const TBound(0), _emptyEnv)),
            ctx: ctx,
          ),
          'QuotLiftNeedsConstantResult',
        );
        expect(
          _checkKind(
            lift,
            VPi(typeLevel, TermClosure(_propT, _emptyEnv)),
            ctx: ctx,
          ),
          'QuotLiftNeedsTypeResult',
        );
        expect(
          _checkKind(
            lift,
            VPi(typeLevel, TermClosure(_spropT, _emptyEnv)),
            ctx: ctx,
          ),
          'QuotLiftNeedsTypeResult',
        );
      },
    );

    test(
      'TQuotLift rejects a function or compatibility proof with the wrong type',
      () {
        final ctx = _ctx(
          types: [eqType],
          locals: [const VNeutral(NVar(0), <Value>[])],
        );
        final expected = VPi(typeLevel, TermClosure(_natT, _emptyEnv));
        expect(
          _checkKind(
            const TQuotLift(_zero, TConstr(_propId, 'p', <Term>[])),
            expected,
            ctx: ctx,
          ),
          isNotNull,
        );
        expect(
          _checkKind(
            const TQuotLift(TLam(_natT, _zero), _zero),
            expected,
            ctx: ctx,
          ),
          'QuotFnNotRespectingRelation',
        );
      },
    );

    test('TQuotSound checks an equality of injections', () {
      final ctx = _ctx(
        types: [_propV],
        locals: [const VNeutral(NVar(0), <Value>[])],
      );
      final expected = _eqValue(
        typeLevel,
        const VQuotMk(_zeroV, VType(LConst(0))),
        const VQuotMk(_succZeroV, VType(LConst(0))),
      );
      expect(
        _checkKind(const TQuotSound(_zero, _succZero, _p), expected, ctx: ctx),
        isNull,
      );
    });

    test('TQuotSound rejects malformed expected shapes', () {
      final ctx = _ctx(
        types: [_propV],
        locals: [const VNeutral(NVar(0), <Value>[])],
      );
      final q = _quotValue();
      const sound = TQuotSound(_zero, _succZero, _p);
      final badExpected = <Value>[
        _natV,
        VData(
          _eqId,
          [q, const VQuotMk(_zeroV, VType(LConst(0)))],
          levels: [const LConst(0)],
        ),
        VData(_eqId, [
          q,
          const VQuotMk(_zeroV, VType(LConst(0))),
          const VQuotMk(_succZeroV, VType(LConst(0))),
        ], levels: const <Level>[]),
        VData(
          _eqId,
          [
            q,
            const VQuotMk(_zeroV, VType(LConst(0))),
            const VQuotMk(_succZeroV, VType(LConst(0))),
          ],
          levels: [const LConst(1)],
        ),
        const VData(
          _eqId,
          [
            _natV,
            VQuotMk(_zeroV, VType(LConst(0))),
            VQuotMk(_succZeroV, VType(LConst(0))),
          ],
          levels: [LConst(0)],
        ),
        VData(
          _eqId,
          [q, _zeroV, const VQuotMk(_succZeroV, VType(LConst(0)))],
          levels: [const LConst(0)],
        ),
        VData(
          _eqId,
          [
            q,
            const VQuotMk(_zeroV, VProp()),
            const VQuotMk(_succZeroV, VProp()),
          ],
          levels: [const LConst(0)],
        ),
        _eqValue(
          VQuot(_natV, _eval(_relNat), const VProp()),
          const VQuotMk(_zeroV, VProp()),
          const VQuotMk(_succZeroV, VProp()),
        ),
      ];
      for (final expected in badExpected) {
        expect(
          _checkKind(sound, expected, ctx: ctx),
          'QuotSoundNeedsInjection',
          reason: '$expected',
        );
      }
    });

    test(
      'TQuotSound rejects stored elements and a witness of the wrong type',
      () {
        final ctx = _ctx(
          types: [_propV],
          locals: [const VNeutral(NVar(0), <Value>[])],
        );
        final expected = _eqValue(
          typeLevel,
          const VQuotMk(_zeroV, VType(LConst(0))),
          const VQuotMk(_succZeroV, VType(LConst(0))),
        );
        expect(
          _checkKind(
            const TQuotSound(_succZero, _succZero, _p),
            expected,
            ctx: ctx,
          ),
          'TypeMismatch',
        );
        expect(
          _checkKind(const TQuotSound(_zero, _zero, _p), expected, ctx: ctx),
          'TypeMismatch',
        );
        final wrongCtx = _ctx(types: [_spropV], locals: [_spV]);
        expect(
          _checkKind(
            const TQuotSound(_zero, _succZero, _sp),
            expected,
            ctx: wrongCtx,
          ),
          'TypeMismatch',
        );
      },
    );

    test('TQuotInd checks a propositional family and computes', () {
      final proofFn = VLam(_natV, FnClosure((_) => _pV));
      final ctx = _ctx(types: [proofPiType], locals: [proofFn]);
      final expected = VPi(typeLevel, TermClosure(_propT, _emptyEnv));
      const ind = TQuotInd(TLam(_quotNat, _propT), TBound(0));
      expect(_checkKind(ind, expected, ctx: ctx), isNull);
      final value = eval(ind, Env([proofFn], _g));
      final result = apply(value, const VQuotMk(_zeroV, VType(LConst(0))));
      expect(result, isA<VConstr>());
      expect((result as VConstr).ctorName, 'p');
    });

    test('TQuotInd rejects malformed expected shapes and non-Prop results', () {
      final ctx = _ctx(
        types: [proofPiType],
        locals: [const VNeutral(NVar(0), <Value>[])],
      );
      const ind = TQuotInd(TLam(_quotNat, _propT), TBound(0));
      expect(_checkKind(ind, _natV, ctx: ctx), 'NotAFunction');
      expect(
        _checkKind(ind, VPi(_natV, TermClosure(_propT, _emptyEnv)), ctx: ctx),
        'NotAQuotient',
      );
      expect(
        _checkKind(
          ind,
          VPi(typeLevel, TermClosure(_natT, _emptyEnv)),
          ctx: ctx,
        ),
        'QuotIndNeedsPropResult',
      );
      expect(
        _checkKind(
          ind,
          VPi(typeLevel, TermClosure(_spropT, _emptyEnv)),
          ctx: ctx,
        ),
        'QuotIndNeedsPropResult',
      );
    });

    test('TQuotInd rejects a wrong motive and a wrong proof', () {
      final ctx = _ctx(
        types: [proofPiType],
        locals: [const VNeutral(NVar(0), <Value>[])],
      );
      final expected = VPi(typeLevel, TermClosure(_propT, _emptyEnv));
      expect(
        _checkKind(
          const TQuotInd(TLam(_quotNat, _spropT), TBound(0)),
          expected,
          ctx: ctx,
        ),
        'TypeMismatch',
      );
      final badProofCtx = _ctx(types: [_propV], locals: [_pV]);
      expect(
        _checkKind(
          const TQuotInd(TLam(_quotNat, _propT), TBound(0)),
          expected,
          ctx: badProofCtx,
        ),
        'TypeMismatch',
      );
    });

    test('quotient check-mode forms reject inference mode', () {
      final ctx = _ctx();
      expect(
        _inferKind(const TQuotMk(_zero, TType(LConst(0))), ctx: ctx),
        'QuotMkInInferMode',
      );
      expect(
        _inferKind(
          const TQuotLift(
            TLam(_natT, _zero),
            TLam(_natT, TLam(_natT, TLam(_propT, _p))),
          ),
          ctx: ctx,
        ),
        'QuotLiftInInferMode',
      );
      expect(
        _inferKind(const TQuotSound(_zero, _succZero, _p), ctx: ctx),
        'QuotSoundInInferMode',
      );
      expect(
        _inferKind(
          const TQuotInd(TLam(_quotNat, _propT), TLam(_natT, _p)),
          ctx: ctx,
        ),
        'QuotIndInInferMode',
      );
    });
  });

  group('artifacts and capabilities', () {
    Map<String, Object?> toy() =>
        jsonDecode(File('test/fixtures/toy.export.json').readAsStringSync())
            as Map<String, Object?>;

    File write(Map<String, Object?> artifact) {
      final file = File(
        '${Directory.systemTemp.createTempSync('doxa-checker-quot-').path}/artifact.json',
      );
      file.writeAsStringSync(jsonEncode(artifact));
      return file;
    }

    test('quotients and quotient-elim capabilities are accepted', () {
      final artifact = toy();
      final manifest = artifact['manifest']! as Map<String, Object?>;
      manifest['capabilities'] = [
        ...(manifest['capabilities']! as List<Object?>),
        'quotient-elim',
        'quotients',
      ];
      final loaded = loadArtifact(write(artifact).path);
      expect(loaded.capabilities, contains('quotients'));
      expect(loaded.capabilities, contains('quotient-elim'));
    });

    test('the sprop capability is still rejected', () {
      final artifact = toy();
      final manifest = artifact['manifest']! as Map<String, Object?>;
      manifest['capabilities'] = [
        ...(manifest['capabilities']! as List<Object?>),
        'sprop',
      ];
      expect(
        () => loadArtifact(write(artifact).path),
        throwsA(
          isA<CheckerError>().having(
            (error) => error.kind,
            'kind',
            'UnsupportedCapability',
          ),
        ),
      );
    });

    test('the quotient_pair fixture checks with core fieldNames', () {
      final artifact = loadArtifact('test/fixtures/quotient_pair.export.json');
      expect(artifact.globals.data['quotient_pair/Pair']!.fieldNames, [
        'a',
        'b',
      ]);
      final summary = checkArtifact(artifact);
      expect(summary.declarations, 213);
      expect(
        summary.capabilities,
        containsAll(<String>['quotients', 'quotient-elim']),
      );
      expect(summary.capabilities, isNot(contains('sprop')));
    });

    test('the wrong-sort fixture is rejected on check', () {
      final artifact = loadArtifact(
        'test/fixtures/quotient_bad_sort.export.json',
      );
      expect(
        () => checkArtifact(artifact),
        throwsA(
          isA<CheckerError>().having(
            (error) => error.kind,
            'kind',
            'TypeMismatch',
          ),
        ),
      );
    });
  });
}
