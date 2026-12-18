import 'package:doxa/src/check.dart';
import 'package:doxa/src/ctx.dart';
import 'package:doxa/src/elab.dart';
import 'package:doxa/src/env.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/level.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/prelude.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

SExpr _parse(String src) {
  final r = parseExpr(src);
  if (r is Success<ParseError, SExpr>) return r.value;
  if (r is Partial<ParseError, SExpr>) return r.value;
  fail('parse failed: $r');
}

// ---------------------------------------------------------------------------
// Fixtures for data-type tests
// ---------------------------------------------------------------------------

const _span = DoxaSpan.synthetic;

// Surface AST for `data Nat : Type { zero : Nat; succ : Nat -> Nat }`.
const SDataKind _natSource =
    SDataKind('Nat', <(String, SExpr?)>[], SExpr(STypeKind(0), _span), [
      SCtorDecl('zero', SExpr(SIdentKind('Nat'), _span), _span),
      SCtorDecl(
        'succ',
        SExpr(
          SPiKind(
            null,
            SExpr(SIdentKind('Nat'), _span),
            SExpr(SIdentKind('Nat'), _span),
          ),
          _span,
        ),
        _span,
      ),
    ]);

// Elaborated form of `data Nat`.
final DataDecl _natDecl = DataDecl(
  name: 'Nat',
  params: const <TelescopeEntry>[],
  indices: const <TelescopeEntry>[],
  sort: const TType(LLevel(0)),
  ctors: [
    CtorDecl(
      dataName: 'Nat',
      name: 'zero',
      args: const <TelescopeEntry>[],
      resultIndices: const <Term>[],
      resultParams: const <Term>[],
      type: const TData('Nat', <Term>[]),
      source: _natSource.ctors[0],
      span: _span,
    ),
    CtorDecl(
      dataName: 'Nat',
      name: 'succ',
      args: const [TelescopeEntry(null, TData('Nat', <Term>[]), _span)],
      resultIndices: const <Term>[],
      resultParams: const <Term>[],
      type: const TPi(TData('Nat', <Term>[]), TData('Nat', <Term>[])),
      source: _natSource.ctors[1],
      span: _span,
    ),
  ],
  paramsCovariant: const <bool>[],
  source: _natSource,
  span: _span,
);

// Surface AST for `data Vec (A : Type) : Nat -> Type { vnil : Vec A zero; ... }`.
const SDataKind _vecSource = SDataKind(
  'Vec',
  <(String, SExpr?)>[('_', null)],
  SExpr(
    SPiKind(null, SExpr(SIdentKind('Nat'), _span), SExpr(STypeKind(0), _span)),
    _span,
  ),
  [
    SCtorDecl('vnil', SExpr(SIdentKind('Vec'), _span), _span),
    SCtorDecl(
      'vcons',
      SExpr(
        SPiKind(
          null,
          SExpr(STypeKind(0), _span),
          SExpr(SIdentKind('Vec'), _span),
        ),
        _span,
      ),
      _span,
    ),
  ],
);

// Elaborated form of `data Vec (A : Type) : Nat -> Type`.
final DataDecl _vecDecl = DataDecl(
  name: 'Vec',
  params: const [TelescopeEntry('_', TType(LLevel(0)), _span)],
  indices: const [TelescopeEntry('_', TData('Nat', <Term>[]), _span)],
  sort: const TType(LLevel(0)),
  ctors: [
    CtorDecl(
      dataName: 'Vec',
      name: 'vnil',
      args: const <TelescopeEntry>[],
      resultIndices: const [TConstr('Nat', 'zero', <Term>[])],
      resultParams: const [TBound(0)],
      type: const TPi(
        TType(LLevel(0)),
        TData('Vec', [TBound(0), TConstr('Nat', 'zero', <Term>[])]),
        icit: Icit.implicit,
      ),
      source: _vecSource.ctors[0],
      span: _span,
    ),
    CtorDecl(
      dataName: 'Vec',
      name: 'vcons',
      args: const [
        TelescopeEntry(null, TData('Nat', <Term>[]), _span),
        TelescopeEntry(null, TType(LLevel(0)), _span),
        TelescopeEntry(
          null,
          TData('Vec', [TType(LLevel(0)), TData('Nat', <Term>[])]),
          _span,
        ),
      ],
      resultIndices: const [TConstr('Nat', 'succ', <Term>[])],
      resultParams: const [TBound(3)],
      type: const TPi(
        TType(LLevel(0)),
        TPi(
          TData('Nat', <Term>[]),
          TPi(
            TType(LLevel(0)),
            TPi(
              TData('Vec', [TType(LLevel(0)), TData('Nat', <Term>[])]),
              TData('Vec', [TBound(3), TConstr('Nat', 'succ', <Term>[])]),
            ),
          ),
        ),
        icit: Icit.implicit,
      ),
      source: _vecSource.ctors[1],
      span: _span,
    ),
  ],
  paramsCovariant: const [true],
  source: _vecSource,
  span: _span,
);

List<DataDecl> _natDataDecls() => [_natDecl];

/// The prelude's declarations (`Eq`, `Acc`) plus `Nat`: the registry a
/// quotient test needs.
List<DataDecl> _natEqDecls() => [...loadPrelude().dataDecls, _natDecl];

/// A context with `Nat` and `Eq` registered and no binders.
Ctx _natEqCtx() =>
    CNil.withRegistries(dataDecls: _natEqDecls(), topBindings: const {});

/// A top environment with `Nat` and `Eq` registered and no bindings.
TopEnv _natEnv() => TopEnv(const [], _natEqDecls(), const {}, const {});

/// The sort of `Nat` and therefore of a quotient on `Nat`.
const Term _natSortTerm = TType(LLevel(0));
const Value _natSort = VType(LLevel(0));

/// The relation `(a: Nat) => (b: Nat) => Eq Nat a b`, as a term.
Term _natRelTerm() => const TLam(
  TData('Nat', <Term>[]),
  TLam(
    TData('Nat', <Term>[]),
    TData(
      'Eq',
      [TData('Nat', <Term>[]), TBound(1), TBound(0)],
      levels: [LLevel(0)],
    ),
  ),
);

/// The relation `(a: Nat) => (b: Nat) => Eq Nat a b`, as a value.
Value _natRel() => eval(
  const TLam(
    TData('Nat', <Term>[]),
    TLam(
      TData('Nat', <Term>[]),
      TData(
        'Eq',
        [TData('Nat', <Term>[]), TBound(1), TBound(0)],
        levels: [LLevel(0)],
      ),
    ),
  ),
  ENil.withRegistries(dataDecls: _natEqDecls(), topBindings: const {}),
);

/// `Quot(Nat, rel)`, as a value.
Value _natQuot() => VQuot(const VData('Nat', <Value>[]), _natRel(), _natSort);

/// `mk (zero: Nat)`, as a value.
const Value _mkZero = VQuotMk(VConstr('Nat', 'zero', <Value>[]), _natSort);

/// `refl Nat zero : Eq Nat zero zero`.
Term _natRefl() => const TConstr(
  'Eq',
  'refl',
  [TData('Nat', <Term>[]), TConstr('Nat', 'zero', [])],
  levels: [LLevel(0)],
);

/// `(x: Nat) -> (y: Nat) -> R x y -> Eq Nat x y`, with [proofBody] as the
/// innermost proof. `TBound(0)` is `h : R x y`, which is the expected
/// equation, so passing it through is the identity compatibility proof.
Term _natCompatProof(Term proofBody) => TLam(
  const TData('Nat', <Term>[]),
  TLam(
    const TData('Nat', <Term>[]),
    TLam(
      const TData(
        'Eq',
        [TData('Nat', <Term>[]), TBound(1), TBound(0)],
        levels: [LLevel(0)],
      ),
      proofBody,
    ),
  ),
);

/// `Quot(Nat, rel) -> Nat`, as a value.
Value _natLiftType() => eval(
  const TPi(
    TQuot(
      TData('Nat', <Term>[]),
      TLam(
        TData('Nat', <Term>[]),
        TLam(
          TData('Nat', <Term>[]),
          TData(
            'Eq',
            [TData('Nat', <Term>[]), TBound(1), TBound(0)],
            levels: [LLevel(0)],
          ),
        ),
      ),
      TType(LLevel(0)),
    ),
    TData('Nat', <Term>[]),
  ),
  ENil.withRegistries(dataDecls: _natEqDecls(), topBindings: const {}),
);

List<DataDecl> _vecDataDecls() => [_vecDecl];

// Surface AST and elaborated form for `data SP : SProp { sp : SP; }`.
const SDataKind _spSource = SDataKind(
  'SP',
  <(String, SExpr?)>[],
  SExpr(SSPropKind(), _span),
  [SCtorDecl('sp', SExpr(SIdentKind('SP'), _span), _span)],
);

final DataDecl _spDecl = DataDecl(
  name: 'SP',
  params: const <TelescopeEntry>[],
  indices: const <TelescopeEntry>[],
  sort: const TSProp(),
  ctors: [
    CtorDecl(
      dataName: 'SP',
      name: 'sp',
      args: const <TelescopeEntry>[],
      resultIndices: const <Term>[],
      resultParams: const <Term>[],
      type: const TData('SP', <Term>[]),
      source: _spSource.ctors[0],
      span: _span,
    ),
  ],
  paramsCovariant: const <bool>[],
  source: _spSource,
  span: _span,
);

Ctx _spCtx() => CNil.withRegistries(
  dataDecls: [..._natEqDecls(), _spDecl],
  topBindings: const {},
);

/// The proposition `Eq Nat zero zero`, a carrier term of type `Prop`.
const Term _propTerm = TData(
  'Eq',
  [
    TData('Nat', <Term>[]),
    TConstr('Nat', 'zero', []),
    TConstr('Nat', 'zero', []),
  ],
  levels: [LLevel(0)],
);

/// The SProp carrier term `SP`, whose type is `SProp`.
const Term _spTerm = TData('SP', <Term>[]);

/// A constant relation on [carrier] returning `Eq Nat zero zero`.
Term _constPropRel(Term carrier) => TLam(carrier, TLam(carrier, _propTerm));

Term _eqReflAt(Term carrier, Term value, Level level) =>
    TConstr('Eq', 'refl', [carrier, value], levels: [level]);

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

void main() {
  group('quotient types', () {
    test('basic formation - Quot typechecks', () {
      final v = eval(
        const TQuot(
          TType(LLevel(0)),
          TPi(TType(LLevel(0)), TPi(TType(LLevel(0)), TProp())),
          TType(LLevel(1)),
        ),
        const ENil(),
      );
      expect(v, isA<VQuot>());
      final vq = v as VQuot;
      expect(vq.carrier, isA<VType>());
      expect(vq.relation, isA<VPi>());
      expect(vq.sort, isA<VType>());
      expect((vq.sort as VType).level, const LLevel(1));
    });

    test('mk injection', () {
      final v = eval(
        const TQuotMk(TType(LLevel(0)), TType(LLevel(1))),
        const ENil(),
      );
      expect(v, isA<VQuotMk>());
      expect((v as VQuotMk).arg, isA<VType>());
      expect(v.sort, isA<VType>());
      expect((v.sort as VType).level, const LLevel(1));
    });

    test('lift applies to an injection by ι-reduction', () {
      // `lift f h` evaluates to a function value; applying it to `mk a`
      // computes `f a`. The compatibility proof is not consulted.
      final liftV = eval(
        const TQuotLift(TLam(TType(LLevel(0)), TBound(0)), TProp()),
        const ENil(),
      );
      expect(liftV, isA<VQuotLift>());
      final applied = apply(
        liftV,
        const VQuotMk(VType(LLevel(0)), VType(LLevel(1))),
      );
      expect(applied, isA<VType>());
      expect((applied as VType).level, equals(const LLevel(0)));
    });

    test('VQuotMk not definitionally equal for different args', () {
      final result = conv(
        0,
        const VQuotMk(VType(LLevel(0)), VType(LLevel(0))),
        const VQuotMk(VType(LLevel(1)), VType(LLevel(0))),
      );
      expect(result, isA<ConvMismatch>());
    });

    test('VQuotMk identical args are definitionally equal', () {
      const arg = VType(LLevel(0));
      expect(
        conv(
          0,
          const VQuotMk(arg, VType(LLevel(0))),
          const VQuotMk(arg, VType(LLevel(0))),
        ),
        isA<ConvOk>(),
      );
    });

    test('VQuotMk equal args compare structurally, not by identity', () {
      // Two separately evaluated but equal arguments are distinct objects;
      // conversion descends into them rather than testing identity.
      final a1 = eval(const TConstr('Nat', 'zero', []), const ENil());
      final a2 = eval(const TConstr('Nat', 'zero', []), const ENil());
      expect(identical(a1, a2), isFalse);
      expect(
        conv(0, VQuotMk(a1, _natSort), VQuotMk(a2, _natSort)),
        isA<ConvOk>(),
      );
    });

    test('round-trip eval -> quote -> eval', () {
      const t = TQuot(
        TType(LLevel(0)),
        TPi(TType(LLevel(0)), TPi(TType(LLevel(0)), TProp())),
        TType(LLevel(1)),
      );
      final v = eval(t, const ENil());
      final quoted = quote(0, v);
      expect(quoted, isA<TQuot>());
      expect((quoted as TQuot).sort, const TType(LLevel(1)));
      expect(eval(quoted, const ENil()), isA<VQuot>());
    });

    test('neutral QuotLift stays stuck and quotes correctly', () {
      const stuck = VQuotLift(
        VLam(VType(LLevel(0)), Closure(ENil(), TBound(0))),
        VProp(),
      );
      expect(quote(1, stuck), isA<TQuotLift>());
    });

    test('a stuck lift applied to a neutral keeps the lift as its head', () {
      const liftV = VQuotLift(
        VLam(VType(LLevel(0)), Closure(ENil(), TBound(0))),
        VProp(),
      );
      final result = apply(liftV, const VNeutral(NVar(0)));
      expect(result, isA<VNeutral>());
      final quoted = quote(1, result);
      // `lift f h q`, not `f q`: the head is the lift itself.
      expect(quoted, isA<TApp>());
      expect((quoted as TApp).fn, isA<TQuotLift>());
    });

    test('VQuot carriers compare structurally in conv', () {
      expect(
        conv(
          0,
          const VQuot(VType(LLevel(0)), VProp(), VType(LLevel(1))),
          const VQuot(VType(LLevel(0)), VProp(), VType(LLevel(1))),
        ),
        isA<ConvOk>(),
      );
    });

    test('VQuot different carriers do not convert', () {
      expect(
        conv(
          0,
          const VQuot(VType(LLevel(0)), VProp(), VType(LLevel(1))),
          const VQuot(VType(LLevel(1)), VProp(), VType(LLevel(1))),
        ),
        isA<ConvMismatch>(),
      );
    });

    test('TQuot infers as VType', () {
      final q = TQuot(
        const TData('Nat', <Term>[]),
        _natRelTerm(),
        _natSortTerm,
      );
      expect(infer(_natEqCtx(), q), isA<VType>());
    });

    test('TQuotMk is rejected in infer mode', () {
      expect(
        () => infer(
          _natEqCtx(),
          const TQuotMk(TConstr('Nat', 'zero', []), _natSortTerm),
        ),
        throwsA(isA<QuotMkInInferMode>()),
      );
    });

    test('TQuotMk checks against a quotient type', () {
      expect(
        check(
          _natEqCtx(),
          const TQuotMk(TConstr('Nat', 'zero', []), _natSortTerm),
          _natQuot(),
        ),
        isA<VQuot>(),
      );
    });

    test('a checked block tail can be mk', () {
      // The TLet check rule checks its body against the expected type, so
      // the check-only `mk` form is usable as the result expression.
      const letTerm = TLet(
        TData('Nat', <Term>[]),
        TConstr('Nat', 'zero', []),
        TQuotMk(TConstr('Nat', 'zero', []), _natSortTerm),
      );
      expect(check(_natEqCtx(), letTerm, _natQuot()), isA<VQuot>());
    });

    test('TQuotMk against a non-quotient expected type is rejected', () {
      expect(
        () => check(
          _natEqCtx(),
          const TQuotMk(TConstr('Nat', 'zero', []), _natSortTerm),
          const VData('Nat', <Value>[]),
        ),
        throwsA(isA<NotAQuotient>()),
      );
    });

    test('TQuotMk rejects an element outside the carrier', () {
      expect(
        () => check(
          _natEqCtx(),
          const TQuotMk(
            TConstr('Nat', 'succ', [TData('Nat', <Term>[])]),
            TType(LLevel(0)),
          ),
          VQuot(const VData('Bool', <Value>[]), _natRel(), _natSort),
        ),
        throwsA(isA<TypeMismatch>()),
      );
    });

    test('infer TQuot rejects non-sort carrier', () {
      const q = TQuot(
        TLam(TType(LLevel(0)), TBound(0)),
        TLam(TType(LLevel(0)), TLam(TType(LLevel(0)), TProp())),
        TType(LLevel(0)),
      );
      expect(() => infer(_natEqCtx(), q), throwsA(isA<NotAType>()));
    });

    test('infer TQuot rejects a relation that is not a relation', () {
      // `Type` is a sort, not a binary relation on `Nat`.
      expect(
        () => infer(
          _natEqCtx(),
          const TQuot(
            TData('Nat', <Term>[]),
            TType(LLevel(0)),
            TType(LLevel(0)),
          ),
        ),
        throwsA(isA<TypeMismatch>()),
      );
    });

    test('TQuotLift is rejected in infer mode', () {
      expect(
        () => infer(
          _natEqCtx(),
          const TQuotLift(TLam(TData('Nat', <Term>[]), TBound(0)), TProp()),
        ),
        throwsA(isA<QuotLiftInInferMode>()),
      );
    });

    test('TQuotLift checks against a function from a quotient', () {
      // `lift (n => n) (x => y => h => h) : Quot(Nat, rel) -> Nat`.
      final expected = _natLiftType();
      final term = TQuotLift(
        const TLam(TData('Nat', <Term>[]), TBound(0)),
        _natCompatProof(const TBound(0)),
      );
      expect(check(_natEqCtx(), term, expected), isA<VPi>());
    });

    test('a lift function that does not respect the relation is rejected', () {
      // `const zero` sends both classes to zero, so it needs
      // `Eq Nat zero zero` from a relation proof it does not have.
      final term = TQuotLift(
        const TLam(TData('Nat', <Term>[]), TConstr('Nat', 'zero', [])),
        _natCompatProof(const TBound(0)),
      );
      expect(
        () => check(_natEqCtx(), term, _natLiftType()),
        throwsA(isA<QuotFnNotRespectingRelation>()),
      );
    });

    test('TQuotLift against a non-function expected type is rejected', () {
      expect(
        () => check(
          _natEqCtx(),
          const TQuotLift(TLam(TData('Nat', <Term>[]), TBound(0)), TProp()),
          const VData('Nat', <Value>[]),
        ),
        throwsA(isA<NotAFunction>()),
      );
    });

    test('TQuotLift with a result type that reads the quotient binder is '
        'rejected', () {
      // `(q: Quot(Nat, rel)) -> Eq (Quot(Nat, rel)) q q`: the codomain
      // mentions the binder, which would be a dependent elimination.
      final expected = eval(
        const TPi(
          TQuot(
            TData('Nat', <Term>[]),
            TLam(
              TData('Nat', <Term>[]),
              TLam(
                TData('Nat', <Term>[]),
                TData(
                  'Eq',
                  [TData('Nat', <Term>[]), TBound(1), TBound(0)],
                  levels: [LLevel(0)],
                ),
              ),
            ),
            TType(LLevel(0)),
          ),
          TData(
            'Eq',
            [
              TQuot(
                TData('Nat', <Term>[]),
                TLam(
                  TData('Nat', <Term>[]),
                  TLam(
                    TData('Nat', <Term>[]),
                    TData(
                      'Eq',
                      [TData('Nat', <Term>[]), TBound(1), TBound(0)],
                      levels: [LLevel(0)],
                    ),
                  ),
                ),
                TType(LLevel(0)),
              ),
              TBound(0),
              TBound(0),
            ],
            levels: [LLevel(0)],
          ),
        ),
        ENil.withRegistries(dataDecls: _natEqDecls(), topBindings: const {}),
      );
      final term = TQuotLift(
        const TLam(TData('Nat', <Term>[]), TBound(0)),
        _natCompatProof(const TBound(0)),
      );
      expect(
        () => check(_natEqCtx(), term, expected),
        throwsA(isA<QuotLiftNeedsConstantResult>()),
      );
    });

    test('TQuotLift against a function not from a quotient is rejected', () {
      expect(
        () => check(
          _natEqCtx(),
          const TQuotLift(TLam(TData('Nat', <Term>[]), TBound(0)), TProp()),
          eval(
            const TPi(TData('Nat', <Term>[]), TData('Nat', <Term>[])),
            ENil.withRegistries(
              dataDecls: _natEqDecls(),
              topBindings: const {},
            ),
          ),
        ),
        throwsA(isA<NotAQuotient>()),
      );
    });

    test('TQuotSound checks against an equality of injections', () {
      final term = TQuotSound(
        const TConstr('Nat', 'zero', []),
        const TConstr('Nat', 'zero', []),
        _natRefl(),
      );
      final expected = VData(
        'Eq',
        [_natQuot(), _mkZero, _mkZero],
        levels: const [LLevel(0)],
      );
      expect(check(_natEqCtx(), term, expected), isA<VData>());
    });

    test('TQuotSound is rejected in infer mode', () {
      expect(
        () => infer(
          _natEqCtx(),
          TQuotSound(
            const TConstr('Nat', 'zero', []),
            const TConstr('Nat', 'zero', []),
            _natRefl(),
          ),
        ),
        throwsA(isA<QuotSoundInInferMode>()),
      );
    });

    test('TQuotSound against a non-equality is rejected', () {
      expect(
        () => check(
          _natEqCtx(),
          TQuotSound(
            const TConstr('Nat', 'zero', []),
            const TConstr('Nat', 'zero', []),
            _natRefl(),
          ),
          const VData('Nat', <Value>[]),
        ),
        throwsA(isA<QuotSoundNeedsInjection>()),
      );
    });

    test('TQuotSound with a witness of the wrong relation is rejected', () {
      // The expected relation is `Eq Nat zero zero`; this witness proves
      // `Eq Nat (succ zero) (succ zero)`.
      const term = TQuotSound(
        TConstr('Nat', 'zero', []),
        TConstr('Nat', 'zero', []),
        TConstr(
          'Eq',
          'refl',
          [
            TData('Nat', <Term>[]),
            TConstr('Nat', 'succ', [TData('Nat', <Term>[])]),
          ],
          levels: [LLevel(0)],
        ),
      );
      final expected = VData(
        'Eq',
        [_natQuot(), _mkZero, _mkZero],
        levels: const [LLevel(0)],
      );
      expect(
        () => check(_natEqCtx(), term, expected),
        throwsA(isA<TypeMismatch>()),
      );
    });

    test('TQuotSound rejects a cached injection the expected equation '
        'does not name', () {
      // Forged term: the cached left injection names `succ zero`, while
      // the expected equation names `mk zero` on both sides. The witness
      // is valid for the expected relation, so only the cached operand
      // check can reject the term.
      final term = TQuotSound(
        const TConstr('Nat', 'succ', [TData('Nat', <Term>[])]),
        const TConstr('Nat', 'zero', []),
        _natRefl(),
      );
      final expected = VData(
        'Eq',
        [_natQuot(), _mkZero, _mkZero],
        levels: const [LLevel(0)],
      );
      expect(
        () => check(_natEqCtx(), term, expected),
        throwsA(
          isA<TypeMismatch>()
              .having((e) => e.got, 'got', isA<VConstr>())
              .having((e) => e.expected, 'expected', isA<VConstr>()),
        ),
      );
    });

    test('TQuotSound rejects a cached right injection the expected '
        'equation does not name', () {
      // Mirror of the left case: the right operand is forged.
      final term = TQuotSound(
        const TConstr('Nat', 'zero', []),
        const TConstr('Nat', 'succ', [TData('Nat', <Term>[])]),
        _natRefl(),
      );
      final expected = VData(
        'Eq',
        [_natQuot(), _mkZero, _mkZero],
        levels: const [LLevel(0)],
      );
      expect(
        () => check(_natEqCtx(), term, expected),
        throwsA(isA<TypeMismatch>()),
      );
    });

    test('VQuotSound proofs are definitionally equal by irrelevance', () {
      final ctx = _natEqCtx();
      final soundV = eval(
        TQuotSound(
          const TConstr('Nat', 'zero', []),
          const TConstr('Nat', 'zero', []),
          _natRefl(),
        ),
        ctx.env,
      );
      // A different proof of the same proposition: `refl`.
      final reflV = eval(_natRefl(), ctx.env);
      expect(
        conv(ctx.level, soundV, reflV, dataDecls: ctx.dataDecls),
        isA<ConvOk>(),
      );
    });

    test(
      'VQuotSound classifies as a Prop-sorted proof without an Eq value',
      () {
        final ctx = _natEqCtx();
        final soundV = eval(
          TQuotSound(
            const TConstr('Nat', 'zero', []),
            const TConstr('Nat', 'zero', []),
            _natRefl(),
          ),
          ctx.env,
        );
        expect(soundV, isA<VQuotSound>());
        expect(
          isProofSortedType(const VProofType(), const <DataDecl>[]),
          isTrue,
        );
        expect(isProofSortedType(const VProofType(), _natDataDecls()), isTrue);
        final otherV = eval(
          TQuotSound(
            const TConstr('Nat', 'zero', []),
            const TConstr('Nat', 'zero', []),
            _natRefl(),
          ),
          ctx.env,
        );
        // Conversion succeeds with a registry that has no Eq declaration, so
        // the classifier does not fabricate an Eq value to read its sort.
        expect(
          conv(0, soundV, otherV, dataDecls: _natDataDecls()),
          isA<ConvOk>(),
        );
      },
    );

    // --- Parser tests ---

    test('parse Quot(Type, ...)', () {
      final e = _parse('Quot(Type, (a: Type) -> (b: Type) -> Prop)');
      expect(e.kind, isA<SQuotKind>());
      final qk = e.kind as SQuotKind;
      expect(qk.carrier.kind, isA<STypeKind>());
      expect(qk.relation.kind, isA<SPiKind>());
    });

    test('parse mk a', () {
      final e = _parse('mk Type');
      expect(e.kind, isA<SQuotMkKind>());
    });

    test('parse lift(fn, proof)', () {
      final e = _parse('lift((x: Type) => x, (y: Type) => Prop)');
      expect(e.kind, isA<SQuotLiftKind>());
    });

    // --- Elaboration tests ---

    test('elaborate Quot expression', () {
      final e = _parse('Quot(Nat, (a: Nat) => (b: Nat) => Eq Nat a b)');
      final term = elabExpr(_natEnv(), e);
      expect(term, isA<TQuot>());
      final tq = term as TQuot;
      expect(tq.carrier, isA<TData>());
      expect(tq.relation, isA<TLam>());
    });

    test('elaborate and infer Quot type', () {
      final e = _parse('Quot(Nat, (a: Nat) => (b: Nat) => Eq Nat a b)');
      final env = _natEnv();
      final term = elabExpr(env, e);
      expect(infer(env.toCtx(), term), isA<VType>());
    });

    test('elaborating mk without an expected type names the form', () {
      final e = _parse('mk Type');
      expect(
        () => elabExpr(TopEnv.empty, e),
        throwsA(
          isA<QuotientNeedsExpectedType>().having(
            (err) => err.form,
            'form',
            'mk',
          ),
        ),
      );
    });

    test('elaborating lift without an expected type names the form', () {
      final e = _parse('lift(Type, (x: Type) => x)');
      expect(
        () => elabExpr(TopEnv.empty, e),
        throwsA(
          isA<QuotientNeedsExpectedType>().having(
            (err) => err.form,
            'form',
            'lift',
          ),
        ),
      );
    });

    test('Quot.mk is recognized as mk keyword', () {
      final e = _parse('mk (x: Type) => x');
      expect(e.kind, isA<SQuotMkKind>());
    });

    test('Quot keyword parse error on wrong arity', () {
      final r = parseExpr('Quot(Type)');
      expect(r, isA<Failure<ParseError, SExpr>>());
    });

    // --- Quotient singleton elimination / Lean 3 soundness tests ---

    test('Quot with carrier term Prop (the sort) infers at Type 1', () {
      // `(a: Prop) => (b: Prop) => a` is Prop-valued, so it is a
      // relation on Prop.
      const q = TQuot(
        TProp(),
        TLam(TProp(), TLam(TProp(), TBound(1))),
        TType(LLevel(1)),
      );
      const ctx = CNil.withRegistries(dataDecls: [], topBindings: {});
      final qType = infer(ctx, q);
      expect(qType, isA<VType>());
      // The carrier sort is VType(LLevel(1)) (Prop : Type 1), so the quotient sorts at Type 1.
      expect((qType as VType).level, equals(const LLevel(1)));
    });

    test(
      'Quot with carrier term Prop (the sort) is Type-sorted, not Prop-sorted',
      () {
        const q = TQuot(
          TProp(),
          TLam(TProp(), TLam(TProp(), TBound(1))),
          TType(LLevel(1)),
        );
        const ctx = CNil.withRegistries(dataDecls: [], topBindings: {});
        final qType = infer(ctx, q);
        expect(qType, isA<VType>());
        expect((qType as VType).level, equals(const LLevel(1)));

        // A Type-0 carrier keeps the quotient at Type 0.
        final q2 = TQuot(
          const TData('Nat', <Term>[]),
          _natRelTerm(),
          _natSortTerm,
        );
        final q2Type = infer(_natEqCtx(), q2);
        expect((q2Type as VType).level, equals(const LLevel(0)));
      },
    );

    test('a lift whose function does not respect the relation is rejected '
        'in check mode', () {
      // A well-formed quotient, a function that ignores its argument, and
      // a proof that does not establish the required equation.
      final ctx = _natEqCtx();
      const term = TQuotLift(
        TLam(TData('Nat', <Term>[]), TConstr('Nat', 'zero', [])),
        TLam(TData('Nat', <Term>[]), TLam(TData('Nat', <Term>[]), TProp())),
      );
      expect(
        () => check(ctx, term, _natLiftType()),
        throwsA(isA<QuotFnNotRespectingRelation>()),
      );
    });

    test('TQuotLift checked against a non-function is rejected', () {
      final ctx = _natEqCtx();
      final term = TQuotLift(
        const TLam(TData('Nat', <Term>[]), TBound(0)),
        _natCompatProof(const TBound(0)),
      );
      expect(
        () => check(ctx, term, const VData('Nat', <Value>[])),
        throwsA(isA<NotAFunction>()),
      );
    });

    // --- Quotient-in-match tests ---

    test('TQuot inside TMatch case body evaluates correctly', () {
      const t = TMatch(TConstr('Nat', 'zero', []), null, [
        TMatchCase(
          'zero',
          0,
          TQuot(
            TType(LLevel(0)),
            TPi(TType(LLevel(0)), TPi(TType(LLevel(0)), TProp())),
            TType(LLevel(1)),
          ),
          [],
          span: DoxaSpan.synthetic,
        ),
      ]);
      final env = ENil.withRegistries(
        dataDecls: _natDataDecls(),
        topBindings: const {},
      );
      final v = eval(t, env);
      expect(v, isA<VQuot>());
    });

    test('TQuotMk inside indexed-family match arm evaluates correctly', () {
      const t = TMatch(TConstr('Vec', 'vnil', [TType(LLevel(0))]), null, [
        TMatchCase(
          'vnil',
          0,
          TQuotMk(TConstr('Nat', 'zero', []), TType(LLevel(0))),
          [],
          span: DoxaSpan.synthetic,
        ),
      ]);
      final env = ENil.withRegistries(
        dataDecls: _vecDataDecls(),
        topBindings: const {},
      );
      final v = eval(t, env);
      expect(v, isA<VQuotMk>());
    });

    test('quotient in match round-trips through eval -> quote -> eval', () {
      const t = TMatch(TConstr('Nat', 'zero', []), null, [
        TMatchCase(
          'zero',
          0,
          TQuot(
            TType(LLevel(0)),
            TPi(TType(LLevel(0)), TPi(TType(LLevel(0)), TProp())),
            TType(LLevel(1)),
          ),
          [],
          span: DoxaSpan.synthetic,
        ),
      ]);
      final env = ENil.withRegistries(
        dataDecls: _natDataDecls(),
        topBindings: const {},
      );
      final v = eval(t, env);
      final quoted = quote(0, v);
      expect(quoted, isA<TQuot>());
      final reEval = eval(quoted, env);
      expect(reEval, isA<VQuot>());
    });
  });

  group('quotient propositional elimination', () {
    Term quotTerm() =>
        TQuot(const TData('Nat', <Term>[]), _natRelTerm(), _natSortTerm);

    Term reflAt(Term carrier, Term value) =>
        TConstr('Eq', 'refl', [carrier, value], levels: const [LLevel(0)]);

    test('Quot.ind checks against a propositional family and computes', () {
      // `(q: Quot(Nat, rel)) -> Eq (Quot(Nat, rel)) q q`, proved on the
      // injections by `refl (mk a)`.
      final ctx = _natEqCtx();
      final quot = quotTerm();
      final expected = eval(
        TPi(
          quot,
          TData(
            'Eq',
            [quot, const TBound(0), const TBound(0)],
            levels: const [LLevel(0)],
          ),
        ),
        ctx.env,
      );
      final motive = TLam(
        quot,
        TData(
          'Eq',
          [quot, const TBound(0), const TBound(0)],
          levels: const [LLevel(0)],
        ),
      );
      final proof = TLam(
        const TData('Nat', <Term>[]),
        reflAt(quot, const TQuotMk(TBound(0), _natSortTerm)),
      );
      expect(check(ctx, TQuotInd(motive, proof), expected), isA<VPi>());

      // ι: `Quot.ind P h (mk zero)` computes to `h zero`.
      final elim = eval(TQuotInd(motive, proof), ctx.env);
      final applied = apply(elim, _mkZero);
      final proofValue = apply(
        eval(proof, ctx.env),
        const VConstr('Nat', 'zero', <Value>[]),
      );
      expect(applied, isA<VConstr>());
      expect((applied as VConstr).ctorName, 'refl');
      expect(
        conv(ctx.level, applied, proofValue, dataDecls: ctx.dataDecls),
        isA<ConvOk>(),
      );
    });

    test('a stuck Quot.ind on a neutral stays neutral and quotes', () {
      final ctx = _natEqCtx();
      final quot = quotTerm();
      final motive = TLam(
        quot,
        TData(
          'Eq',
          [quot, const TBound(0), const TBound(0)],
          levels: const [LLevel(0)],
        ),
      );
      final proof = TLam(
        const TData('Nat', <Term>[]),
        reflAt(quot, const TQuotMk(TBound(0), _natSortTerm)),
      );
      final elim = eval(TQuotInd(motive, proof), ctx.env);
      final stuck = apply(elim, const VNeutral(NVar(0)));
      expect(stuck, isA<VNeutral>());
      final quoted = quote(1, stuck);
      expect(quoted, isA<TApp>());
      expect((quoted as TApp).fn, isA<TQuotInd>());
      expect((quoted.fn as TQuotInd).motive, motive);
    });

    test('Quot.ind conversion respects the motive and proof', () {
      final ctx = _natEqCtx();
      final quot = quotTerm();
      final motive = eval(
        TLam(
          quot,
          TData(
            'Eq',
            [quot, const TBound(0), const TBound(0)],
            levels: const [LLevel(0)],
          ),
        ),
        ctx.env,
      );
      final otherMotive = eval(
        TLam(
          quot,
          TData(
            'Eq',
            [quot, const TBound(0), const TQuotMk(TBound(0), _natSortTerm)],
            levels: const [LLevel(0)],
          ),
        ),
        ctx.env,
      );
      final proof = eval(
        TLam(
          const TData('Nat', <Term>[]),
          reflAt(quot, const TQuotMk(TBound(0), _natSortTerm)),
        ),
        ctx.env,
      );
      final otherProof = eval(
        TLam(
          const TData('Nat', <Term>[]),
          reflAt(quot, const TQuotMk(TBound(0), _natSortTerm)),
        ),
        ctx.env,
      );
      expect(
        conv(
          ctx.level,
          VQuotInd(motive, proof),
          VQuotInd(motive, otherProof),
          dataDecls: ctx.dataDecls,
        ),
        isA<ConvOk>(),
      );
      expect(
        conv(
          ctx.level,
          VQuotInd(motive, proof),
          VQuotInd(otherMotive, proof),
          dataDecls: ctx.dataDecls,
        ),
        isA<ConvMismatch>(),
      );
    });

    test('a Type-sorted motive is rejected', () {
      final ctx = _natEqCtx();
      final quot = quotTerm();
      final expected = eval(TPi(quot, const TType(LLevel(0))), ctx.env);
      final motive = TLam(quot, const TType(LLevel(0)));
      const proof = TLam(TData('Nat', <Term>[]), TType(LLevel(0)));
      expect(
        () => check(ctx, TQuotInd(motive, proof), expected),
        throwsA(isA<QuotIndNeedsPropResult>()),
      );
    });

    test('Quot.ind is rejected in infer mode', () {
      final ctx = _natEqCtx();
      final quot = quotTerm();
      final motive = TLam(
        quot,
        TData(
          'Eq',
          [quot, const TBound(0), const TBound(0)],
          levels: const [LLevel(0)],
        ),
      );
      final proof = TLam(
        const TData('Nat', <Term>[]),
        reflAt(quot, const TQuotMk(TBound(0), _natSortTerm)),
      );
      expect(
        () => infer(ctx, TQuotInd(motive, proof)),
        throwsA(isA<QuotIndInInferMode>()),
      );
    });

    test('a wrong proof type is rejected against the injection shape', () {
      final ctx = _natEqCtx();
      final quot = quotTerm();
      const zero = TConstr('Nat', 'zero', <Term>[]);
      final expected = eval(
        TPi(
          quot,
          const TData(
            'Eq',
            [TData('Nat', <Term>[]), zero, zero],
            levels: [LLevel(0)],
          ),
        ),
        ctx.env,
      );
      final motive = TLam(
        quot,
        const TData(
          'Eq',
          [TData('Nat', <Term>[]), zero, zero],
          levels: [LLevel(0)],
        ),
      );
      expect(
        () => check(ctx, TQuotInd(motive, zero), expected),
        throwsA(
          isA<TypeMismatch>().having((e) => e.expected, 'expected', isA<VPi>()),
        ),
      );
    });

    test('parse Quot.ind proof', () {
      final e = _parse('Quot.ind ((p: Type) => p)');
      expect(e.kind, isA<SQuotIndKind>());
    });

    test('elaborating Quot.ind without an expected type names the form', () {
      final e = _parse('Quot.ind ((p: Type) => p)');
      expect(
        () => elabExpr(TopEnv.empty, e),
        throwsA(
          isA<QuotientNeedsExpectedType>().having(
            (err) => err.form,
            'form',
            'Quot.ind',
          ),
        ),
      );
    });
  });

  group('quotient sorts', () {
    test('Quot sorts at the carrier sort for Type, Prop, and SProp', () {
      final q0 = TQuot(
        const TData('Nat', <Term>[]),
        _natRelTerm(),
        _natSortTerm,
      );
      final r0 = infer(_natEqCtx(), q0);
      expect(r0, isA<VType>());
      expect((r0 as VType).level, const LLevel(0));

      const type0 = TType(LLevel(0));
      final q1 = TQuot(type0, _constPropRel(type0), const TType(LLevel(1)));
      final r1 = infer(_natEqCtx(), q1);
      expect(r1, isA<VType>());
      expect((r1 as VType).level, const LLevel(1));

      final qProp = TQuot(_propTerm, _constPropRel(_propTerm), const TProp());
      expect(infer(_natEqCtx(), qProp), isA<VProp>());

      final qSp = TQuot(_spTerm, _constPropRel(_spTerm), const TSProp());
      expect(infer(_spCtx(), qSp), isA<VSProp>());
    });

    test(
      'infer TQuot rejects a stored sort that disagrees with the carrier',
      () {
        final q = TQuot(
          const TData('Nat', <Term>[]),
          _natRelTerm(),
          const TProp(),
        );
        expect(() => infer(_natEqCtx(), q), throwsA(isA<TypeMismatch>()));
      },
    );

    test('infer TQuot rejects a relation on the wrong carrier', () {
      final q = TQuot(
        const TType(LLevel(0)),
        _natRelTerm(),
        const TType(LLevel(1)),
      );
      expect(() => infer(_natEqCtx(), q), throwsA(isA<TypeMismatch>()));
    });

    test('TQuotMk checks that the stored sort matches the expected sort', () {
      expect(
        () => check(
          _natEqCtx(),
          const TQuotMk(TConstr('Nat', 'zero', []), TType(LLevel(1))),
          _natQuot(),
        ),
        throwsA(isA<TypeMismatch>()),
      );
    });

    test('Prop-sorted injections convert by proof irrelevance', () {
      expect(
        conv(
          0,
          const VQuotMk(VConstr('Nat', 'zero', <Value>[]), VProp()),
          const VQuotMk(
            VConstr('Nat', 'succ', <Value>[VConstr('Nat', 'zero', <Value>[])]),
            VProp(),
          ),
        ),
        isA<ConvOk>(),
      );
    });

    test('SProp-sorted injections convert by strict irrelevance', () {
      expect(
        conv(
          0,
          const VQuotMk(VConstr('Nat', 'zero', <Value>[]), VSProp()),
          const VQuotMk(
            VConstr('Nat', 'succ', <Value>[VConstr('Nat', 'zero', <Value>[])]),
            VSProp(),
          ),
        ),
        isA<ConvOk>(),
      );
    });

    test('Type-sorted injections with distinct args stay distinct', () {
      const zero = VConstr('Nat', 'zero', <Value>[]);
      const succZero = VConstr('Nat', 'succ', <Value>[zero]);
      expect(
        conv(
          0,
          const VQuotMk(zero, VType(LLevel(0))),
          const VQuotMk(succZero, VType(LLevel(0))),
          dataDecls: _natDataDecls(),
        ),
        isA<ConvMismatch>(),
      );
    });

    test('sort families and type levels keep quotients distinct', () {
      const zero = VConstr('Nat', 'zero', <Value>[]);
      expect(
        conv(0, const VQuotMk(zero, VProp()), const VQuotMk(zero, VSProp())),
        isA<ConvMismatch>(),
      );
      expect(
        conv(
          0,
          const VQuotMk(zero, VType(LLevel(0))),
          const VQuotMk(zero, VType(LLevel(1))),
        ),
        isA<ConvMismatch>(),
      );
      final rel = _natRel();
      const carrier = VData('Nat', <Value>[]);
      expect(
        conv(
          0,
          VQuot(carrier, rel, const VType(LLevel(0))),
          VQuot(carrier, rel, const VType(LLevel(1))),
          dataDecls: _natDataDecls(),
        ),
        isA<ConvMismatch>(),
      );
      expect(
        conv(
          0,
          VQuot(carrier, rel, const VProp()),
          VQuot(carrier, rel, const VSProp()),
          dataDecls: _natDataDecls(),
        ),
        isA<ConvMismatch>(),
      );
    });

    test('Quot.sound works at Type 0, Type 1, and a higher Type', () {
      // Type 0: the Nat quotient.
      final ctx = _natEqCtx();
      final expected0 = VData(
        'Eq',
        [_natQuot(), _mkZero, _mkZero],
        levels: const [LLevel(0)],
      );
      expect(
        check(
          ctx,
          TQuotSound(
            const TConstr('Nat', 'zero', []),
            const TConstr('Nat', 'zero', []),
            _natRefl(),
          ),
          expected0,
        ),
        isA<VData>(),
      );

      // Type 1: carrier `Type 0`, quotient sorted at Type 1.
      const type0 = TType(LLevel(0));
      final rel1 = _constPropRel(type0);
      final quotV1 = VQuot(
        const VType(LLevel(0)),
        eval(rel1, ctx.env),
        const VType(LLevel(1)),
      );
      const lhsMk1 = VQuotMk(VData('Nat', <Value>[]), VType(LLevel(1)));
      final expected1 = VData(
        'Eq',
        [quotV1, lhsMk1, lhsMk1],
        levels: const [LLevel(1)],
      );
      expect(
        check(
          ctx,
          TQuotSound(
            const TData('Nat', <Term>[]),
            const TData('Nat', <Term>[]),
            _natRefl(),
          ),
          expected1,
        ),
        isA<VData>(),
      );

      // A higher concrete level (Type 2).
      const type1 = TType(LLevel(1));
      final rel2 = _constPropRel(type1);
      final quotV2 = VQuot(
        const VType(LLevel(1)),
        eval(rel2, ctx.env),
        const VType(LLevel(2)),
      );
      const lhsMk2 = VQuotMk(VType(LLevel(0)), VType(LLevel(2)));
      final expected2 = VData(
        'Eq',
        [quotV2, lhsMk2, lhsMk2],
        levels: const [LLevel(2)],
      );
      expect(
        check(
          ctx,
          TQuotSound(
            const TType(LLevel(0)),
            const TType(LLevel(0)),
            _natRefl(),
          ),
          expected2,
        ),
        isA<VData>(),
      );

      // A symbolic higher level u.
      final uCtx = _natEqCtx().extend(const VType(LVar(0)));
      final aCtx = uCtx.extend(const VNeutral(NVar(0)));
      const relU = TLam(TBound(1), TLam(TBound(2), _propTerm));
      final quotVU = VQuot(
        const VNeutral(NVar(0)),
        eval(relU, aCtx.env),
        const VType(LVar(0)),
      );
      const mkAU = VQuotMk(VNeutral(NVar(1)), VType(LVar(0)));
      final expectedU = VData(
        'Eq',
        [quotVU, mkAU, mkAU],
        levels: const [LVar(0)],
      );
      expect(
        check(
          aCtx,
          TQuotSound(const TBound(0), const TBound(0), _natRefl()),
          expectedU,
        ),
        isA<VData>(),
      );
    });

    test(
      'Quot.sound forms no statement for Prop- or SProp-sorted quotients',
      () {
        final rel = _natRel();
        const carrier = VData('Nat', <Value>[]);
        for (final sort in <Value>[const VProp(), const VSProp()]) {
          final quot = VQuot(carrier, rel, sort);
          final expected = VData(
            'Eq',
            [
              quot,
              VQuotMk(const VConstr('Nat', 'zero', <Value>[]), sort),
              VQuotMk(const VConstr('Nat', 'zero', <Value>[]), sort),
            ],
            levels: const [LLevel(0)],
          );
          expect(
            () => check(
              _natEqCtx(),
              TQuotSound(
                const TConstr('Nat', 'zero', []),
                const TConstr('Nat', 'zero', []),
                _natRefl(),
              ),
              expected,
            ),
            throwsA(isA<QuotSoundNeedsInjection>()),
          );
        }
      },
    );

    test('Quot.lift checks Type-sorted results at several levels', () {
      final ctx = _natEqCtx();
      const quotTerm = TQuot(
        TData('Nat', <Term>[]),
        TLam(
          TData('Nat', <Term>[]),
          TLam(
            TData('Nat', <Term>[]),
            TData(
              'Eq',
              [TData('Nat', <Term>[]), TBound(1), TBound(0)],
              levels: [LLevel(0)],
            ),
          ),
        ),
        TType(LLevel(0)),
      );

      // Result B = Type 0, sorted at Type 1; Eq at level 1.
      final expected1 = eval(const TPi(quotTerm, TType(LLevel(0))), ctx.env);
      const fn1 = TLam(TData('Nat', <Term>[]), TData('Nat', <Term>[]));
      final proof1 = _natCompatProof(
        _eqReflAt(
          const TType(LLevel(0)),
          const TData('Nat', <Term>[]),
          const LLevel(1),
        ),
      );
      expect(check(ctx, TQuotLift(fn1, proof1), expected1), isA<VPi>());

      // Result B = Type 1, sorted at Type 2; Eq at level 2.
      final expected2 = eval(const TPi(quotTerm, TType(LLevel(1))), ctx.env);
      const fn2 = TLam(TData('Nat', <Term>[]), TType(LLevel(0)));
      final proof2 = _natCompatProof(
        _eqReflAt(
          const TType(LLevel(1)),
          const TType(LLevel(0)),
          const LLevel(2),
        ),
      );
      expect(check(ctx, TQuotLift(fn2, proof2), expected2), isA<VPi>());
    });

    test('Quot.lift rejects Prop- and SProp-sorted results', () {
      const quotTerm = TQuot(
        TData('Nat', <Term>[]),
        TLam(
          TData('Nat', <Term>[]),
          TLam(
            TData('Nat', <Term>[]),
            TData(
              'Eq',
              [TData('Nat', <Term>[]), TBound(1), TBound(0)],
              levels: [LLevel(0)],
            ),
          ),
        ),
        TType(LLevel(0)),
      );
      final term = TQuotLift(
        const TLam(TData('Nat', <Term>[]), TBound(0)),
        _natCompatProof(const TBound(0)),
      );
      final expectedProp = eval(
        const TPi(quotTerm, _propTerm),
        _natEqCtx().env,
      );
      expect(
        () => check(_natEqCtx(), term, expectedProp),
        throwsA(isA<QuotLiftNeedsTypeResult>()),
      );
      final expectedSProp = eval(const TPi(quotTerm, _spTerm), _spCtx().env);
      expect(
        () => check(_spCtx(), term, expectedSProp),
        throwsA(isA<QuotLiftNeedsTypeResult>()),
      );
    });

    test(
      'Quot.ind rejects SProp results and accepts Prop and SProp carriers',
      () {
        final natCtx = _natEqCtx();
        final quotNat = TQuot(
          const TData('Nat', <Term>[]),
          _natRelTerm(),
          _natSortTerm,
        );
        final spCtx = _spCtx();
        final expectedSP = eval(TPi(quotNat, _spTerm), spCtx.env);
        expect(
          () => check(
            spCtx,
            TQuotInd(
              TLam(quotNat, _spTerm),
              const TLam(TData('Nat', <Term>[]), TConstr('SP', 'sp', [])),
            ),
            expectedSP,
          ),
          throwsA(isA<QuotIndNeedsPropResult>()),
        );

        final quotProp = TQuot(
          _propTerm,
          _constPropRel(_propTerm),
          const TProp(),
        );
        final expectedPropCarrier = eval(TPi(quotProp, _propTerm), natCtx.env);
        expect(
          check(
            natCtx,
            TQuotInd(TLam(quotProp, _propTerm), TLam(_propTerm, _natRefl())),
            expectedPropCarrier,
          ),
          isA<VPi>(),
        );

        final quotSProp = TQuot(
          _spTerm,
          _constPropRel(_spTerm),
          const TSProp(),
        );
        final expectedSPropCarrier = eval(TPi(quotSProp, _propTerm), spCtx.env);
        expect(
          check(
            spCtx,
            TQuotInd(TLam(quotSProp, _propTerm), TLam(_spTerm, _natRefl())),
            expectedSPropCarrier,
          ),
          isA<VPi>(),
        );
      },
    );

    test('quote and evaluation preserve the stored sort on every form', () {
      final env = ENil.withRegistries(
        dataDecls: _natEqDecls(),
        topBindings: const {},
      );
      final qTerm = TQuot(
        const TData('Nat', <Term>[]),
        _natRelTerm(),
        _natSortTerm,
      );
      final qv = eval(qTerm, env) as VQuot;
      expect((qv.sort as VType).level, const LLevel(0));
      final quotedQ = quote(0, qv);
      expect(quotedQ, isA<TQuot>());
      expect((quotedQ as TQuot).sort, _natSortTerm);

      const mkTerm = TQuotMk(TConstr('Nat', 'zero', []), TType(LLevel(0)));
      final mkv = eval(mkTerm, env) as VQuotMk;
      expect((mkv.sort as VType).level, const LLevel(0));
      final quotedMk = quote(0, mkv);
      expect(quotedMk, isA<TQuotMk>());
      expect((quotedMk as TQuotMk).sort, const TType(LLevel(0)));

      final liftTerm = TQuotLift(
        const TLam(TData('Nat', <Term>[]), TBound(0)),
        _natCompatProof(const TBound(0)),
      );
      final lv = eval(liftTerm, env);
      expect(lv, isA<VQuotLift>());
      expect(quote(0, lv), isA<TQuotLift>());

      final soundTerm = TQuotSound(
        const TConstr('Nat', 'zero', []),
        const TConstr('Nat', 'zero', []),
        _natRefl(),
      );
      final sv = eval(soundTerm, env);
      expect(sv, isA<VQuotSound>());
      expect(quote(0, sv), isA<TQuotSound>());

      final indTerm = TQuotInd(
        TLam(qTerm, _propTerm),
        TLam(const TData('Nat', <Term>[]), _natRefl()),
      );
      final iv = eval(indTerm, env);
      expect(iv, isA<VQuotInd>());
      final quotedInd = quote(0, iv);
      expect(quotedInd, isA<TQuotInd>());
      expect((quotedInd as TQuotInd).motive, TLam(qTerm, _propTerm));
    });

    test(
      'opening, closing, substitution, and level walkers preserve sorts',
      () {
        const q = TQuot(TBound(0), TBound(0), TType(LVar(0)));
        final opened = openTerm(q, 'x') as TQuot;
        expect(opened.carrier, const TFree('x'));
        expect(opened.relation, const TFree('x'));
        expect(opened.sort, const TType(LVar(0)));
        expect(closeTerm(opened, 'x'), q);

        const mk = TQuotMk(TBound(0), TProp());
        final openedMk = openTerm(mk, 'y') as TQuotMk;
        expect(openedMk.arg, const TFree('y'));
        expect(openedMk.sort, const TProp());
        expect(closeTerm(openedMk, 'y'), mk);

        const ql = TQuot(TData('Nat', <Term>[]), TProp(), TType(LVar(0)));
        final substituted =
            substituteLevelParams(ql, const [LLevel(2)]) as TQuot;
        expect(substituted.sort, const TType(LLevel(2)));
        expect(substituted.carrier, const TData('Nat', <Term>[]));

        const mkl = TQuotMk(TData('Nat', <Term>[]), TType(LVar(0)));
        expect(
          (substituteLevelParams(mkl, const [LLevel(2)]) as TQuotMk).sort,
          const TType(LLevel(2)),
        );
        expect(
          (mapTermLevels(ql, (_) => const LLevel(3)) as TQuot).sort,
          const TType(LLevel(3)),
        );
        expect(
          (mapTermLevels(mkl, (_) => const LLevel(3)) as TQuotMk).sort,
          const TType(LLevel(3)),
        );

        const metaSort = TQuot(
          TData('Nat', <Term>[]),
          TProp(),
          TType(LMeta(4)),
        );
        expect(termContainsLevelMeta(metaSort), isTrue);
        expect(
          termContainsLevelMeta(
            const TQuotMk(TData('Nat', <Term>[]), TType(LMeta(4))),
          ),
          isTrue,
        );
        expect(termContainsLevelMeta(ql), isFalse);
        expect(mentionsEnclosingBinder(ql), isFalse);
        expect(mentionsEnclosingBinder(q), isTrue);
      },
    );

    test('value substitution preserves quotient sorts', () {
      const q = VQuot(VNeutral(NVar(0)), VProp(), VProp());
      final replaced = substNVar(q, 0, const VNeutral(NVar(5))) as VQuot;
      expect(replaced.carrier, const VNeutral(NVar(5)));
      expect(replaced.sort, isA<VProp>());

      const mk = VQuotMk(VNeutral(NVar(0)), VSProp());
      final replacedMk = substNVar(mk, 0, const VNeutral(NVar(5))) as VQuotMk;
      expect(replacedMk.arg, const VNeutral(NVar(5)));
      expect(replacedMk.sort, isA<VSProp>());

      final multi =
          substNVarsAt(q, {0: const VNeutral(NVar(6))}, 1, const ENil())
              as VQuot;
      expect(multi.carrier, const VNeutral(NVar(6)));
      expect(multi.sort, isA<VProp>());
    });

    test('proof-sorted quotient types classify and skip proof arguments', () {
      final decls = _natEqDecls();
      const propQ = VQuot(VData('Nat', <Value>[]), VProp(), VProp());
      const spropQ = VQuot(VData('Nat', <Value>[]), VProp(), VSProp());
      const typeQ = VQuot(VData('Nat', <Value>[]), VProp(), VType(LLevel(0)));
      expect(isProofSortedType(propQ, decls), isTrue);
      expect(isProofSortedType(spropQ, decls), isTrue);
      expect(isProofSortedType(typeQ, decls), isFalse);

      DataDecl boxQ(Term fieldType) => DataDecl(
        name: 'BoxQ',
        params: const <TelescopeEntry>[],
        indices: const <TelescopeEntry>[],
        sort: const TType(LLevel(0)),
        ctors: [
          CtorDecl(
            dataName: 'BoxQ',
            name: 'boxQ',
            args: [TelescopeEntry('p', fieldType, _span)],
            resultIndices: const <Term>[],
            resultParams: const <Term>[],
            type: const TData('BoxQ', <Term>[]),
            source: _natSource.ctors[0],
            span: _span,
          ),
        ],
        paramsCovariant: const <bool>[],
        source: _natSource,
        span: _span,
      );

      for (final sort in <Term>[const TProp(), const TSProp()]) {
        final fieldType = TQuot(
          const TData('Nat', <Term>[]),
          _natRelTerm(),
          sort,
        );
        final boxDecls = [...decls, boxQ(fieldType)];
        final boxEnv = ENil.withRegistries(
          dataDecls: boxDecls,
          topBindings: const {},
        );
        // The telescope classifier delays an unbound proof argument.
        final value = eval(
          const TConstr('BoxQ', 'boxQ', <Term>[TBound(9)]),
          boxEnv,
        );
        expect((value as VConstr).args.single, isA<VLazy>());
        // Conversion skips the proof-sorted constructor argument.
        expect(
          conv(
            0,
            const VConstr('BoxQ', 'boxQ', <Value>[VType(LLevel(0))]),
            const VConstr('BoxQ', 'boxQ', <Value>[VType(LLevel(1))]),
            dataDecls: boxDecls,
          ),
          isA<ConvOk>(),
        );
      }

      final typeField = TQuot(
        const TData('Nat', <Term>[]),
        _natRelTerm(),
        const TType(LLevel(0)),
      );
      final typeBoxDecls = [...decls, boxQ(typeField)];
      expect(
        conv(
          0,
          const VConstr('BoxQ', 'boxQ', <Value>[VType(LLevel(0))]),
          const VConstr('BoxQ', 'boxQ', <Value>[VType(LLevel(1))]),
          dataDecls: typeBoxDecls,
        ),
        isA<ConvMismatch>(),
      );
    });
  });
}
