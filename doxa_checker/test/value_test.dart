/// Evaluation, proof-field, conversion, and quoting regressions.
library;

import 'package:doxa_checker/src/checker.dart';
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
      term = TLam(const TType(LConst(0)), term);
    }
    for (var i = 0; i < depth; i++) {
      term = TApp(term, const TType(LConst(0)));
    }
    final value = eval(term, Env(const <Value>[], globals));
    expect(value, isA<VType>());
    expect((value as VType).level, const LConst(0));
  });

  test('a Prop-sorted constructor field is lazy', () {
    final globals = _proofGlobals();
    final value =
        eval(
              const TConstr('test/Box', 'mk', <Term>[
                TConstr('test/Nat', 'zero', <Term>[]),
                TTop('missing'),
              ]),
              Env(const <Value>[], globals),
            )
            as VConstr;
    expect(value.args[1], isA<VProof>());

    final fnValue =
        eval(
              const TConstr('test/FnBox', 'mk', <Term>[
                TLam(
                  TData('test/Nat', <Term>[]),
                  TConstr('test/Eq', 'refl', <Term>[
                    TData('test/Nat', <Term>[]),
                    TBound(0),
                    TBound(0),
                  ]),
                  implicit: false,
                ),
              ]),
              Env(const <Value>[], globals),
            )
            as VConstr;
    expect(fnValue.args[0], isA<VProof>());
    final applied = apply(
      fnValue.args[0],
      const VConstr('test/Nat', 'zero', <Value>[]),
    );
    expect(applied, isA<VConstr>());
  });

  test('proof fields are irrelevant to conversion', () {
    final globals = _proofGlobals();
    final env = Env(const <Value>[], globals);
    VConstr box(Term proof, {bool other = false}) {
      final n =
          other
              ? const TConstr('test/Nat', 'succ', <Term>[
                TConstr('test/Nat', 'zero', <Term>[]),
              ])
              : const TConstr('test/Nat', 'zero', <Term>[]);
      return eval(TConstr('test/Box', 'mk', <Term>[n, proof]), env) as VConstr;
    }

    final a = box(const TTop('proofA'));
    final b = box(const TTop('proofB'));
    expect(a.args[1], isA<VProof>());
    expect(b.args[1], isA<VProof>());
    final ctx = Ctx(const <Value>[], const <Value>[], globals);
    expect(conv(ctx, a.args[1], b.args[1]), isTrue);
    expect(conv(ctx, a, b), isTrue);
    expect(conv(ctx, a, box(const TTop('proofA'), other: true)), isFalse);
  });

  test('an SProp-sorted constructor field is lazy', () {
    final globals = _proofGlobals();
    final value =
        eval(
              const TConstr('test/SBox', 'mkS', <Term>[TTop('missing')]),
              Env(const <Value>[], globals),
            )
            as VConstr;
    expect(value.args[0], isA<VProof>());
  });

  test('a Pi with an SProp codomain is SProp-sorted', () {
    final globals = _proofGlobals();
    final env = Env(const <Value>[], globals);
    final value = eval(
      const TPi(
        TData('test/Nat', <Term>[]),
        TData('test/ProofS', <Term>[]),
        implicit: false,
      ),
      env,
    );
    expect(proofSortOf(globals, 0, value), ProofSort.sprop);
    final ctx = Ctx(const <Value>[], const <Value>[], globals);
    expect(inferValueType(ctx, value), isA<VSProp>());
  });

  test('two SProp proof values convert under strict irrelevance', () {
    final globals = _proofGlobals();
    final env = Env(const <Value>[], globals);
    final a =
        eval(const TConstr('test/ProofS', 'proofS', <Term>[]), env) as VConstr;
    final b =
        eval(const TConstr('test/ProofS', 'otherS', <Term>[]), env) as VConstr;
    final ctx = Ctx(const <Value>[], const <Value>[], globals);
    expect(conv(ctx, a, b), isTrue);
  });

  test('a Prop proof and an SProp proof do not convert', () {
    final globals = _proofGlobals();
    final env = Env(const <Value>[], globals);
    final prop =
        eval(
              const TConstr('test/Eq', 'refl', <Term>[
                TData('test/Nat', <Term>[]),
                TConstr('test/Nat', 'zero', <Term>[]),
                TConstr('test/Nat', 'zero', <Term>[]),
              ]),
              env,
            )
            as VConstr;
    final sprop =
        eval(const TConstr('test/ProofS', 'proofS', <Term>[]), env) as VConstr;
    final ctx = Ctx(const <Value>[], const <Value>[], globals);
    expect(inferValueType(ctx, prop), isA<VData>());
    expect(proofSortOf(globals, 0, inferValueType(ctx, prop)!), ProofSort.prop);
    expect(
      proofSortOf(globals, 0, inferValueType(ctx, sprop)!),
      ProofSort.sprop,
    );
    expect(conv(ctx, prop, sprop), isFalse);
    expect(conv(ctx, sprop, prop), isFalse);
  });

  test('the constructor mask skips an SProp-sorted field', () {
    final globals = _proofGlobals();
    final ctx = Ctx(const <Value>[], const <Value>[], globals);
    const a = VConstr('test/SBox', 'mkS', <Value>[
      VNeutral(NTop('a'), <Value>[]),
    ]);
    const b = VConstr('test/SBox', 'mkS', <Value>[
      VNeutral(NTop('b'), <Value>[]),
    ]);
    expect(conv(ctx, a, b), isTrue);

    // Control: a Type-sorted field is still compared.
    const c = VConstr('test/Box', 'mk', <Value>[
      VNeutral(NTop('a'), <Value>[]),
      VNeutral(NTop('p'), <Value>[]),
    ]);
    const d = VConstr('test/Box', 'mk', <Value>[
      VNeutral(NTop('b'), <Value>[]),
      VNeutral(NTop('p'), <Value>[]),
    ]);
    expect(conv(ctx, c, d), isFalse);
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

Globals _proofGlobals() {
  const nat = DataDecl(
    id: 'test/Nat',
    module: 'test',
    params: <TelescopeEntry>[],
    indices: <TelescopeEntry>[],
    sort: TType(LConst(0)),
    ctors: [
      CtorDecl(
        dataName: 'test/Nat',
        name: 'zero',
        args: <TelescopeEntry>[],
        resultIndices: <Term>[],
        resultParams: <Term>[],
        type: TData('test/Nat', <Term>[]),
      ),
    ],
    paramsCovariant: <bool>[],
    fieldNames: <String>[],
  );
  const eq = DataDecl(
    id: 'test/Eq',
    module: 'test',
    params: <TelescopeEntry>[TelescopeEntry('A', TType(LConst(0)))],
    indices: <TelescopeEntry>[
      TelescopeEntry(null, TBound(0)),
      TelescopeEntry(null, TBound(0)),
    ],
    sort: TProp(),
    ctors: <CtorDecl>[],
    paramsCovariant: <bool>[true],
    fieldNames: <String>[],
  );
  const eqType = TData('test/Eq', <Term>[
    TData('test/Nat', <Term>[]),
    TData('test/Nat', <Term>[]),
    TData('test/Nat', <Term>[]),
  ]);
  const box = DataDecl(
    id: 'test/Box',
    module: 'test',
    params: <TelescopeEntry>[],
    indices: <TelescopeEntry>[],
    sort: TType(LConst(0)),
    ctors: [
      CtorDecl(
        dataName: 'test/Box',
        name: 'mk',
        args: <TelescopeEntry>[
          TelescopeEntry('n', TData('test/Nat', <Term>[])),
          TelescopeEntry('p', eqType),
        ],
        resultIndices: <Term>[],
        resultParams: <Term>[],
        type: TData('test/Box', <Term>[]),
      ),
    ],
    paramsCovariant: <bool>[],
    fieldNames: <String>['n', 'p'],
  );
  const fnType = TPi(
    TData('test/Nat', <Term>[]),
    TData('test/Eq', <Term>[TData('test/Nat', <Term>[]), TBound(0), TBound(0)]),
    implicit: false,
  );
  const fnBox = DataDecl(
    id: 'test/FnBox',
    module: 'test',
    params: <TelescopeEntry>[],
    indices: <TelescopeEntry>[],
    sort: TType(LConst(0)),
    ctors: [
      CtorDecl(
        dataName: 'test/FnBox',
        name: 'mk',
        args: <TelescopeEntry>[TelescopeEntry('f', fnType)],
        resultIndices: <Term>[],
        resultParams: <Term>[],
        type: TData('test/FnBox', <Term>[]),
      ),
    ],
    paramsCovariant: <bool>[],
    fieldNames: <String>['f'],
  );
  const proofSort = DataDecl(
    id: 'test/ProofS',
    module: 'test',
    params: <TelescopeEntry>[],
    indices: <TelescopeEntry>[],
    sort: TSProp(),
    ctors: [
      CtorDecl(
        dataName: 'test/ProofS',
        name: 'proofS',
        args: <TelescopeEntry>[],
        resultIndices: <Term>[],
        resultParams: <Term>[],
        type: TData('test/ProofS', <Term>[]),
      ),
      CtorDecl(
        dataName: 'test/ProofS',
        name: 'otherS',
        args: <TelescopeEntry>[],
        resultIndices: <Term>[],
        resultParams: <Term>[],
        type: TData('test/ProofS', <Term>[]),
      ),
    ],
    paramsCovariant: <bool>[],
    fieldNames: <String>[],
  );
  const sbox = DataDecl(
    id: 'test/SBox',
    module: 'test',
    params: <TelescopeEntry>[],
    indices: <TelescopeEntry>[],
    sort: TType(LConst(0)),
    ctors: [
      CtorDecl(
        dataName: 'test/SBox',
        name: 'mkS',
        args: <TelescopeEntry>[
          TelescopeEntry('p', TData('test/ProofS', <Term>[])),
        ],
        resultIndices: <Term>[],
        resultParams: <Term>[],
        type: TData('test/SBox', <Term>[]),
      ),
    ],
    paramsCovariant: <bool>[],
    fieldNames: <String>['p'],
  );
  return Globals(
    defs: const <String, TopDef>{},
    data: {
      'test/Nat': nat,
      'test/Eq': eq,
      'test/Box': box,
      'test/FnBox': fnBox,
      'test/ProofS': proofSort,
      'test/SBox': sbox,
    },
    ctors: {
      'test/Nat': {'zero': nat.ctors.single},
      'test/Box': {'mk': box.ctors.single},
      'test/FnBox': {'mk': fnBox.ctors.single},
      'test/ProofS': {
        'proofS': proofSort.ctors[0],
        'otherS': proofSort.ctors[1],
      },
      'test/SBox': {'mkS': sbox.ctors.single},
    },
    groups: const <String, Group>{},
  );
}
