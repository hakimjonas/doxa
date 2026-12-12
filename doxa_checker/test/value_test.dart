/// Evaluation and quoting regressions for the checker's term encoding.
library;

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
      term = TLam(const TType(0), term);
    }
    for (var i = 0; i < depth; i++) {
      term = TApp(term, const TType(0));
    }
    final value = eval(term, Env(const <Value>[], globals));
    expect(value, isA<VType>());
    expect((value as VType).level, 0);
  });

  test('a Prop-sorted constructor field is lazy', () {
    const nat = DataDecl(
      id: 'test/Nat',
      module: 'test',
      params: <TelescopeEntry>[],
      indices: <TelescopeEntry>[],
      sort: TType(0),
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
      params: <TelescopeEntry>[TelescopeEntry('A', TType(0))],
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
      sort: TType(0),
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
      TData('test/Eq', <Term>[
        TData('test/Nat', <Term>[]),
        TBound(0),
        TBound(0),
      ]),
      implicit: false,
    );
    const fnBox = DataDecl(
      id: 'test/FnBox',
      module: 'test',
      params: <TelescopeEntry>[],
      indices: <TelescopeEntry>[],
      sort: TType(0),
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
    final globals = Globals(
      defs: const <String, TopDef>{},
      data: {
        'test/Nat': nat,
        'test/Eq': eq,
        'test/Box': box,
        'test/FnBox': fnBox,
      },
      ctors: {
        'test/Nat': {'zero': nat.ctors.single},
        'test/Box': {'mk': box.ctors.single},
        'test/FnBox': {'mk': fnBox.ctors.single},
      },
      groups: const <String, Group>{},
    );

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
