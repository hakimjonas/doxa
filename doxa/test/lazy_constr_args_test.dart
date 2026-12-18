/// Delayed proof-sorted constructor arguments.
///
/// The conversion mask skips proof-sorted constructor arguments, so the
/// evaluator delays them instead of computing values that conversion never
/// reads. A consumer that needs the value (a projection of the proof field, a
/// quotation, an application) forces it.
library;

import 'package:doxa/src/env.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/registry.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:test/test.dart';

const DoxaSpan _span = DoxaSpan.synthetic;

SDataKind _dataSource(String name) => SDataKind(
  name,
  const <(String, SExpr?)>[],
  const SExpr(SIdentKind('dummy'), _span),
  const <SCtorDecl>[],
);

SCtorDecl _ctorSource(String name) =>
    SCtorDecl(name, const SExpr(SIdentKind('dummy'), _span), _span);

DataDecl _natDecl() => DataDecl(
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
      source: _ctorSource('zero'),
      span: _span,
    ),
    CtorDecl(
      dataName: 'Nat',
      name: 'succ',
      args: const [TelescopeEntry('n', TData('Nat', <Term>[]), _span)],
      resultIndices: const <Term>[],
      resultParams: const <Term>[],
      type: const TPi(TData('Nat', <Term>[]), TData('Nat', <Term>[])),
      source: _ctorSource('succ'),
      span: _span,
    ),
  ],
  paramsCovariant: const <bool>[],
  source: _dataSource('Nat'),
  span: _span,
);

DataDecl _eqDecl() => DataDecl(
  name: 'Eq',
  params: const [TelescopeEntry('A', TType(LVar(0)), _span)],
  indices: const [
    TelescopeEntry('x', TBound(0), _span),
    TelescopeEntry('y', TBound(0), _span),
  ],
  sort: const TProp(),
  levelParams: const ['u'],
  ctors: [
    CtorDecl(
      dataName: 'Eq',
      name: 'refl',
      args: const <TelescopeEntry>[],
      resultIndices: const [TBound(0), TBound(0)],
      resultParams: const [TBound(1)],
      type: const TData('Eq', <Term>[], levels: [LVar(0)]),
      source: _ctorSource('refl'),
      span: _span,
    ),
  ],
  paramsCovariant: const [true],
  source: _dataSource('Eq'),
  span: _span,
);

/// `data Box: Type { box: (n: Nat) -> (p: Eq Nat zero zero) -> Box }`.
DataDecl _boxDecl() => DataDecl(
  name: 'Box',
  params: const <TelescopeEntry>[],
  indices: const <TelescopeEntry>[],
  sort: const TType(LLevel(0)),
  ctors: [
    CtorDecl(
      dataName: 'Box',
      name: 'box',
      args: const [
        TelescopeEntry('n', TData('Nat', <Term>[]), _span),
        TelescopeEntry(
          'p',
          TData(
            'Eq',
            [
              TData('Nat', <Term>[]),
              TData('Nat', <Term>[]),
              TData('Nat', <Term>[]),
            ],
            levels: [LLevel(0)],
          ),
          _span,
        ),
      ],
      resultIndices: const <Term>[],
      resultParams: const <Term>[],
      type: const TData('Box', <Term>[]),
      source: _ctorSource('box'),
      span: _span,
    ),
  ],
  paramsCovariant: const <bool>[],
  source: _dataSource('Box'),
  span: _span,
);

const Term _zero = TConstr('Nat', 'zero', <Term>[]);
const Term _refl = TConstr('Eq', 'refl', <Term>[], levels: [LLevel(0)]);
const Term _unbound = TBound(9);

Term _box(Term proof) => TConstr('Box', 'box', <Term>[_zero, proof]);

void main() {
  final decls = <DataDecl>[_natDecl(), _eqDecl(), _boxDecl()];
  Env env() => ENil.withRegistries(
    dataDecls: decls,
    topBindings: const <String, TopBindingEntry>{},
  );

  group('the delay', () {
    test('a proof-sorted constructor argument is delayed', () {
      final value = eval(_box(_refl), env()) as VConstr;
      expect(value.args[0], isA<VConstr>());
      expect(value.args[1], isA<VLazy>());
    });

    test('a data argument stays strict', () {
      expect(
        () => eval(const TConstr('Box', 'box', <Term>[_unbound, _refl]), env()),
        throwsA(anything),
      );
    });

    test('projecting a data field does not force the proof', () {
      // The proof term is unbound. A projection of `n` must not evaluate it.
      final value = eval(TProj(_box(_unbound), 'n'), env());
      expect(value, isA<VConstr>());
      expect((value as VConstr).ctorName, 'zero');
    });

    test('projecting the proof field forces it', () {
      final value = eval(TProj(_box(_refl), 'p'), env());
      expect(value, isA<VConstr>());
      expect((value as VConstr).ctorName, 'refl');
    });

    test('projecting a proof that cannot evaluate reports the error', () {
      expect(() => eval(TProj(_box(_unbound), 'p'), env()), throwsA(anything));
    });

    test('quotation forces a delayed proof', () {
      final value = eval(_box(_refl), env()) as VConstr;
      final quoted = quote(0, value.args[1]);
      expect(quoted, isA<TConstr>());
      expect((quoted as TConstr).ctorName, 'refl');
    });

    test('an unclassifiable telescope falls back to strict evaluation', () {
      final value = eval(_box(_refl), const ENil()) as VConstr;
      expect(value.args[1], isA<VConstr>());
      expect(value.args[1], isNot(isA<VLazy>()));
    });

    test('the fallback evaluates an invalid proof and reports the error', () {
      expect(() => eval(_box(_unbound), const ENil()), throwsA(anything));
    });
  });

  group('conversion', () {
    test('skips delayed proof fields without forcing them', () {
      final left = eval(_box(_unbound), env());
      final right = eval(
        const TConstr('Box', 'box', <Term>[_zero, _unbound]),
        env(),
      );
      expect(conv(0, left, right, dataDecls: decls), isA<ConvOk>());
      expect((left as VConstr).args[1], isA<VLazy>());
      expect((right as VConstr).args[1], isA<VLazy>());
    });

    test('compares a delayed proof when the telescope is unavailable', () {
      final left = eval(_box(_refl), const ENil());
      final right = eval(_box(_refl), const ENil());
      expect(conv(0, left, right), isA<ConvOk>());
    });
  });
}
