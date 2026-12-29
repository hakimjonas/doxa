/// Focused tests for per-member mutual recursor conversion and shape selection.
library;

import 'package:doxa_checker/doxa_checker.dart';
import 'package:doxa_checker/src/checker.dart';
import 'package:doxa_checker/src/env.dart';
import 'package:doxa_checker/src/term.dart';
import 'package:doxa_checker/src/value.dart';
import 'package:test/test.dart';

(TMutualRec, List<Term>) _headAndArgs(Artifact artifact, String id) {
  var term =
      artifact.globals.defs.values
          .singleWhere((definition) => definition.id.endsWith('/$id'))
          .body;
  while (term is TLam) {
    term = term.body;
  }
  final args = <Term>[];
  while (term is TApp) {
    args.insert(0, term.arg);
    term = term.fn;
  }
  if (term is! TMutualRec) {
    throw StateError('$id does not contain a mutual recursor head');
  }
  return (term, args);
}

TMutualRec? _findMutual(Term term) {
  if (term is TMutualRec) return term;
  if (term is TApp) {
    return _findMutual(term.fn) ?? _findMutual(term.arg);
  }
  if (term is TLam) return _findMutual(term.body);
  return null;
}

Value _eval(Term term, Globals globals) =>
    eval(term, Env(const <Value>[], globals));

Ctx _ctx(Globals globals, int level) {
  final locals = [
    for (var i = 0; i < level; i++) VNeutral(NVar(i), const <Value>[]),
  ];
  return Ctx(
    List<Value>.generate(level, (_) => const VType(LConst(0))),
    locals,
    globals,
  );
}

Value _stuck(TMutualRec head, Globals globals, int count) {
  var value = _eval(head, globals);
  for (var i = 0; i < count; i++) {
    value = apply(value, VNeutral(NVar(i), const <Value>[]));
  }
  return value;
}

Term _applicationHead(Term term) {
  var current = term;
  while (current is TApp) {
    current = current.fn;
  }
  return current;
}

int _applicationCount(Term term) {
  var count = 0;
  var current = term;
  while (current is TApp) {
    count++;
    current = current.fn;
  }
  return count;
}

Term _nat(int n) {
  var value = const TConstr('mutual_per_member/Nat', 'zero', <Term>[]);
  for (var i = 0; i < n; i++) {
    value = TConstr('mutual_per_member/Nat', 'succ', <Term>[value]);
  }
  return value;
}

Value _applyHead(TMutualRec head, List<Value> spine, Globals globals) {
  var value = _eval(head, globals);
  for (final argument in spine) {
    value = apply(value, argument);
  }
  return value;
}

List<Value> _fixtureSpine(String id, Globals globals) {
  final args =
      _headAndArgs(
        loadArtifact('test/fixtures/mutual_per_member.export.json'),
        id,
      ).$2;
  final spine = <Value>[for (final arg in args.take(7)) _eval(arg, globals)];
  if (id == 'dCount') {
    spine.add(_eval(const TData('mutual_per_member/Nat', <Term>[]), globals));
    spine.add(_eval(_nat(0), globals));
    spine.add(_eval(const TTop('mutual_per_member/dZero'), globals));
  } else {
    spine.add(_eval(_nat(0), globals));
    spine.add(_eval(_nat(0), globals));
    spine.add(_eval(const TTop('mutual_per_member/fZero'), globals));
  }
  return spine;
}

int _lambdaCount(Value value) {
  var count = 0;
  var current = value;
  while (current is VLam) {
    current = current.body.apply(VNeutral(NVar(count), const <Value>[]));
    count++;
  }
  return count;
}

Value _constantFunction(Value result, int arity) {
  var current = result;
  for (var i = 0; i < arity; i++) {
    final body = current;
    current = VLam(const VType(LConst(0)), FnClosure((_) => body));
  }
  return current;
}

DataDecl _shapeData(String name, List<TelescopeEntry> params) => DataDecl(
  id: 'test/$name',
  module: 'test',
  params: params,
  indices: const <TelescopeEntry>[],
  sort: const TType(LConst(0)),
  ctors: const <CtorDecl>[],
  paramsCovariant: [for (final _ in params) false],
  fieldNames: [for (final param in params) param.name ?? ''],
);

Value _shapeType(List<DataDecl> block, int memberIndex) {
  loadArtifact('test/fixtures/mutual_per_member.export.json');
  return mutualRecursorType(
    block,
    memberIndex,
    List<Term?>.filled(block.length, null),
  );
}

Term _firstDomain(Value type) {
  final quoted = quote(type, 0);
  if (quoted is! TPi) throw StateError('expected a Pi type: $quoted');
  return quoted.domain;
}

Term _nestedDomain(Value type) {
  final quoted = quote(type, 0);
  if (quoted is! TPi || quoted.codomain is! TPi) {
    throw StateError('expected two Pi binders: $quoted');
  }
  final secondDomain = (quoted.codomain as TPi).domain;
  if (secondDomain is! TPi) {
    throw StateError('expected a Pi second domain: $secondDomain');
  }
  return secondDomain.domain;
}

void main() {
  test(
    'stuck per-member neutrals quote and convert at partial and saturated spines',
    () {
      final artifact = loadArtifact(
        'test/fixtures/mutual_per_member.export.json',
      );
      final globals = artifact.globals;
      for (final id in ['dCount', 'fCount']) {
        final head = _headAndArgs(artifact, id).$1;
        for (final count in [3, 10]) {
          final value = _stuck(head, globals, count);
          final independent = _stuck(head, globals, count);
          expect(conv(_ctx(globals, count), value, value), isTrue);
          expect(conv(_ctx(globals, count), value, independent), isTrue);
          final quoted = quote(value, count);
          final quotedHead = _applicationHead(quoted);
          expect(quotedHead, isA<TMutualRec>());
          final mutual = quotedHead as TMutualRec;
          expect(mutual.members, head.members);
          expect(mutual.member, head.member);
          expect(mutual.levels, head.levels);
          expect(_applicationCount(quoted), count);
        }
      }
    },
  );

  test(
    'stuck mutual heads reject different members and ordinary recursors',
    () {
      final artifact = loadArtifact(
        'test/fixtures/mutual_per_member.export.json',
      );
      final globals = artifact.globals;
      final dHead = _headAndArgs(artifact, 'dCount').$1;
      final fHead = _headAndArgs(artifact, 'fCount').$1;
      final dValue = _stuck(dHead, globals, 3);
      final fValue = _stuck(fHead, globals, 3);
      expect(conv(_ctx(globals, 3), dValue, fValue), isFalse);

      const branches = ['dbase', 'dsibling', 'dpi', 'fbase', 'fsibling'];
      const members = ['mutual_per_member/D', 'mutual_per_member/F'];
      const mutual = NMutualRec(members, 'mutual_per_member/D', [
        null,
        null,
      ], branches);
      const differentMembers = NMutualRec(
        ['mutual_per_member/F', 'mutual_per_member/D'],
        'mutual_per_member/D',
        [null, null],
        branches,
      );
      const differentLevels = NMutualRec(
        members,
        'mutual_per_member/D',
        [null, null],
        branches,
        levels: [LConst(1)],
      );
      const withLevelZero = NMutualRec(
        members,
        'mutual_per_member/D',
        [null, null],
        branches,
        levels: [LConst(0)],
      );
      const ordinary = NRec('mutual_per_member/D', null, branches);
      final ctx = _ctx(globals, 0);
      expect(
        conv(
          ctx,
          const VNeutral(mutual, <Value>[]),
          const VNeutral(differentMembers, <Value>[]),
        ),
        isFalse,
      );
      expect(
        conv(
          ctx,
          const VNeutral(withLevelZero, <Value>[]),
          const VNeutral(differentLevels, <Value>[]),
        ),
        isFalse,
      );
      expect(
        conv(
          ctx,
          const VNeutral(ordinary, <Value>[]),
          const VNeutral(mutual, <Value>[]),
        ),
        isFalse,
      );
    },
  );

  test('shared mutual neutrals still convert', () {
    final artifact = loadArtifact('test/fixtures/mutual_block.export.json');
    final globals = artifact.globals;
    final head =
        _findMutual(
          globals.defs.values
              .singleWhere((definition) => definition.id.endsWith('/treePSize'))
              .body,
        )!;
    final value = _eval(head, globals);
    expect(value, isA<VNeutral>());
    expect(conv(_ctx(globals, 0), value, value), isTrue);
  });

  test(
    'per-member spines stay partial, reduce when saturated, and apply extras',
    () {
      final artifact = loadArtifact(
        'test/fixtures/mutual_per_member.export.json',
      );
      final globals = artifact.globals;
      for (final id in ['dCount', 'fCount']) {
        final head = _headAndArgs(artifact, id).$1;
        final spine = _fixtureSpine(id, globals);
        final partial = _applyHead(head, spine.take(9).toList(), globals);
        expect(partial, isA<VNeutral>());
        expect((partial as VNeutral).args, hasLength(9));

        final reduced = _applyHead(head, spine, globals);
        expect(quote(reduced, 0), _nat(0));

        final methods = spine.sublist(2, 7);
        final scrutinee = spine.last as VConstr;
        final branch = head.branches.indexOf(scrutinee.ctorName);
        final arity = _lambdaCount(methods[branch]);
        final identity = VLam(
          const VType(LConst(0)),
          FnClosure((value) => value),
        );
        methods[branch] = _constantFunction(identity, arity);
        final altered = [...spine.take(2), ...methods, ...spine.sublist(7)];
        final function = _applyHead(head, altered, globals);
        final extra = _eval(_nat(1), globals);
        expect(quote(apply(function, extra), 0), _nat(1));
      }
    },
  );

  test('shape predicate compares parameter type implicit flags', () {
    const explicitPi = TPi(TType(LConst(0)), TType(LConst(1)), implicit: false);
    const implicitPi = TPi(TType(LConst(0)), TType(LConst(1)), implicit: true);
    final explicit = _shapeData('Explicit', [
      const TelescopeEntry('A', explicitPi),
    ]);
    final implicit = _shapeData('Implicit', [
      const TelescopeEntry('A', implicitPi),
    ]);
    // The second motive's parameter is still a Pi type in the per-member
    // shape; a shared shape would expose the motive result's data domain.
    expect(_nestedDomain(_shapeType([explicit, implicit], 0)), isA<TPi>());

    final sharedA = _shapeData('SharedA', [
      const TelescopeEntry('A', explicitPi),
    ]);
    final sharedB = _shapeData('SharedB', [
      const TelescopeEntry('A', explicitPi),
    ]);
    expect(_nestedDomain(_shapeType([sharedA, sharedB], 0)), isA<TData>());

    final entryExplicit = _shapeData('EntryExplicit', [
      const TelescopeEntry('A', TType(LConst(0)), implicit: false),
    ]);
    final entryImplicit = _shapeData('EntryImplicit', [
      const TelescopeEntry('A', TType(LConst(0)), implicit: true),
    ]);
    expect(
      _firstDomain(_shapeType([entryExplicit, entryImplicit], 0)),
      isA<TType>(),
    );
  });

  test(
    'shape predicate selects per-member form for every head after any mismatch',
    () {
      const parameter = TelescopeEntry('A', TType(LConst(0)));
      final first = _shapeData('First', [parameter]);
      final second = _shapeData('Second', [parameter]);
      final third = _shapeData('Third', [
        const TelescopeEntry('A', TType(LConst(1))),
      ]);
      final block = [first, second, third];
      for (var i = 0; i < block.length; i++) {
        expect(_firstDomain(_shapeType(block, i)), isA<TPi>());
      }
    },
  );

  test('shape predicate preserves shared telescopes', () {
    const parameter = TelescopeEntry('A', TType(LConst(0)));
    final first = _shapeData('SharedFirst', [parameter]);
    final second = _shapeData('SharedSecond', [parameter]);
    expect(_firstDomain(_shapeType([first, second], 0)), isA<TType>());
  });
}
