/// Postponed constraints: store, snapshot/restore, retry, and boundary
/// diagnostics.
library;

import 'package:doxa/src/check.dart';
import 'package:doxa/src/ctx.dart';
import 'package:doxa/src/elab.dart';
import 'package:doxa/src/env.dart';
import 'package:doxa/src/eval.dart';
import 'package:doxa/src/meta.dart';
import 'package:doxa/src/parse.dart';
import 'package:doxa/src/report.dart';
import 'package:doxa/src/source.dart';
import 'package:doxa/src/surface.dart';
import 'package:doxa/src/term.dart';
import 'package:doxa/src/value.dart';
import 'package:rumil/rumil.dart';
import 'package:test/test.dart';

/// Parse a program, asserting success.
SProgram _pp(String input) {
  final r = parseProgram(input);
  if (r is Success<ParseError, SProgram>) return r.value;
  if (r is Partial<ParseError, SProgram>) return r.value;
  fail('parse failed: $r');
}

void main() {
  group('Postponed constraints', () {
    test('non-pattern spine with unsolved meta returns ConvPostponed', () {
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
      final left = VNeutral(NApp(NMeta(m), VNeutral(NMeta(k))));
      final result = conv(
        1,
        left,
        const VNeutral(NVar(0)),
        metas: metas,
        span: const DoxaSpan(5, 9),
      );
      expect(result, isA<ConvPostponed>());
      expect(result.isOk, isFalse);
      expect(metas.constraints, hasLength(1));
      final c = metas.constraints.single as TermPostponedConstraint;
      expect(c.id, 0);
      expect(c.kind, PostponedConstraintKind.deferredPatternProblem);
      expect(c.state, PostponedConstraintState.pending);
      expect(c.origin, const DoxaSpan(5, 9));
      expect(c.unsolvedMetaIds, contains(k));
      expect(c.leftTerm, isNotNull);
      expect(c.rightTerm, isNotNull);
      expect(c.reason, contains('non-pattern'));
    });

    test('constraint resolves after the blocking meta is solved', () {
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
      final left = VNeutral(NApp(NMeta(m), VNeutral(NMeta(k))));
      final result = conv(1, left, const VNeutral(NVar(0)), metas: metas);
      expect(result, isA<ConvPostponed>());
      expect(metas.constraints, hasLength(1));

      // Solving ?k to the binder itself turns the spine into the distinct
      // variable x0; the drain retries and solves ?m.
      metas.solve(k, const TBound(0));
      expect(metas.constraints, isEmpty);
      expect(metas.isSolved(m), isTrue);
      expect(metas.solutionOf(m), const TLam(TType(LLevel(0)), TBound(0)));
    });

    test('a definite mismatch after retry becomes a normal TypeMismatch', () {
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
      final left = VNeutral(NApp(NMeta(m), VNeutral(NMeta(k))));
      conv(
        1,
        left,
        const VNeutral(NVar(0)),
        metas: metas,
        span: const DoxaSpan(30, 34),
      );
      // Solving ?k to a rigid sort makes the spine permanently non-pattern.
      metas.solve(k, const TType(LLevel(0)));
      final c = metas.constraints.single as TermPostponedConstraint;
      expect(c.state, PostponedConstraintState.failed);
      expect(metas.isSolved(m), isFalse);

      final decl = (
        bindings: <TopBinding>[
          const TopBinding(
            name: 'x',
            type: TType(LLevel(1)),
            term: TType(LLevel(0)),
            span: DoxaSpan(50, 55),
          ),
        ],
        dataDecls: const <DataDecl>[],
        corecursiveGroup: null,
        prescopeBindings: false,
        metas: metas,
        classRegistry: const <String, ClassInfo>{},
        namespaceBindings: const <String, Set<String>>{},
      );
      expect(
        () => checkDeclResult(TopEnv.empty, decl),
        throwsA(
          isA<TypeMismatch>().having(
            (e) => e.span,
            'span',
            const DoxaSpan(30, 34),
          ),
        ),
      );
    });

    test('pending constraint rejects at declaration boundary with origin', () {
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
      final left = VNeutral(NApp(NMeta(m), VNeutral(NMeta(k))));
      conv(
        1,
        left,
        const VNeutral(NVar(0)),
        metas: metas,
        span: const DoxaSpan(10, 14),
      );
      final env = TopEnv.empty;
      final decl = (
        bindings: <TopBinding>[
          const TopBinding(
            name: 'x',
            type: TType(LLevel(1)),
            term: TType(LLevel(0)),
            span: DoxaSpan(40, 45),
          ),
        ],
        dataDecls: const <DataDecl>[],
        corecursiveGroup: null,
        prescopeBindings: false,
        metas: metas,
        classRegistry: const <String, ClassInfo>{},
        namespaceBindings: const <String, Set<String>>{},
      );
      late UnsolvedPostponedConstraint caught;
      try {
        checkDeclResult(env, decl);
        fail('expected UnsolvedPostponedConstraint');
      } on UnsolvedPostponedConstraint catch (e) {
        caught = e;
      }
      expect(caught.kind, PostponedConstraintKind.deferredPatternProblem);
      expect(caught.left, isNotEmpty);
      expect(caught.right, isNotEmpty);
      expect(caught.unsolvedMetaIds, contains(k));
      expect(caught.span, const DoxaSpan(10, 14));
      // Innermost span is preserved by withSpan.
      expect(
        caught.withSpan(const DoxaSpan(90, 99)).span,
        const DoxaSpan(10, 14),
      );
      final report = reportElabError(
        SourceFile(filename: 'tutorial.doxa', text: ' ' * 100),
        caught,
      );
      expect(report, contains('unsolved postponed constraint'));
      expect(report, contains('deferred pattern problem'));
      expect(report, isNot(contains('tactic failed')));
      // The declaration did not enter any environment via checkDeclResult.
      expect(env.bindings, isEmpty);
    });

    test('pending diagnostic chooses the first constraint by id', () {
      final metas = MetaContext();
      PostponedConstraint make(int id, Term left, Term right) =>
          DeferredPatternProblem(
            id: id,
            origin: DoxaSpan(id * 10, id * 10 + 1),
            reason: 'manual',
            level: 0,
            localCtx: const CNil(),
            unsolvedMetaIds: const <int>[],
            leftTerm: left,
            rightTerm: right,
            leftValue: const VType(LLevel(0)),
            rightValue: const VType(LLevel(0)),
            metaId: id,
            spine: const <Value>[],
            spineTerms: const <Term>[],
          );

      final id0 = metas.allocateConstraintId();
      metas.addConstraint(
        make(id0, const TType(LLevel(0)), const TType(LLevel(1))),
      );
      final id1 = metas.allocateConstraintId();
      metas.addConstraint(
        make(id1, const TType(LLevel(2)), const TType(LLevel(3))),
      );
      expect(id0, 0);
      expect(id1, 1);
      final decl = (
        bindings: <TopBinding>[
          const TopBinding(
            name: 'x',
            type: TType(LLevel(1)),
            term: TType(LLevel(0)),
            span: DoxaSpan(70, 75),
          ),
        ],
        dataDecls: const <DataDecl>[],
        corecursiveGroup: null,
        prescopeBindings: false,
        metas: metas,
        classRegistry: const <String, ClassInfo>{},
        namespaceBindings: const <String, Set<String>>{},
      );
      expect(
        () => checkDeclResult(TopEnv.empty, decl),
        throwsA(
          isA<UnsolvedPostponedConstraint>()
              .having((e) => e.span, 'span', const DoxaSpan(0, 1))
              .having((e) => e.left, 'left', 'Type')
              .having((e) => e.right, 'right', 'Type 1'),
        ),
      );
    });

    test('a pending constraint without origin falls back to binding span', () {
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
      final left = VNeutral(NApp(NMeta(m), VNeutral(NMeta(k))));
      conv(1, left, const VNeutral(NVar(0)), metas: metas);
      final decl = (
        bindings: <TopBinding>[
          const TopBinding(
            name: 'x',
            type: TType(LLevel(1)),
            term: TType(LLevel(0)),
            span: DoxaSpan(70, 75),
          ),
        ],
        dataDecls: const <DataDecl>[],
        corecursiveGroup: null,
        prescopeBindings: false,
        metas: metas,
        classRegistry: const <String, ClassInfo>{},
        namespaceBindings: const <String, Set<String>>{},
      );
      expect(
        () => checkDeclResult(TopEnv.empty, decl),
        throwsA(
          isA<UnsolvedPostponedConstraint>().having(
            (e) => e.span,
            'span',
            const DoxaSpan(70, 75),
          ),
        ),
      );
    });

    test('snapshot and restore cover constraints', () {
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
      final left = VNeutral(NApp(NMeta(m), VNeutral(NMeta(k))));
      final initial = metas.snapshot();
      conv(1, left, const VNeutral(NVar(0)), metas: metas);
      expect(metas.constraints, hasLength(1));
      final withConstraint = metas.snapshot();
      final id = metas.constraints.single.id;

      metas.solve(k, const TBound(0));
      expect(metas.constraints, isEmpty);
      expect(metas.isSolved(m), isTrue);

      metas.restore(withConstraint);
      expect(metas.isSolved(m), isFalse);
      expect(metas.isSolved(k), isFalse);
      expect(metas.constraints, hasLength(1));
      expect(metas.constraints.single.id, id);
      expect(metas.constraints.single.state, PostponedConstraintState.pending);

      metas.restore(initial);
      expect(metas.constraints, isEmpty);
      expect(metas.nextConstraintId, initial.nextConstraintId);
    });

    test('constraint ids and retry order are deterministic', () {
      final metas = MetaContext();
      final log = <int>[];
      PostponedConstraint make(int id, ConstraintRetryOutcome Function() r) {
        final c = DeferredUnificationEquation(
          id: id,
          origin: null,
          reason: 'test',
          level: 0,
          localCtx: const CNil(),
          unsolvedMetaIds: const <int>[],
          leftTerm: const TType(LLevel(0)),
          rightTerm: const TType(LLevel(0)),
          leftValue: const VType(LLevel(0)),
          rightValue: const VType(LLevel(0)),
        );
        c.retry = () {
          log.add(id);
          return r();
        };
        return c;
      }

      final id0 = metas.allocateConstraintId();
      final c0 = make(id0, () => ConstraintRetryOutcome.pending);
      metas.addConstraint(c0);
      final id1 = metas.allocateConstraintId();
      final c1 = make(id1, () => ConstraintRetryOutcome.solved);
      metas.addConstraint(c1);
      expect(id0, 0);
      expect(id1, 1);
      expect(log, [0, 0, 1, 0]);
      expect(metas.constraints.map((c) => c.id).toList(), [0]);
      metas.drainConstraints();
      expect(log, [0, 0, 1, 0, 0]);
    });

    test('permanent non-pattern spine is a mismatch with no constraint', () {
      final metas = MetaContext();
      final id = metas.freshTermMeta(const VType(LLevel(1)), const CNil());
      final base = eval(TMeta(id), const ENil());
      // ?0 x0 x0 ≡ Type 0: duplicate variable, no unsolved meta can fix it.
      final applied = apply(
        apply(base, const VNeutral(NVar(0))),
        const VNeutral(NVar(0)),
      );
      final r = conv(1, applied, const VType(LLevel(0)), metas: metas);
      expect(r, isA<ConvMismatch>());
      expect(metas.constraints, isEmpty);
      expect(metas.isSolved(id), isFalse);
    });

    test('a successful tactic block leaves no pending constraints', () {
      final r = parseProgram('''
val id : (A: Type) -> A -> A := by { intro A; intro x; exact x }
''');
      final program = (r as Success<ParseError, SProgram>).value;
      final produced = elabDecl(TopEnv.empty, program.decls.single);
      expect(produced.metas, isNotNull);
      expect(produced.metas!.constraints, isEmpty);
      final bindings = checkDeclResult(TopEnv.empty, produced);
      expect(bindings.single.name, 'id');
      expect(produced.metas!.constraints, isEmpty);
    });

    test('a deferred typeclass constraint survives snapshot and restore', () {
      final metas = MetaContext();
      final id = metas.allocateConstraintId();
      final constraint = DeferredTypeclassObligation(
        id: id,
        origin: const DoxaSpan(5, 9),
        unsolvedMetaIds: const <int>[3],
        className: 'C',
        goalTerm: const TData('C', <Term>[TMeta(3)]),
        level: 0,
        localCtx: const CNil(),
        placeholderMetaId: 2,
        localNames: const <String>['x'],
      );
      metas.addConstraint(constraint);
      expect(metas.constraints, hasLength(1));
      expect(
        constraint.kind,
        PostponedConstraintKind.deferredTypeclassObligation,
      );
      expect(constraint.id, id);
      expect(constraint.state, PostponedConstraintState.pending);
      final pendingSnapshot = metas.snapshot();
      expect(
        pendingSnapshot.constraintStates[id],
        PostponedConstraintState.pending,
      );

      constraint.state = PostponedConstraintState.failed;
      constraint.failure = const NoInstanceFound('C', 'Nat', DoxaSpan(5, 9));
      final failedSnapshot = metas.snapshot();
      expect(
        failedSnapshot.constraintStates[id],
        PostponedConstraintState.failed,
      );

      metas.restore(pendingSnapshot);
      expect(metas.constraints, hasLength(1));
      expect(metas.constraints.single.id, id);
      expect(metas.constraints.single.state, PostponedConstraintState.pending);
      expect(constraint.failure, isNull);

      constraint.state = PostponedConstraintState.failed;
      constraint.failure = const NoInstanceFound('C', 'Nat', DoxaSpan(5, 9));
      metas.restore(failedSnapshot);
      expect(metas.constraints.single.id, id);
      expect(metas.constraints.single.state, PostponedConstraintState.pending);
      expect(constraint.failure, isNull);
    });

    test('a pending typeclass obligation rejects before registration', () {
      const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Tag[A: Type] {
  fun tag(): Nat;
}
impl Tag[Bool] {
  fun tag(): Nat := zero;
}
val bad : Nat := Tag.tag
''';
      final program = _pp(source);
      final env = checkProgram(
        SProgram(program.decls.sublist(0, program.decls.length - 1)),
      );
      final use = source.indexOf('Tag.tag');
      final produced = elabDecl(env, program.decls.last);
      final metas = produced.metas!;
      expect(metas.constraints, hasLength(1));
      final constraint =
          metas.constraints.single as DeferredTypeclassObligation;
      expect(
        constraint.kind,
        PostponedConstraintKind.deferredTypeclassObligation,
      );
      expect(constraint.className, 'Tag');
      expect(constraint.state, PostponedConstraintState.pending);
      expect(constraint.origin?.start, use);
      expect(constraint.unsolvedMetaIds, isNotEmpty);
      expect(metas.isSolved(constraint.placeholderMetaId), isFalse);
      late UnsolvedTypeclassObligation caught;
      try {
        checkDeclResult(env, produced);
        fail('expected UnsolvedTypeclassObligation');
      } on UnsolvedTypeclassObligation catch (e) {
        caught = e;
      }
      expect(caught.className, 'Tag');
      expect(caught.targetType, '_');
      expect(caught.unsolvedMetaIds, constraint.unsolvedMetaIds);
      expect(caught.span, constraint.origin);
      expect(caught.span.start, use);
      expect(env.bindings.where((b) => b.name == 'bad'), isEmpty);
      final report = reportElabError(
        SourceFile(filename: 'input.doxa', text: source),
        caught,
      );
      expect(report, contains('unsolved typeclass obligation'));
      expect(report, contains('"Tag"'));
    });

    test('a failed typeclass constraint restores to pending and retries', () {
      const source = '''
data Nat : Type { zero : Nat; succ : Nat -> Nat; }
data Bool : Type { true_ : Bool; false_ : Bool; }
typeclass Tag[A: Type] {
  fun tag(): Nat;
}
impl Tag[Bool] {
  fun tag(): Nat := zero;
}
val pending : Nat := Tag.tag
''';
      final program = _pp(source);
      final env = checkProgram(
        SProgram(program.decls.sublist(0, program.decls.length - 1)),
      );
      final produced = elabDecl(env, program.decls.last);
      final metas = produced.metas!;
      final constraint =
          metas.constraints.single as DeferredTypeclassObligation;
      final origin = constraint.origin;
      final classMeta = constraint.unsolvedMetaIds.single;
      final snapshot = metas.snapshot();
      expect(metas.isSolved(constraint.placeholderMetaId), isFalse);

      metas.solve(classMeta, const TData('Nat', <Term>[]));
      expect(constraint.state, PostponedConstraintState.failed);
      final failure = constraint.failure;
      expect(failure, isA<NoInstanceFound>());
      expect((failure as NoInstanceFound).className, 'Tag');
      expect(failure.targetType, 'Nat');
      expect(failure.span, origin);

      metas.restore(snapshot);
      expect(metas.isSolved(classMeta), isFalse);
      expect(constraint.state, PostponedConstraintState.pending);
      expect(constraint.failure, isNull);

      metas.solve(classMeta, const TData('Bool', <Term>[]));
      expect(metas.constraints, isEmpty);
      expect(constraint.state, PostponedConstraintState.solved);
      expect(metas.isSolved(constraint.placeholderMetaId), isTrue);
      final bindings = checkDeclResult(env, produced);
      expect(bindings.single.name, 'pending');
      expect(eval(bindings.single.term, env.toCtx().env), isA<VConstr>());
    });
  });
}
