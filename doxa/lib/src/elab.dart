/// Elaboration: surface AST → kernel [Term].
///
/// The elaborator resolves source names to de Bruijn indices, desugars
/// `fun` declarations to value-level lambdas and Pi types, and desugars
/// multi-argument applications into nested unary applications. It also
/// performs basic scope checks that the checker cannot:
///
///   * [UnresolvedName] when an identifier doesn't name any binder or
///     earlier top-level declaration.
///   * [DuplicateDeclaration] when a name is redeclared at the top level.
///
/// ## Scope discipline
///
/// Top-level scope is sequential: a declaration sees every earlier
/// declaration. `val`/`type` bodies are non-recursive (the bound name
/// is not in scope in its own body), while a `fun` IS in scope in its
/// own body, with the structural-recursion guard (SPEC, Structural
/// recursion) ensuring soundness; mutual `fun` / `data` blocks put every
/// member in scope in every body.
///
/// Block-scoped parameters (binders introduced by lambdas, Pis, and
/// `fun` parameters) follow standard sequential scope: each binder
/// shadows any earlier binding of the same name within its body.
library;

import 'dart:io';

import 'package:rumil/rumil.dart' show ParseError, Success, Partial, Failure;

import 'check.dart'
    show
        DoxaCheckError,
        InductiveArityMismatch,
        InvalidMetaSolution,
        NotAFunction,
        NotAType,
        NotAQuotient,
        QuotFnNotRespectingRelation,
        QuotIndNeedsPropResult,
        QuotLiftNeedsConstantResult,
        QuotLiftNeedsTypeResult,
        QuotSoundNeedsInjection,
        TypeMismatch,
        UnknownTypeReached;
import 'ctx.dart';
import 'decl_driver.dart';
import 'env.dart';
import 'eval.dart';
import 'forward_types.dart';
import 'import_path.dart' show PackageImportError, resolveImportPath;
import 'level.dart';
import 'meta.dart';
import 'parse.dart' show parseProgram;
import 'pretty.dart';
import 'proof_state.dart';
import 'registry.dart';
import 'sem_info.dart';
import 'source.dart';
import 'surface.dart';
import 'tactic.dart' hide conv;
import 'term.dart';
import 'value.dart';

export 'registry.dart';

// Level constants (universe polymorphism).
const _l0 = LLevel(0);
const _l1 = LLevel(1);
const _vType1 = VType(_l1);

// ---------------------------------------------------------------------------
// Errors
// ---------------------------------------------------------------------------

/// A kernel-level elaboration error.
sealed class ElabError implements Exception {
  /// Base constructor.
  const ElabError();

  /// The span in source where this error occurred.
  DoxaSpan get span;
}

/// An identifier doesn't name any binder or earlier top-level declaration.
final class UnresolvedName extends ElabError {
  /// The unresolved name.
  final String name;

  /// The location of the offending reference.
  @override
  final DoxaSpan span;

  /// Creates an unresolved-name error.
  const UnresolvedName(this.name, this.span);

  @override
  String toString() => 'UnresolvedName($name @ $span)';
}

/// A level name in a level expression does not name a declaration level
/// parameter.
final class UnknownLevelVariable extends ElabError {
  /// The unresolved level name.
  final String name;

  /// The source span of the level expression.
  @override
  final DoxaSpan span;

  /// Creates an unknown-level-variable error.
  const UnknownLevelVariable(this.name, this.span);

  @override
  String toString() => 'UnknownLevelVariable($name @ $span)';
}

/// A declaration lists the same level parameter name twice.
final class DuplicateLevelParam extends ElabError {
  /// The repeated name.
  final String name;

  /// The source span of the declaration's level-parameter list.
  @override
  final DoxaSpan span;

  /// Creates a duplicate-level-parameter error.
  const DuplicateLevelParam(this.name, this.span);

  @override
  String toString() => 'DuplicateLevelParam($name @ $span)';
}

/// An explicit level application supplies the wrong number of levels.
final class LevelAppArityMismatch extends ElabError {
  /// The referenced declaration name.
  final String target;

  /// The expected level argument count.
  final int expected;

  /// The supplied level argument count.
  final int actual;

  /// The source span of the application.
  @override
  final DoxaSpan span;

  /// Creates a level-application arity error.
  const LevelAppArityMismatch(
    this.target,
    this.expected,
    this.actual,
    this.span,
  );

  @override
  String toString() =>
      'LevelAppArityMismatch($target, expected $expected, got $actual @ $span)';
}

/// A method inside a typeclass or impl declared its own level parameters.
final class UnexpectedLevelParams extends ElabError {
  /// The method or declaration that carried the unexpected list.
  final String target;

  /// The source span of the level-parameter list.
  @override
  final DoxaSpan span;

  /// Creates an unexpected-level-parameters error.
  const UnexpectedLevelParams(this.target, this.span);

  @override
  String toString() => 'UnexpectedLevelParams($target @ $span)';
}

/// A recorded level constraint was retried or finalized with no remaining
/// metavariables and failed, or finalization found no satisfying assignment.
final class LevelConstraintFailed extends ElabError {
  /// The constraint id.
  final int constraintId;

  /// The relation, `=`, or `<=`.
  final String relation;

  /// Rendered left level.
  final String left;

  /// Rendered right level.
  final String right;

  /// The source origin span.
  @override
  final DoxaSpan span;

  /// The resolved level substitution at failure.
  final String substitution;

  /// Creates a level-constraint-failed error.
  const LevelConstraintFailed({
    required this.constraintId,
    required this.relation,
    required this.left,
    required this.right,
    required this.span,
    required this.substitution,
  });

  @override
  String toString() =>
      'LevelConstraintFailed(#$constraintId: $left $relation $right; '
      'substitution: $substitution @ $span)';
}

/// A recorded level constraint remains pending on open level metavariables
/// or a non-decomposable imax at a boundary.
final class UnsolvedLevelConstraint extends ElabError {
  /// The constraint id.
  final int constraintId;

  /// The relation, `=`, or `<=`.
  final String relation;

  /// Rendered left level.
  final String left;

  /// Rendered right level.
  final String right;

  /// Still-unsolved level metavariable ids.
  final List<int> unsolvedLevelMetaIds;

  /// The source origin span.
  @override
  final DoxaSpan span;

  /// Creates an unsolved-level-constraint error.
  const UnsolvedLevelConstraint({
    required this.constraintId,
    required this.relation,
    required this.left,
    required this.right,
    required this.unsolvedLevelMetaIds,
    required this.span,
  });

  @override
  String toString() =>
      'UnsolvedLevelConstraint(#$constraintId: $left $relation $right; '
      'unsolved level metas: $unsolvedLevelMetaIds @ $span)';
}

/// A level metavariable cannot be assigned because of an occurs check or a
/// cycle.
final class UnsolvedLevelMeta extends ElabError {
  /// The unassignable metavariable id.
  final int metaId;

  /// Why it cannot be assigned.
  final String reason;

  /// The source origin span.
  @override
  final DoxaSpan span;

  /// Creates an unsolved-level-meta error.
  const UnsolvedLevelMeta(this.metaId, this.reason, this.span);

  @override
  String toString() => 'UnsolvedLevelMeta(?$metaId: $reason @ $span)';
}

/// A recursive call in a `fun` body did not pass a strict sub-term
/// of the function's designated decreasing argument.
///
/// The elaborator enforces CIC's structural-recursion rule
/// (SPEC, Structural recursion): recursion is accepted iff every call to
/// the function (or any sibling in the same mutual block) passes, in the
/// function's designated-decreasing-argument position, a value that
/// is a syntactic strict sub-term of the caller's designated
/// argument.
///
/// Convention:
///   * The designated argument is the first explicit value-level
///     `fun` parameter (type-parameter binders don't count).
///   * A strict sub-term is a pattern binder introduced by
///     `match`ing on the designated argument, transitively, a
///     binder from a sub-match on a sub-term is itself a sub-term.
///   * Unapplied references to a recursive function (e.g. passing
///     `f` as a value) are rejected: the eventual call site may not
///     respect the structural rule, and the check can't verify it
///     up-front.
///
/// Raised by [_checkStructuralRecursion] before any body is
/// elaborated; the CLI / test harnesses then consume a
/// [CorecursiveGroup] to pre-scope co-recursive members in Ctx
/// before type-checking their bodies.
final class NonStructuralRecursion extends ElabError {
  /// The name of the recursive function (or mutual-block sibling).
  final String calleeName;

  /// The source span of the offending call.
  @override
  final DoxaSpan span;

  /// Creates a non-structural-recursion error.
  const NonStructuralRecursion(this.calleeName, this.span);

  @override
  String toString() => 'NonStructuralRecursion($calleeName @ $span)';
}

/// A tactic block contains a recursive reference, or an `auto` or `omega`
/// proof term references a member of the enclosing recursive block.
final class RecursionInTacticBlock extends ElabError {
  /// The name of the function whose block contains the reference.
  final String funName;

  /// The source span of the offending block.
  @override
  final DoxaSpan span;

  /// Creates a recursion-in-tactic-block error.
  const RecursionInTacticBlock(this.funName, this.span);

  @override
  String toString() => 'RecursionInTacticBlock($funName @ $span)';
}

/// A cross-call from one mutual-block member to another, collected
/// during the structural-recursion walk. Used by cycle-aware analysis
/// to distinguish "unguarded edge that is part of a true cycle" from
/// "unguarded edge in an acyclic graph" (which is valid mutual recursion).
final class _CrossCall {
  final String caller;
  final String callee;
  final DoxaSpan span;
  const _CrossCall(this.caller, this.callee, this.span);
}

/// The `{struct <name>}` annotation references a parameter that does not
/// exist in the function's value parameter list.
final class StructAnnotationNotFound extends ElabError {
  /// The function name.
  final String funName;

  /// The annotated parameter name.
  final String paramName;

  /// The source span of the annotation.
  @override
  final DoxaSpan span;

  /// Creates a struct-annotation-not-found error.
  const StructAnnotationNotFound(this.funName, this.paramName, this.span);

  @override
  String toString() =>
      'StructAnnotationNotFound: fun $funName has no parameter '
      'named $paramName';
}

/// A `decreases` annotation supplied a measure that is not a
/// lexicographic tuple of distinct value parameters.
final class DecreasesBadParams extends ElabError {
  /// The function name.
  final String funName;

  /// The specific defect, as a sentence fragment.
  final String reason;

  /// The source span of the annotated declaration.
  @override
  final DoxaSpan span;

  /// Creates a bad-parameter-list error.
  const DecreasesBadParams(this.funName, this.reason, this.span);

  @override
  String toString() => 'DecreasesBadParams: fun $funName ($reason)';
}

/// A `decreases` annotation was combined with `{struct name}`.
final class DecreasesWithStruct extends ElabError {
  /// The function name.
  final String funName;

  /// The source span of the annotated declaration.
  @override
  final DoxaSpan span;

  /// Creates a struct-and-measure error.
  const DecreasesWithStruct(this.funName, this.span);

  @override
  String toString() => 'DecreasesWithStruct: fun $funName';
}

/// A mixed measured and structural mutual block was supplied.
/// Every member must carry `decreases` for the measured path.
final class DecreasesInMutualBlock extends ElabError {
  /// The function name.
  final String funName;

  /// The source span of the annotated declaration.
  @override
  final DoxaSpan span;

  /// Creates a mutual-block-measure error.
  const DecreasesInMutualBlock(this.funName, this.span);

  @override
  String toString() => 'DecreasesInMutualBlock: fun $funName';
}

/// A `decreases` annotation appeared on a function that never
/// references itself, so the measure has nothing to check.
final class DecreasesNonRecursive extends ElabError {
  /// The function name.
  final String funName;

  /// The source span of the annotated declaration.
  @override
  final DoxaSpan span;

  /// Creates a non-recursive-measure error.
  const DecreasesNonRecursive(this.funName, this.span);

  @override
  String toString() => 'DecreasesNonRecursive: fun $funName';
}

/// A recursive call does not decrease the function's lexicographic
/// termination measure.
final class DecreasesNotDecreasing extends ElabError {
  /// The function name.
  final String funName;

  /// The annotated measure, in declaration order.
  final List<String> measure;

  /// The specific defect, as a sentence fragment.
  final String detail;

  /// The source span of the offending call.
  @override
  final DoxaSpan span;

  /// Creates a non-decreasing-call error.
  const DecreasesNotDecreasing(
    this.funName,
    this.measure,
    this.detail,
    this.span,
  );

  @override
  String toString() =>
      'DecreasesNotDecreasing: fun $funName '
      '(${measure.join(', ')}): $detail';
}

/// A single-measure expression is outside the automated encoding. The
/// current encoder supports a value parameter as the measure; arithmetic
/// expressions need decrease lemmas the library does not supply yet.
final class DecreasesUnsupportedMeasure extends ElabError {
  /// The function name.
  final String funName;

  /// The specific reason, as a sentence fragment.
  final String reason;

  /// The source span of the annotated declaration.
  @override
  final DoxaSpan span;

  /// Creates an unsupported-measure error.
  const DecreasesUnsupportedMeasure(this.funName, this.reason, this.span);

  @override
  String toString() => 'DecreasesUnsupportedMeasure: fun $funName ($reason)';
}

/// The automated encoding needs a standard-library binding that is not in
/// the current environment.
final class DecreasesLibraryMissing extends ElabError {
  /// The function name.
  final String funName;

  /// The missing binding.
  final String name;

  /// The source span of the annotated declaration.
  @override
  final DoxaSpan span;

  /// Creates a missing-library error.
  const DecreasesLibraryMissing(this.funName, this.name, this.span);

  @override
  String toString() => 'DecreasesLibraryMissing: fun $funName needs $name';
}

/// A `decreasing_by` block failed to prove the decrease obligation.
final class DecreasesProofFailed extends ElabError {
  /// The function name.
  final String funName;

  /// The obligation, as an `Lt` expression over the measure terms.
  final String obligation;

  /// The binders available in the block's context.
  final List<String> binders;

  /// The source span of the block.
  @override
  final DoxaSpan span;

  /// Creates a failed-block error.
  const DecreasesProofFailed(
    this.funName,
    this.obligation,
    this.binders,
    this.span,
  );

  @override
  String toString() =>
      'DecreasesProofFailed: fun $funName ($obligation; '
      'binders: ${binders.join(', ')})';
}

/// A relation in a `using` pair does not have type `A -> A -> Prop` for
/// the carrier type `A` of its measure component.
final class DecreasesRelationTypeMismatch extends ElabError {
  /// The function name.
  final String funName;

  /// Zero-based index of the measure component.
  final int component;

  /// The expected relation type, rendered for diagnostics.
  final String expectedType;

  /// The inferred relation type, rendered for diagnostics.
  final String actualType;

  /// The source span of the measure component expression.
  final DoxaSpan componentSpan;

  /// The source span of the offending relation expression.
  @override
  final DoxaSpan span;

  /// Creates a relation-type mismatch.
  const DecreasesRelationTypeMismatch(
    this.funName,
    this.component,
    this.expectedType,
    this.actualType, {
    this.componentSpan = DoxaSpan.synthetic,
    required this.span,
  });

  @override
  String toString() =>
      'DecreasesRelationTypeMismatch: fun $funName component '
      '${component + 1} expects $expectedType, got $actualType';
}

/// A well-foundedness proof in a `using` pair does not have type
/// `(x: A) -> Acc A R x` for its component carrier and relation.
final class DecreasesWellFoundedTypeMismatch extends ElabError {
  /// The function name.
  final String funName;

  /// Zero-based index of the measure component.
  final int component;

  /// The expected well-foundedness type, rendered for diagnostics.
  final String expectedType;

  /// The inferred well-foundedness type, rendered for diagnostics.
  final String actualType;

  /// The source span of the measure component expression.
  final DoxaSpan componentSpan;

  /// The source span of the offending proof expression.
  @override
  final DoxaSpan span;

  /// Creates a well-foundedness-type mismatch.
  const DecreasesWellFoundedTypeMismatch(
    this.funName,
    this.component,
    this.expectedType,
    this.actualType, {
    this.componentSpan = DoxaSpan.synthetic,
    required this.span,
  });

  @override
  String toString() =>
      'DecreasesWellFoundedTypeMismatch: fun $funName component '
      '${component + 1} expects $expectedType, got $actualType';
}

/// A recursive call in a single measured function cannot be expressed by
/// this encoder. The caller tries the other shared encoders or reports a
/// named diagnostic.
final class _MeasureEncodingUnsupported implements Exception {
  /// The specific reason, as a sentence fragment.
  final String reason;

  /// Creates an encoding-unsupported signal.
  const _MeasureEncodingUnsupported(this.reason);
}

/// The quotient construction (`mk`) or elimination (`lift`) surface was
/// used. `Quot(A, R)` still forms a type; the operations are rejected
/// until the kernel checks the lift compatibility proof.
final class QuotientNeedsExpectedType extends ElabError {
  /// The surface form, for example `mk`, `lift`, or `Quot.sound`.
  final String form;

  /// The source span of the offending expression.
  @override
  final DoxaSpan span;

  /// Creates the error.
  const QuotientNeedsExpectedType(this.form, this.span);

  @override
  String toString() => 'QuotientNeedsExpectedType($form)';
}

/// A `typeclass` form outside the implemented first slice was supplied.
///
/// The implemented slice is a single-parameter class whose methods have
/// signatures and no default bodies. [reason] names the rejected form
/// when the generic message would hide it.
final class TypeclassUnsupported extends ElabError {
  /// The source span of the declaration.
  @override
  final DoxaSpan span;

  /// The narrow reason, or null for the generic message.
  final String? reason;

  /// Creates a typeclass-unsupported error.
  const TypeclassUnsupported(this.span, {this.reason});

  @override
  String toString() =>
      reason == null ? 'TypeclassUnsupported' : 'TypeclassUnsupported: $reason';
}

/// A `typeclass` declaration carries a superclass.
///
/// Superclasses are out of scope: the dictionary would need a parent
/// dictionary field and search would have to resolve it, neither of which
/// this slice implements.
final class SuperclassUnsupported extends ElabError {
  /// The class being declared.
  final String className;

  /// The superclass reference as written.
  final String superclassName;

  @override
  final DoxaSpan span;

  /// Creates a superclass-unsupported error.
  const SuperclassUnsupported(this.className, this.superclassName, this.span);

  @override
  String toString() =>
      'SuperclassUnsupported($className: $superclassName @ $span)';
}

/// An `impl` names a typeclass that is not declared in scope.
final class UnknownTypeclass extends ElabError {
  /// The class reference as written.
  final String className;

  @override
  final DoxaSpan span;

  /// Creates an unknown-typeclass error.
  const UnknownTypeclass(this.className, this.span);

  @override
  String toString() => 'UnknownTypeclass($className @ $span)';
}

/// An `impl` applies a typeclass to the wrong number of type arguments.
final class TypeclassArityMismatch extends ElabError {
  /// The typeclass name.
  final String className;

  /// The number of parameters the class declares.
  final int expected;

  /// The number of arguments the implementation wrote.
  final int got;

  @override
  final DoxaSpan span;

  /// Creates a typeclass-arity error.
  const TypeclassArityMismatch(
    this.className,
    this.expected,
    this.got,
    this.span,
  );

  @override
  String toString() =>
      'TypeclassArityMismatch($className: expected $expected, got $got @ $span)';
}

/// An `impl` omits a method that the class declares.
final class MissingInstanceMethod extends ElabError {
  /// The typeclass name.
  final String className;

  /// The missing method.
  final String methodName;

  @override
  final DoxaSpan span;

  /// Creates a missing-method error.
  const MissingInstanceMethod(this.className, this.methodName, this.span);

  @override
  String toString() => 'MissingInstanceMethod($className.$methodName @ $span)';
}

/// An `impl` provides a method that the class does not declare.
final class UnknownInstanceMethod extends ElabError {
  /// The typeclass name.
  final String className;

  /// The unknown method.
  final String methodName;

  @override
  final DoxaSpan span;

  /// Creates an unknown-method error.
  const UnknownInstanceMethod(this.className, this.methodName, this.span);

  @override
  String toString() => 'UnknownInstanceMethod($className.$methodName @ $span)';
}

/// A bare class-method name names a method declared by more than one class
/// and no local dictionary selects one.
///
/// Each class declares its own projection, so a bare name is only usable
/// when it names one projection. [candidates] holds the `Class.method`
/// forms, in declaration order.
final class AmbiguousClassMethod extends ElabError {
  /// The bare name as written.
  final String methodName;

  /// The `Class.method` forms the name could name.
  final List<String> candidates;

  @override
  final DoxaSpan span;

  /// Creates an ambiguous-class-method error.
  const AmbiguousClassMethod(this.methodName, this.candidates, this.span);

  @override
  String toString() =>
      'AmbiguousClassMethod($methodName: ${candidates.join(", ")} @ $span)';
}

/// An `impl` target was rejected at registration.
///
/// A [reason] names an instance parameter that does not occur in the target,
/// a reference to a binder other than an instance parameter, or an open target
/// subterm outside the supported pattern forms (data type constructors,
/// constructor applications, applications, and instance parameters). Closed
/// subterms are accepted.
final class UnsupportedInstanceTarget extends ElabError {
  /// The typeclass name.
  final String className;

  /// The target as written.
  final String targetType;

  @override
  final DoxaSpan span;

  /// The narrow reason for the rejection.
  final String? reason;

  /// Creates an unsupported-target error.
  const UnsupportedInstanceTarget(
    this.className,
    this.targetType,
    this.span, {
    this.reason,
  });

  @override
  String toString() =>
      'UnsupportedInstanceTarget($className for $targetType @ $span)';
}

/// A `match` expression has no ctor case AND no explicit `returning`
/// clause, so the elaborator cannot determine the scrutinee's inductive
/// type. Elaboration requires *either* at least one constructor
/// arm (which reveals the data type via the globally-unique ctor name)
/// *or* an explicit motive annotation. Wildcard-only matches without
/// a motive cannot be typed at elaboration time.
///
/// Meta-variables remove this restriction where an expected type is
/// available: the motive becomes a solvable metavariable and the
/// scrutinee's type is determined by context.
final class MatchIndeterminateType extends ElabError {
  @override
  final DoxaSpan span;

  /// Creates the error.
  const MatchIndeterminateType(this.span);

  @override
  String toString() => 'MatchIndeterminateType(@ $span)';
}

/// An unannotated declaration whose inferred type still mentions an unsolved
/// metavariable.
///
/// Elaborating the body allocates a metavariable for each implicit argument
/// it inserts. When no argument determines one of them, the type the body
/// would receive is still undetermined, and storing the raw metavariable
/// would put a per-declaration id into the environment. The user resolves it
/// by annotating the declaration.
final class UnannotatedDeclIndeterminate extends ElabError {
  /// The declaration's name.
  final String name;

  @override
  final DoxaSpan span;

  /// Creates the error.
  const UnannotatedDeclIndeterminate(this.name, this.span);

  @override
  String toString() => 'UnannotatedDeclIndeterminate($name @ $span)';
}

/// A `match` case named a constructor that is not registered in any
/// inductive type.
final class UnknownCtorInMatch extends ElabError {
  /// The offending ctor name.
  final String ctorName;

  @override
  final DoxaSpan span;

  /// Creates the error.
  const UnknownCtorInMatch(this.ctorName, this.span);

  @override
  String toString() => 'UnknownCtorInMatch($ctorName @ $span)';
}

/// A `match` case named a constructor that is registered but belongs
/// to a different inductive type than the scrutinee's.
///
/// Example: `match (n: Nat) { case nil => zero case succ p => p }`
/// `nil` belongs to `List`, not `Nat`.
final class CtorMismatchInMatch extends ElabError {
  /// The ctor named in the arm.
  final String ctorName;

  /// The inductive the ctor actually belongs to.
  final String ctorDataName;

  /// The inductive the match is scrutinising. It is the scrutinee's
  /// inferred data type when that type is a data value; otherwise it is
  /// the first ctor arm's parent data type.
  final String scrutineeDataName;

  @override
  final DoxaSpan span;

  /// Creates the error.
  const CtorMismatchInMatch(
    this.ctorName,
    this.ctorDataName,
    this.scrutineeDataName,
    this.span,
  );

  @override
  String toString() =>
      'CtorMismatchInMatch($ctorName of $ctorDataName, '
      'but scrutinee is $scrutineeDataName @ $span)';
}

/// A `match` arm's pattern bound a different number of variables than
/// the constructor's argument count.
final class MatchArmArityMismatch extends ElabError {
  /// The ctor name.
  final String ctorName;

  /// The number of binders the user wrote.
  final int gotBinders;

  /// The ctor's expected non-param arg count.
  final int expectedBinders;

  /// The number of optional induction-hypothesis binders an arm may add
  /// after the constructor arguments. Zero for a non-family match.
  final int ihCount;

  @override
  final DoxaSpan span;

  /// Creates the error.
  const MatchArmArityMismatch(
    this.ctorName,
    this.gotBinders,
    this.expectedBinders,
    this.span, {
    this.ihCount = 0,
  });

  @override
  String toString() =>
      'MatchArmArityMismatch($ctorName: got $gotBinders binders, '
      'expected $expectedBinders'
      '${ihCount == 0 ? '' : ' or ${expectedBinders + ihCount}'} @ $span)';
}

/// A `match` expression had two arms for the same constructor.
final class DuplicateMatchCase extends ElabError {
  /// The repeated ctor name.
  final String ctorName;

  /// The span of the first occurrence (for the diagnostic).
  final DoxaSpan firstSpan;

  @override
  final DoxaSpan span;

  /// Creates the error.
  const DuplicateMatchCase(this.ctorName, this.firstSpan, this.span);

  @override
  String toString() =>
      'DuplicateMatchCase($ctorName, first @ $firstSpan, again @ $span)';
}

/// A `match` did not cover every constructor of the scrutinee's
/// inductive type, and did not have a wildcard case to cover the rest.
final class NonExhaustiveMatch extends ElabError {
  /// The inductive type's name.
  final String dataName;

  /// The constructor names that weren't handled.
  final List<String> missingCtors;

  @override
  final DoxaSpan span;

  /// Creates the error.
  const NonExhaustiveMatch(this.dataName, this.missingCtors, this.span);

  @override
  String toString() =>
      'NonExhaustiveMatch($dataName, missing: $missingCtors @ $span)';
}

/// A family-motive `match` binds a scrutinee whose type differs from the
/// family's domain.
///
/// Example: `match n returning (b: Bool) => P b { ... }` where `n : Nat`.
final class MatchFamilyDomainMismatch extends ElabError {
  /// The name of the data type the scrutinee belongs to.
  final String dataName;

  /// The number of leading index binders the family must abstract before
  /// the scrutinee binder. Zero for a non-indexed data type.
  final int indexCount;

  @override
  final DoxaSpan span;

  /// Creates the error.
  const MatchFamilyDomainMismatch(
    this.dataName,
    this.span, {
    this.indexCount = 0,
  });

  @override
  String toString() =>
      'MatchFamilyDomainMismatch($dataName, '
      'indexCount: $indexCount @ $span)';
}

/// A family-motive `match` has a `returning` expression that is not a
/// function, so it cannot serve as the recursor's motive.
final class MatchFamilyNotFunction extends ElabError {
  @override
  final DoxaSpan span;

  /// Creates the error.
  const MatchFamilyNotFunction(this.span);

  @override
  String toString() => 'MatchFamilyNotFunction(@ $span)';
}

/// A family-motive `match` was checked against a result type the family
/// does not produce.
final class MatchFamilyResultMismatch extends ElabError {
  /// The family's result type at the scrutinee.
  final Value got;

  /// The type the surrounding context expects.
  final Value expected;

  /// The innermost conversion failure.
  final ConvMismatch mismatch;

  /// The context depth at which the comparison was made.
  final int level;

  @override
  final DoxaSpan span;

  /// Creates the error.
  const MatchFamilyResultMismatch(
    this.got,
    this.expected,
    this.mismatch, {
    required this.level,
    required this.span,
  });

  @override
  String toString() => 'MatchFamilyResultMismatch($got vs $expected @ $span)';
}

/// A family-motive `match` has a codomain sort that no auto-generated
/// recursor accepts in the first slice.
final class MatchFamilySortUnsupported extends ElabError {
  /// The scrutinee's data type.
  final String dataName;

  @override
  final DoxaSpan span;

  /// Creates the error.
  const MatchFamilySortUnsupported(this.dataName, this.span);

  @override
  String toString() => 'MatchFamilySortUnsupported($dataName @ $span)';
}

/// A family-motive `match` needs a recursor binding the data declaration
/// does not provide.
final class MatchFamilyNoRecursor extends ElabError {
  /// The scrutinee's data type.
  final String dataName;

  /// The missing recursor binding name.
  final String recursorName;

  @override
  final DoxaSpan span;

  /// Creates the error.
  const MatchFamilyNoRecursor(this.dataName, this.recursorName, this.span);

  @override
  String toString() =>
      'MatchFamilyNoRecursor($dataName needs $recursorName @ $span)';
}

/// A family-motive `match` has a wildcard arm, which the first slice
/// cannot map to a recursor method.
final class MatchFamilyWildcard extends ElabError {
  @override
  final DoxaSpan span;

  /// Creates the error.
  const MatchFamilyWildcard(this.span);

  @override
  String toString() => 'MatchFamilyWildcard(@ $span)';
}

/// A family-motive `match` has a scrutinee type whose parameters cannot
/// be recovered, so the lowering cannot build the recursor application.
final class MatchFamilyScrutineeType extends ElabError {
  /// The scrutinee's data type.
  final String dataName;

  @override
  final DoxaSpan span;

  /// Creates the error.
  const MatchFamilyScrutineeType(this.dataName, this.span);

  @override
  String toString() => 'MatchFamilyScrutineeType($dataName @ $span)';
}

/// Thrown when an unannotated lambda `(x) => body` appears in a position
/// where its parameter type cannot be inferred (infer mode). Such a
/// lambda only elaborates in check mode against an explicit `Pi`, whose
/// domain supplies the parameter type.
final class LambdaRequiresAnnotation extends ElabError {
  /// The lambda parameter's name.
  final String name;

  /// The location of the offending lambda.
  @override
  final DoxaSpan span;

  /// Creates a missing-lambda-annotation error.
  const LambdaRequiresAnnotation(this.name, this.span);

  @override
  String toString() => 'LambdaRequiresAnnotation($name @ $span)';
}

/// A `data` declaration's target sort was not `Type n` or `Prop`.
///
/// Doxa inductive types live in one of the two sort families. A
/// signature like `data T : (n: Nat) -> Nat { ... }` has a final
/// codomain `Nat`, which is a type but not a sort, the elaborator
/// rejects it here so the kernel never sees a data type whose target
/// isn't a universe.
final class DataSortNotASort extends ElabError {
  /// The inductive type's name.
  final String dataName;

  /// The source location of the signature.
  @override
  final DoxaSpan span;

  /// Creates a bad-sort error.
  const DataSortNotASort(this.dataName, this.span);

  @override
  String toString() =>
      'DataSortNotASort($dataName: signature must end in Type n, Prop, or SProp @ $span)';
}

/// An SProp-inductive's constructor field is not SProp-sorted.
///
/// SProp inductives can only carry SProp-sorted fields; non-SProp fields
/// (Type-sorted or Prop-sorted data) are rejected.
final class SPropFieldNotProofIrrelevant extends ElabError {
  /// The field name.
  final String fieldName;

  /// The source location.
  @override
  final DoxaSpan span;

  /// Creates a non-SProp-field error.
  const SPropFieldNotProofIrrelevant(this.fieldName, this.span);

  @override
  String toString() =>
      'SPropFieldNotProofIrrelevant($fieldName: SProp-inductive fields '
      'must be SProp-sorted @ $span)';
}

/// A mutual-data block has a cycle in its header dependencies.
///
/// Forward-referencing headers are admitted via topological ordering,
/// `data A : B -> Type and data B : Type` elaborates (B first, then
/// A). Strict cycles like `data A : B -> Type and data B : A -> Type`
/// remain rejected: their signatures have no finite elaboration order.
/// Meta-driven signature elaboration (fresh metas for each forward-ref)
/// would handle these; absent that, we raise this error.
final class MutualHeaderCycle extends ElabError {
  /// The data names participating in the cycle, in reference order.
  final List<String> cycle;

  /// The span of the first member in the cycle.
  @override
  final DoxaSpan span;

  /// Creates a cycle error.
  const MutualHeaderCycle(this.cycle, this.span);

  @override
  String toString() => 'MutualHeaderCycle(${cycle.join(' → ')} @ $span)';
}

/// A constructor's argument type mentions the inductive type being
/// declared in a strictly-negative position.
///
/// Strict positivity: the inductive type may appear on the right of
/// arrows (subterm recursion) but not on the left (negative position).
/// Without this check, programs can encode non-terminating recursion
/// at the type level and break CIC soundness.
///
/// The canonical counterexample is `data Bad { bad : (Bad -> Bad) -> Bad }`:
/// the argument type `Bad -> Bad` has `Bad` on the left of an arrow.
///
/// The strict-positivity check: an occurrence of `T` is allowed at
/// the head of a positive-position application (`T args`, with `T`
/// absent from `args`), or nested in another inductive `S args` where
/// `S` is **covariant** in every slot that mentions `T` (computed
/// per-parameter for each registered inductive; see
/// [DataDecl.paramsCovariant]). All other occurrences, negative
/// positions under Pi, or positions inside a non-covariant slot,
/// are rejected.
///
/// Canonical accepted shapes:
///   * `T -> T` (self, positive)
///   * `List[T]` with `List` covariant in its arg (nested positivity)
///
/// Canonical rejected shapes:
///   * `(T -> X) -> T` (self-negative)
///   * `NonCov[T]` where `NonCov` takes `A` in a negative position
///     (so `T` occupies a non-covariant slot).
final class PositivityViolation extends ElabError {
  /// The parent inductive type's name.
  final String dataName;

  /// The offending constructor's name.
  final String ctorName;

  /// The 0-based index of the argument whose type fails positivity.
  final int argIndex;

  /// The source location of the constructor declaration.
  @override
  final DoxaSpan span;

  /// Creates a positivity-violation error.
  const PositivityViolation(
    this.dataName,
    this.ctorName,
    this.argIndex,
    this.span,
  );

  @override
  String toString() =>
      'PositivityViolation($dataName.$ctorName, arg $argIndex @ $span)';
}

/// A constructor's type does not end in the inductive type being
/// declared, with the expected argument shape.
///
/// Every constructor of `data T[params] : indices -> sort { ... }`
/// must have a type whose final codomain is `T[params_given] indices_given`,
/// i.e., `T` applied to exactly (params.length + indices.length) arguments.
/// The elaborator rejects constructors whose final codomain has the
/// wrong shape (different head, or wrong arity).
final class CtorResultShapeMismatch extends ElabError {
  /// The parent inductive type's name.
  final String dataName;

  /// The offending constructor's name.
  final String ctorName;

  /// The source location of the constructor declaration.
  @override
  final DoxaSpan span;

  /// A human-readable description of what was wrong.
  final String reason;

  /// Creates a constructor-result-shape error.
  const CtorResultShapeMismatch(
    this.dataName,
    this.ctorName,
    this.span,
    this.reason,
  );

  @override
  String toString() =>
      'CtorResultShapeMismatch($dataName.$ctorName @ $span: $reason)';
}

/// A constructor argument's sort is outside the declaration's sort.
///
/// For a `Type n` inductive, a `Type m` argument requires `m <= n`;
/// `Prop` and `SProp` arguments are admitted. A `Prop` inductive keeps
/// its large-elimination restriction and has no further argument-sort
/// restriction. An `SProp` inductive keeps its field check.
final class DataCtorArgSortMismatch extends ElabError {
  /// The parent inductive type's name.
  final String dataName;

  /// The offending constructor's name.
  final String ctorName;

  /// The 0-based argument position.
  final int argIndex;

  /// The declaration's sort.
  final Term dataSort;

  /// The argument type's inferred sort.
  final Value argSort;

  /// The source location of the constructor argument.
  @override
  final DoxaSpan span;

  /// Creates an argument-sort mismatch.
  const DataCtorArgSortMismatch(
    this.dataName,
    this.ctorName,
    this.argIndex,
    this.dataSort,
    this.argSort,
    this.span,
  );

  @override
  String toString() =>
      'DataCtorArgSortMismatch($dataName.$ctorName, arg $argIndex: '
      'declaration sort $dataSort, argument sort $argSort @ $span)';
}

/// A constructor result does not use the declared parameters verbatim.
///
/// Every constructor of `data D[params] : indices -> sort` must end in
/// `D p_1 ... p_m r_1 ... r_k`, where `p_i` is the i-th declared
/// parameter as a bound variable. A result such as `D Nat` for a
/// parameter `A` is rejected.
final class DataResultParamMismatch extends ElabError {
  /// The parent inductive type's name.
  final String dataName;

  /// The offending constructor's name.
  final String ctorName;

  /// The 0-based parameter position.
  final int position;

  /// The parameter term the result must use.
  final Term expected;

  /// The term the result actually uses.
  final Term actual;

  /// The source location of the constructor declaration.
  @override
  final DoxaSpan span;

  /// Creates a result-parameter mismatch.
  const DataResultParamMismatch(
    this.dataName,
    this.ctorName,
    this.position,
    this.expected,
    this.actual,
    this.span,
  );

  @override
  String toString() =>
      'DataResultParamMismatch($dataName.$ctorName, parameter $position: '
      'expected $expected, got $actual @ $span)';
}

/// A name was declared more than once at the top level.
final class DuplicateDeclaration extends ElabError {
  /// The declared name.
  final String name;

  /// The location of the first (original) declaration.
  final DoxaSpan previousSpan;

  /// The source file that [previousSpan] indexes, when the first
  /// declaration lives in a different file than the redeclaration.
  ///
  /// A [DoxaSpan] carries offsets only, so a cross-file diagnostic must
  /// name the file the offsets belong to. Null means [previousSpan] is an
  /// offset into the file being elaborated.
  final SourceFile? previousSource;

  /// The location of the redeclaration.
  @override
  final DoxaSpan span;

  /// Creates a duplicate-declaration error.
  const DuplicateDeclaration(
    this.name,
    this.previousSpan,
    this.span, {
    this.previousSource,
  });

  @override
  String toString() =>
      'DuplicateDeclaration($name, previous: $previousSpan, redeclared: $span)';
}

/// A top-level declaration used a name that is reserved for a surface form.
///
/// `mk` in application position is the quotient injection (`mk value`), so
/// a top-level binding with that name could not be referenced unqualified.
/// Constructors and class methods named `mk` are not top-level bindings and
/// stay legal; they are reached qualified.
final class ReservedDeclarationName extends ElabError {
  /// The reserved name.
  final String name;

  /// The location of the offending declaration.
  @override
  final DoxaSpan span;

  /// Creates a reserved-declaration-name error.
  const ReservedDeclarationName(this.name, this.span);

  @override
  String toString() => 'ReservedDeclarationName($name @ $span)';
}

/// A `import` statement references a file that has already been
/// imported (directly or transitively) in the current chain.
final class CyclicImport extends ElabError {
  /// The resolved file path forming the cycle.
  final String path;

  /// The source span of the offending `import` declaration.
  @override
  final DoxaSpan span;

  /// Creates a cyclic-import error.
  const CyclicImport(this.path, this.span);

  @override
  String toString() => 'CyclicImport($path @ $span)';
}

/// The file referenced by an `import` declaration does not exist.
final class ImportFileNotFound extends ElabError {
  /// The resolved file path that could not be found.
  final String path;

  /// The source span of the offending `import` declaration.
  @override
  final DoxaSpan span;

  /// Creates a file-not-found error.
  const ImportFileNotFound(this.path, this.span);

  @override
  String toString() => 'ImportFileNotFound($path @ $span)';
}

/// A `package:` import names a package that the project's package
/// configuration does not declare, or no configuration was found above the
/// importing file.
final class ImportPackageNotFound extends ElabError {
  /// The import specifier as written.
  final String importPath;

  /// The package name between `package:` and the first `/`.
  final String packageName;

  /// The file whose import could not be resolved.
  final String currentFile;

  /// The consulted package configuration, or `null` when none was found.
  final String? configPath;

  /// Whether the specifier is malformed (no package name or no path).
  final bool malformedSpecifier;

  /// The source span of the offending `import` declaration.
  @override
  final DoxaSpan span;

  /// Creates a package-import-not-found error.
  const ImportPackageNotFound({
    required this.importPath,
    required this.packageName,
    required this.currentFile,
    required this.configPath,
    required this.span,
    this.malformedSpecifier = false,
  });

  @override
  String toString() =>
      'ImportPackageNotFound($packageName: $importPath @ $span)';
}

/// A tactic block `by { ... }` failed during elaboration.
final class TacticFailed extends ElabError {
  /// The failure message from the tactic engine.
  final String message;

  /// The source span of the `by` block.
  @override
  final DoxaSpan span;

  /// Creates a tactic failure error.
  const TacticFailed(this.message, this.span);

  @override
  String toString() => 'TacticFailed($message @ $span)';
}

/// A postponed unification or pattern obligation was still unresolved at
/// a declaration or tactic boundary.
///
/// The diagnostic carries the constraint kind, the rendered left and
/// right terms, the still-unsolved metavariable ids, and the origin span.
final class UnsolvedPostponedConstraint extends ElabError {
  /// The constraint kind.
  final PostponedConstraintKind kind;

  /// Rendered left side of the equation or pattern problem.
  final String left;

  /// Rendered right side of the equation or pattern problem.
  final String right;

  /// Metavariable ids still unsolved in the obligation.
  final List<int> unsolvedMetaIds;

  /// Why the obligation was postponed.
  final String reason;

  /// The source span of the origin site, or the boundary fallback span.
  @override
  final DoxaSpan span;

  /// Human-readable constraint kind.
  String get kindLabel => _constraintKindName(kind);

  /// One-line description of the obligation.
  String get message {
    final suffix = reason.isEmpty ? '' : '; $reason';
    return 'postponed constraint ($kindLabel): '
        '$left ≡ $right; unsolved metas: $unsolvedMetaIds$suffix';
  }

  /// Creates the diagnostic.
  UnsolvedPostponedConstraint({
    required this.kind,
    required this.left,
    required this.right,
    required this.unsolvedMetaIds,
    required this.reason,
    required this.span,
  });

  /// Preserve an existing source span; only a synthetic span is replaced,
  /// matching the innermost-frame-wins discipline of [TypeMismatch].
  UnsolvedPostponedConstraint withSpan(DoxaSpan newSpan) =>
      span.isSynthetic
          ? UnsolvedPostponedConstraint(
            kind: kind,
            left: left,
            right: right,
            unsolvedMetaIds: unsolvedMetaIds,
            reason: reason,
            span: newSpan,
          )
          : this;

  @override
  String toString() =>
      'UnsolvedPostponedConstraint($kind, $left ≡ $right, '
      'unsolved: $unsolvedMetaIds @ $span)';
}

String _constraintKindName(PostponedConstraintKind kind) => switch (kind) {
  PostponedConstraintKind.deferredUnificationEquation =>
    'deferred unification equation',
  PostponedConstraintKind.deferredPatternProblem => 'deferred pattern problem',
  PostponedConstraintKind.deferredLevelEquation => 'deferred level equation',
  PostponedConstraintKind.deferredLevelInequality =>
    'deferred level inequality',
  PostponedConstraintKind.deferredTypeclassObligation =>
    'deferred typeclass obligation',
};

/// A tactic block `by { ... }` finished but did not solve the goal.
final class TacticIncomplete extends ElabError {
  /// The source span of the `by` block.
  @override
  final DoxaSpan span;

  /// Creates an incomplete-tactic error.
  const TacticIncomplete(this.span);

  @override
  String toString() => 'TacticIncomplete(@ $span)';
}

/// A `calc` endpoint written `_` could not be inferred.
///
/// The placeholder has two sources: a later step's left endpoint is the
/// previous step's right endpoint, and the first left endpoint or the last
/// right endpoint is read from the chain's goal type. When neither source
/// exists, the endpoint is ambiguous and the chain is rejected.
final class CalcEndpointUnresolved extends ElabError {
  /// The reason the endpoint has no source.
  final String message;

  /// The span of the placeholder.
  @override
  final DoxaSpan span;

  /// Creates an unresolved calc endpoint error.
  const CalcEndpointUnresolved(this.message, this.span);

  @override
  String toString() => 'CalcEndpointUnresolved($message @ $span)';
}

/// A deferred typeclass dictionary obligation was still pending at a
/// declaration or tactic boundary.
///
/// The diagnostic carries the class name, the rendered materialized target,
/// the currently unsolved metavariable ids, and the origin span.
final class UnsolvedTypeclassObligation extends ElabError {
  /// The typeclass name.
  final String className;

  /// The rendered target type at the boundary.
  final String targetType;

  /// Metavariable ids still unsolved in the goal.
  final List<int> unsolvedMetaIds;

  /// The source span of the obligation site, or the boundary fallback span.
  @override
  final DoxaSpan span;

  /// Creates an unsolved-typeclass-obligation error.
  const UnsolvedTypeclassObligation(
    this.className,
    this.targetType,
    this.unsolvedMetaIds,
    this.span,
  );

  @override
  String toString() =>
      'UnsolvedTypeclassObligation($className for $targetType, '
      'unsolved metas: $unsolvedMetaIds @ $span)';
}

/// No instance of a typeclass was found for the given type.
final class NoInstanceFound extends ElabError {
  /// The typeclass name.
  final String className;

  /// The type that needed an instance.
  final String targetType;

  /// The source location.
  @override
  final DoxaSpan span;

  /// Creates a no-instance-found error.
  const NoInstanceFound(this.className, this.targetType, this.span);

  @override
  String toString() => 'NoInstanceFound($className for $targetType @ $span)';
}

/// Multiple instances match a goal and none is strictly more specific than
/// the others.
final class OverlappingInstances extends ElabError {
  /// The typeclass name.
  final String className;

  /// The type that had multiple matching instances.
  final String targetType;

  /// The maximal instance names that overlap.
  final List<String> instanceNames;

  /// The source location.
  @override
  final DoxaSpan span;

  /// Creates an overlapping-instances error.
  const OverlappingInstances(
    this.className,
    this.targetType,
    this.instanceNames,
    this.span,
  );

  @override
  String toString() =>
      'OverlappingInstances($className for $targetType: '
      '${instanceNames.join(", ")} @ $span)';
}

/// Instance search revisited an active goal before the configured backstop
/// was exhausted.
///
/// Raised when a recursive constraint discharge or derived-subclass search
/// reaches a goal that is already on the active stack for the current
/// top-level search. The active stack is path-local: a repeated goal in an
/// independent sibling branch is not a cycle.
final class InstanceSearchCycle extends ElabError {
  /// The typeclass of the repeated constraint.
  final String className;

  /// The repeated constraint's target type, rendered for diagnostics.
  final String targetType;

  /// The source location of the search that revisited the goal.
  @override
  final DoxaSpan span;

  /// Creates an instance-search cycle error.
  const InstanceSearchCycle(this.className, this.targetType, this.span);

  @override
  String toString() =>
      'InstanceSearchCycle($className for $targetType @ $span)';
}

/// Instance search exhausted its configured backstop before a constraint
/// could be discharged.
///
/// Raised instead of [NoInstanceFound] when the goal's instance exists but
/// its non-cyclic constraint chain is longer than the configured
/// [ImportState.instanceSearchBackstop], so the failure is not reported as a
/// missing instance. [depth] carries the configured backstop value.
final class InstanceSearchDepthExceeded extends ElabError {
  /// The typeclass of the constraint that could not be pursued.
  final String className;

  /// The constraint's target type, rendered for diagnostics.
  final String targetType;

  /// The configured backstop value that was exhausted.
  final int depth;

  /// The source location.
  @override
  final DoxaSpan span;

  /// Creates a depth-exceeded error.
  const InstanceSearchDepthExceeded(
    this.className,
    this.targetType,
    this.depth,
    this.span,
  );

  @override
  String toString() =>
      'InstanceSearchDepthExceeded($className for $targetType, '
      'backstop $depth @ $span)';
}

// ---------------------------------------------------------------------------
// Typeclass / instance registry
// ---------------------------------------------------------------------------

/// Metadata for one direct superclass of a typeclass.
///
/// The dictionary embeds one field per direct superclass, named [fieldName]
/// in declaration order. The remaining fields carry the parent's argument
/// instantiation and the legacy permutation metadata.
final class SuperclassInfo {
  /// The parent class name.
  final String className;

  /// The dictionary constructor field that holds the parent dictionary.
  final String fieldName;

  /// The class's type parameter names in the order this parent reference
  /// applies them when the parent arguments are a permutation of the child
  /// type parameters. Empty when the arguments are not a permutation.
  final List<String> parameters;

  /// Elaborated parent argument terms in parent parameter order, over the
  /// child class's type parameters.
  final List<Term> argumentTerms;

  /// Matchable patterns for the parent arguments over the child class's
  /// type parameters.
  final List<InstanceTargetPattern> argumentPatterns;

  /// Surface parent argument expressions in parent parameter order.
  final List<SExpr> argumentExprs;

  /// Creates one direct superclass entry.
  const SuperclassInfo({
    required this.className,
    required this.fieldName,
    this.parameters = const [],
    this.argumentTerms = const [],
    this.argumentPatterns = const [],
    this.argumentExprs = const [],
  });
}

/// Metadata about a registered typeclass.
///
/// `_elabTypeclass` populates it from a `typeclass` declaration and
/// `_elabImpl` appends entries to [instances]. The dictionary type and
/// the projections are ordinary declarations; this record carries only
/// the information that instance resolution needs.
///
/// Exported because [TopEnv] carries the registry, but an instance entry
/// cannot be built through the package's public surface: [InstanceInfo]
/// is not exported.
final class ClassInfo {
  /// The typeclass name (e.g. "Eq"). The class's dictionary type has the
  /// same name.
  final String className;

  /// The type parameter names (e.g. ["A"]).
  final List<String> typeParams;

  /// The method names and their surface types, in declaration order.
  final List<(String, SExpr)> methods;

  /// Elaborated default bodies for methods that declare one, keyed by
  /// method name.
  ///
  /// A default is a closed function over the class type parameters, the
  /// direct superclasses' methods, the methods declared before it, and
  /// its own parameters. An instance that omits the method applies that
  /// function to its target arguments, the parent method values in parent
  /// order, and the earlier method values. A default may reference a
  /// superclass method and methods declared earlier in its own class; the
  /// class declaration rejects a forward or self reference in its own
  /// class.
  final Map<String, Term> defaults;

  /// The direct superclasses in declaration order.
  final List<SuperclassInfo> superclasses;

  /// Registered instances for this class.
  final List<InstanceInfo> instances;

  /// Creates class info.
  const ClassInfo({
    required this.className,
    required this.typeParams,
    required this.methods,
    this.defaults = const {},
    this.superclasses = const [],
    this.instances = const [],
  });

  /// The first superclass name, or null when the class has no superclass.
  String? get superclassName =>
      superclasses.isEmpty ? null : superclasses.first.className;

  /// Legacy permutation parameter metadata for the first superclass.
  List<String> get superclassParameters =>
      superclasses.isEmpty ? const <String>[] : superclasses.first.parameters;

  /// Elaborated argument terms for the first superclass.
  List<Term> get superclassArgumentTerms =>
      superclasses.isEmpty ? const <Term>[] : superclasses.first.argumentTerms;

  /// Matchable argument patterns for the first superclass.
  List<InstanceTargetPattern> get superclassArgumentPatterns =>
      superclasses.isEmpty
          ? const <InstanceTargetPattern>[]
          : superclasses.first.argumentPatterns;

  /// Surface argument expressions for the first superclass.
  List<SExpr> get superclassArgumentExprs =>
      superclasses.isEmpty ? const <SExpr>[] : superclasses.first.argumentExprs;

  /// The member.
  ClassInfo withInstance(InstanceInfo info) => ClassInfo(
    className: className,
    typeParams: typeParams,
    methods: methods,
    defaults: defaults,
    superclasses: superclasses,
    instances: [...instances, info],
  );
}

/// A constraint an instance must discharge before it can be selected.
///
/// A parameterised instance such as `impl[A: Eqb] Eqb[List A]` carries one
/// constraint per `&`-separated class on its parameter group. The
/// constraint's target is not known at registration: it is the type that
/// matching binds to [parameterName] (for example `Nat` when the goal is
/// `List Nat`). Search substitutes that binding before recursing.
final class InstanceConstraint {
  /// The constrained typeclass.
  final String className;

  /// The instance parameter the constraint applies to.
  final String parameterName;

  /// Creates an instance constraint.
  const InstanceConstraint(this.className, this.parameterName);
}

/// One target class argument of a registered instance as a matchable
/// pattern over the instance's type parameters.
///
/// A pattern is built from the elaborated target class argument. A
/// [InstancePatternVariable] is a reference to one of the instance's type
/// parameters, identified by its index in [InstanceInfo.parameters]. Data
/// and constructor nodes keep their arguments; an application node keeps its
/// function and argument. A subterm with no [InstancePatternVariable] is
/// closed and is compared with the goal by conversion.
///
/// Internal: not exported from `package:doxa/doxa.dart`.
sealed class InstanceTargetPattern {
  /// The elaborated kernel term this node was built from.
  final Term term;

  /// Creates a target pattern over [term].
  const InstanceTargetPattern(this.term);

  /// Whether this subtree mentions an instance type parameter.
  bool get hasParameter;
}

/// A reference to an instance type parameter.
final class InstancePatternVariable extends InstanceTargetPattern {
  /// Index into [InstanceInfo.parameters].
  final int index;

  /// Creates a parameter reference.
  const InstancePatternVariable(this.index, super.term);

  @override
  bool get hasParameter => true;
}

/// An inductive type applied to argument patterns.
final class InstancePatternData extends InstanceTargetPattern {
  /// The inductive declaration name.
  final String name;

  /// The parameter and index patterns, in declaration order.
  final List<InstanceTargetPattern> args;

  /// The reference's level arguments.
  final List<Level> levels;

  /// Creates a data-type pattern.
  const InstancePatternData(super.term, this.name, this.args, this.levels);

  @override
  bool get hasParameter => args.any((arg) => arg.hasParameter);
}

/// A constructor applied to argument patterns.
final class InstancePatternConstructor extends InstanceTargetPattern {
  /// The parent inductive declaration name.
  final String dataName;

  /// The constructor name.
  final String ctorName;

  /// The data-parameter and constructor-argument patterns.
  final List<InstanceTargetPattern> args;

  /// The constructor's inherited level arguments.
  final List<Level> levels;

  /// Creates a constructor pattern.
  const InstancePatternConstructor(
    super.term,
    this.dataName,
    this.ctorName,
    this.args,
    this.levels,
  );

  @override
  bool get hasParameter => args.any((arg) => arg.hasParameter);
}

/// An application of one pattern to another.
final class InstancePatternApplication extends InstanceTargetPattern {
  /// The function pattern.
  final InstanceTargetPattern fn;

  /// The argument pattern.
  final InstanceTargetPattern arg;

  /// Creates an application pattern.
  const InstancePatternApplication(super.term, this.fn, this.arg);

  @override
  bool get hasParameter => fn.hasParameter || arg.hasParameter;
}

/// A closed subterm that has no instance parameter.
final class InstancePatternTerm extends InstanceTargetPattern {
  /// Creates a closed subterm pattern.
  const InstancePatternTerm(super.term);

  @override
  bool get hasParameter => false;
}

/// A registered instance of a typeclass.
///
/// [targetPatterns] holds one matchable pattern per target class argument,
/// over the instance's type parameters. Search matches the goal's class
/// arguments against these patterns: a parameter binds a goal value, a
/// repeated parameter compares its later occurrences by conversion, and a
/// closed subterm compares by conversion. Registration rejects a second
/// instance whose normalized target patterns are alpha-equivalent.
///
/// [targetHeads], [targetArities], [targetWildcards], and
/// [targetParameters] retain the legacy metadata for legacy-shaped targets
/// (bare parameters and type constructors applied to distinct parameters):
/// [targetHeads] holds the head type constructor at each class-argument
/// position (`["Nat"]` for `impl Eqb[Nat]`, `["List"]` for
/// `impl[A: Eqb] Eqb[List A]`, `["List", "Nat"]` for
/// `impl[A: Eqb] C[List A, Nat]`); [targetParameters] holds the parameter
/// name at each target argument position, flattened across class arguments
/// in order (`[A]` for `Eqb[List A]`); [targetArities] says how many
/// positions belong to each class argument (`[1]` for `Eqb[List A]`,
/// `[1, 0]` for `C[List A, Nat]`). [parameters] holds the impl's type
/// parameter names in binding-binder order.
///
/// [targetPatternKey] is the canonical key of the ordered [targetPatterns]
/// list, used for alpha-equivalent duplicate detection and deterministic
/// binding names.
///
/// Internal: not exported from `package:doxa/doxa.dart`.
final class InstanceInfo {
  /// The target rendered for diagnostics (e.g. "Nat" or "C[List A, B]").
  final String targetType;

  /// The head type constructor per class argument (e.g. `["Nat"]`).
  final List<String> targetHeads;

  /// The binding name of the instance value.
  final String bindingName;

  /// Number of type arguments at each class-argument position.
  final List<int> targetArities;

  /// For each class-argument position, the instance parameter bound to
  /// the whole goal argument when the target is a bare parameter, or
  /// null when the position matches a concrete head and arity.
  final List<String?> targetWildcards;

  /// Parameter name per target argument position, flattened in class
  /// argument order; empty for a bare target.
  final List<String> targetParameters;

  /// Impl type-parameter names in binding-binder order.
  final List<String> parameters;

  /// Matchable patterns for the target class arguments.
  final List<InstanceTargetPattern> targetPatterns;

  /// Canonical lookup key for the ordered [targetPatterns] list.
  final String targetPatternKey;

  /// Constraints the instance must discharge before selection.
  final List<InstanceConstraint> constraints;

  /// The impl declaration's level-parameter names, in binding order.
  final List<String> levelParameters;

  /// The class-level arguments of the instance's dictionary type, one per
  /// class level parameter, expressed over [levelParameters].
  final List<Level> classLevels;

  /// The first head, or the joined tuple for a multi-parameter class.
  /// Retained for single-parameter callers and diagnostics.
  String get targetHead =>
      targetHeads.length == 1 ? targetHeads.single : targetHeads.join('_');

  /// Creates instance info.
  const InstanceInfo(
    this.targetType,
    this.targetHeads,
    this.bindingName, {
    required this.targetArities,
    this.targetWildcards = const [],
    this.targetParameters = const [],
    this.parameters = const [],
    this.targetPatterns = const [],
    this.targetPatternKey = '',
    this.constraints = const [],
    this.levelParameters = const [],
    this.classLevels = const [],
  });
}

// ---------------------------------------------------------------------------
// Import state
// ---------------------------------------------------------------------------

/// The last top-environment prefix evaluated for a [Ctx].
///
/// Elaboration appends bindings and inductive declarations, so successive
/// [TopEnv] instances share a prefix of the previous one. The cache records
/// the prefix the entries were evaluated for; [TopEnv.toCtx] reuses the
/// entries when the new prefix matches by object identity and evaluates only
/// the appended declarations.
final class _TopEntriesCache {
  /// The binding prefix the entries were evaluated for.
  final List<TopBinding> bindings;

  /// The inductive declarations visible when the entries were evaluated.
  final List<DataDecl> dataDecls;

  /// The evaluated entries for [bindings], in name order.
  final Map<String, TopBindingEntry> entries;

  /// Creates a cache snapshot.
  const _TopEntriesCache(this.bindings, this.dataDecls, this.entries);
}

/// Default budget for instance search.
///
/// Each recursive constraint discharge or derived-subclass search consumes
/// one unit. A search that revisits an active goal reports
/// [InstanceSearchCycle] before the budget is consulted; a non-cyclic chain
/// that exhausts the budget reports [InstanceSearchDepthExceeded].
const int defaultInstanceSearchBackstop = 64;

/// Encapsulates all mutable state for import resolution within a
/// single pipeline run.  Replaces the three module-level globals
/// (`currentImportPath`, `importedPaths`, `_importStack`) so that
/// import resolution is self-contained and re-entrant.
final class ImportState {
  /// The maximum number of recursive instance-search steps for one
  /// top-level search. Must be greater than zero.
  final int instanceSearchBackstop;

  /// The absolute path of the file currently being elaborated, used to
  /// resolve relative import paths.  Set by the pipeline before
  /// elaboration.
  String? currentImportPath;

  /// Set of paths that have already been fully imported in the current
  /// pipeline run.  Makes repeated imports of the same file
  /// idempotent.  Reset per top-level file by the pipeline.
  final Set<String> importedPaths = {};

  /// Stack of import paths currently being processed, for cycle
  /// detection.
  final List<String> importStack = [];

  /// Map from resolved file path to [SourceFile], populated during
  /// import processing so error-reporting code can find the correct
  /// source text for a span that originated in an imported file.
  final Map<String, SourceFile> sourceFiles = {};

  /// Source file for each imported declaration name. Unlike span offsets,
  /// names remain unambiguous across imported files after resolution.
  final Map<String, String> definitionFiles = {};

  /// Declaration span for each imported declaration name.
  final Map<String, DoxaSpan> definitionSpans = {};

  /// Restore points before [push]; matches [importStack] depth.
  final List<String?> _prevPaths = [];

  /// Push [resolvedPath] onto the import stack and set it as the
  /// current import path.
  void push(String resolvedPath) {
    _prevPaths.add(currentImportPath);
    currentImportPath = resolvedPath;
    importStack.add(resolvedPath);
  }

  /// Pop the import stack and restore the previous [currentImportPath].
  void pop() {
    currentImportPath = _prevPaths.removeLast();
    importStack.removeLast();
  }

  /// Resolve [importPath] relative to [currentImportPath].
  ///
  /// Package specifiers resolve through the nearest
  /// `.dart_tool/package_config.json`; when that fails the error is reported
  /// at [span], the location of the import declaration.
  String resolvePath(
    String importPath, {
    DoxaSpan span = const DoxaSpan(-1, -1),
  }) {
    try {
      return resolveImportPath(importPath, currentImportPath!);
    } on PackageImportError catch (e) {
      throw ImportPackageNotFound(
        importPath: e.importPath,
        packageName: e.packageName,
        currentFile: e.currentFile,
        configPath: e.configPath,
        span: span,
        malformedSpecifier: e.malformedSpecifier,
      );
    }
  }

  /// Look up the source being processed, or `null` for the top-level file.
  ///
  /// A [DoxaSpan] is local to its source file, so its numeric offsets cannot
  /// identify that file among imports. Import processing keeps
  /// [currentImportPath] aligned with the declaration being elaborated.
  SourceFile? sourceFileFor(DoxaSpan span) {
    if (span.isSynthetic) return null;
    final path = currentImportPath;
    return path == null ? null : sourceFiles[path];
  }

  /// The last evaluated top-environment prefix.
  ///
  /// Kept on the import state because the state is threaded through every
  /// declaration of a run; a [TopEnv] instance is rebuilt per declaration, so
  /// an instance field would not survive the next call.
  _TopEntriesCache? _topEntriesCache;

  /// Creates a new, empty import state.
  ///
  /// [instanceSearchBackstop] is the recursive instance-search budget; it
  /// must be greater than zero.
  ImportState({this.instanceSearchBackstop = defaultInstanceSearchBackstop}) {
    if (instanceSearchBackstop < 1) {
      throw ArgumentError.value(
        instanceSearchBackstop,
        'instanceSearchBackstop',
        'must be greater than zero',
      );
    }
  }
}

/// Derive module prefix from file path: "nat.doxa" → "Nat",
/// "foo/bar.doxa" → "Bar".
String _modulePrefix(String path) {
  final filename = path.split('/').last.split('\\').last;
  final stem =
      filename.endsWith('.doxa')
          ? filename.substring(0, filename.length - '.doxa'.length)
          : filename;
  if (stem.isEmpty) return stem;
  return stem[0].toUpperCase() + stem.substring(1);
}

// ---------------------------------------------------------------------------
// Local scope
// ---------------------------------------------------------------------------

/// A cons-list of locally bound names, most-recently-bound at the head.
///
/// de Bruijn index i refers to the i-th entry from the head. Lookups are
/// linear, but lookups happen once per name reference in source, which
/// is bounded by source size, not by anything the checker or evaluator
/// does.
sealed class _LocalScope {
  const _LocalScope();

  /// Push [name] as the new innermost binding.
  _LocalScope push(String name, [DoxaSpan span = DoxaSpan.synthetic]) =>
      _LocalCons(name, span, this);

  /// Return the index and binder span for [name], or null if it is absent.
  (int, DoxaSpan)? lookup(String name) {
    var i = 0;
    var s = this;
    while (true) {
      switch (s) {
        case _LocalNil():
          return null;
        case _LocalCons(:final name_, :final span, :final rest):
          if (name_ == name) return (i, span);
          i += 1;
          s = rest;
      }
    }
  }

  /// Return the de Bruijn index of [name], or -1 if it is absent.
  int indexOf(String name) => lookup(name)?.$1 ?? -1;
}

final class _LocalNil extends _LocalScope {
  const _LocalNil();
}

final class _LocalCons extends _LocalScope {
  // The binder name. Trailing-underscore to avoid shadowing `name` in
  // the enclosing class's `lookup`.
  final String name_;
  final DoxaSpan span;
  final _LocalScope rest;
  const _LocalCons(this.name_, this.span, this.rest);
}

/// A single `fun` binder (type-param or value-param) after
/// normalization. Type-params with icity `implicit` come
/// from the source `{A: Type}` form; everything else is explicit.
final class _FunBinder {
  /// The binder's source name.
  final String name;

  /// The binder's kind / value type annotation.
  final SExpr type;

  /// Explicit vs. implicit. Implicits are elided at call
  /// sites and filled in by unification.
  final Icit icit;

  /// The source span of [name], or synthetic for generated binders.
  final DoxaSpan span;

  const _FunBinder(
    this.name,
    this.type,
    this.icit, [
    this.span = DoxaSpan.synthetic,
  ]);
}

// ---------------------------------------------------------------------------
// Elaborator state (bidirectional)
// ---------------------------------------------------------------------------

/// The bundle of state threaded through the bidirectional elaborator.
///
/// Holds:
///   * [topEnv]: the surface-side view of the current program, needed
///     for name resolution (`SIdentKind`/`SDotKind`), data-registry
///     lookups, and the scratch-env machinery used when elaborating
///     mutual-block members.
///   * [ctx]: the kernel-side typing context: owns the parallel
///     [Env], local types, the inductive registry, and the shared
///     [MetaContext]. Extended in lock-step with
///     [names] whenever a binder is introduced.
///   * [names]: the elaborator-local name stack used to turn source
///     identifiers into de Bruijn indices. Kept separate from [ctx]
///     because the kernel does not need names and the checker path
///     would pay for a parallel name list on every extension.
///
/// Populated and consumed as each syntactic form is elaborated through
/// `_inferExpr` / `_checkExpr`.
final class _ElabState {
  /// The current top-level environment.
  final TopEnv topEnv;

  /// The kernel typing context (includes env, metas, dataDecls).
  final Ctx ctx;

  /// The elaborator-local name stack (de Bruijn resolution).
  final _LocalScope names;

  /// The class whose declaration is being elaborated, when any.
  ///
  /// While a class's law fields elaborate, a bare method reference
  /// resolves through this class first, then its parents. Elsewhere the
  /// field is null and bare resolution uses the local dictionaries and
  /// the class registry.
  final String? currentClass;

  /// The instance method being elaborated, when any.
  ///
  /// While an `impl` method body elaborates, resolution sees the current
  /// instance as a direct provider for its own class and resolves earlier
  /// methods to their field values. Elsewhere the field is null and
  /// resolution is unchanged.
  final _InstanceMethodScope? instanceScope;

  /// Names pre-bound for the enclosing recursive block, when one is active.
  final Set<String> recursiveBlockMembers;

  /// Name used in diagnostics for the enclosing recursive declaration.
  final String? recursiveOwner;

  const _ElabState(
    this.topEnv,
    this.ctx,
    this.names, {
    this.currentClass,
    this.instanceScope,
    this.recursiveBlockMembers = const <String>{},
    this.recursiveOwner,
  });

  /// Extend state with a new binder [name] of [type]. The [ctx] gains
  /// a fresh neutral at the current level; [names] gains the name at
  /// the head so [lookupLocal] returns index 0 for it.
  _ElabState push(
    String name,
    Value type, [
    DoxaSpan span = DoxaSpan.synthetic,
  ]) => _ElabState(
    topEnv,
    ctx.extend(type),
    names.push(name, span),
    currentClass: currentClass,
    instanceScope: instanceScope,
    recursiveBlockMembers: recursiveBlockMembers,
    recursiveOwner: recursiveOwner,
  );

  /// Extend state with a let-bound binder whose type and concrete
  /// [value] are both known (the `_inferExpr(SLet)` path). Uses
  /// [Ctx.extendWith] so subsequent
  /// `_inferExpr` calls evaluate the body under an env carrying the
  /// actual bound value; the body's inferred type is then already
  /// correct in the outer scope without a post-hoc substitution.
  _ElabState pushWith(
    String name,
    Value type,
    Value value, [
    DoxaSpan span = DoxaSpan.synthetic,
  ]) => _ElabState(
    topEnv,
    ctx.extendWith(type, value),
    names.push(name, span),
    currentClass: currentClass,
    instanceScope: instanceScope,
    recursiveBlockMembers: recursiveBlockMembers,
    recursiveOwner: recursiveOwner,
  );

  /// Look up a local [name]: returns (index, type, binder span) or null if it does
  /// not name a local binder. The index is a de Bruijn index into
  /// [ctx]; the type is the value-level type bound there.
  (int, Value, DoxaSpan)? lookupLocal(String name) {
    final local = names.lookup(name);
    if (local == null) return null;
    return (local.$1, ctx.lookupType(local.$1), local.$2);
  }
}

/// Resolution and lowering state for one instance method body.
///
/// Created per provided `impl` method and shared by the `_ElabState`
/// copies made while the body elaborates. Selection hooks mutate the
/// usage flags and self-call spans; the enclosing `_elabImpl` reads them
/// after the body elaborates to decide whether to emit a helper binding
/// and which termination check to run.
final class _InstanceMethodScope {
  /// The class being implemented.
  final String className;

  /// The method whose body is elaborating.
  final String currentMethod;

  /// Position of [currentMethod] in the class's method order.
  final int currentIndex;

  /// Class method names in declaration order.
  final List<String> methodNames;

  /// Method name to position in [methodNames].
  final Map<String, int> methodIndex;

  /// The instance's class argument values at the instance binder depth.
  final List<Value> argValues;

  /// Names of the class methods declared by ancestor classes.
  final Set<String> parentMethodNames;

  /// Number of leading instance binders in the elaborated method context.
  final int implBinderCount;

  /// Field terms for methods declared before [currentMethod], at the
  /// instance binder depth.
  final Map<String, Term> earlierFieldTerms;

  /// Field types for methods declared before [currentMethod], evaluated
  /// under the instance binders.
  final Map<String, Value> earlierFieldTypes;

  /// The current method's field type, evaluated under the instance binders.
  final Value currentFieldType;

  /// Deterministic top-level helper name reserved for this method.
  final String helperName;

  /// Level arguments for references to the helper binding.
  final List<Level> helperLevels;

  /// Pending source spans for class-qualified references to later methods
  /// of the current class, recorded at name resolution and consumed when the
  /// implicit dictionary is selected. Local dictionary selection discards
  /// the span; current-instance selection uses it for the diagnostic.
  final Map<String, List<DoxaSpan>> _qualifiedLaterSpans = {};

  /// Record a qualified later-method reference span for [methodName].
  void pushQualifiedLaterSpan(String methodName, DoxaSpan span) {
    (_qualifiedLaterSpans[methodName] ??= <DoxaSpan>[]).add(span);
  }

  /// Remove and return the most recent qualified later-method span.
  DoxaSpan? popQualifiedLaterSpan(String methodName) {
    final spans = _qualifiedLaterSpans[methodName];
    if (spans == null || spans.isEmpty) return null;
    final span = spans.removeLast();
    if (spans.isEmpty) _qualifiedLaterSpans.remove(methodName);
    return span;
  }

  /// Whether any reference in the body resolved through the current
  /// instance (self recursion or an earlier method).
  bool usedCurrentInstance = false;

  /// Spans of references that resolved to the current method itself.
  final Set<DoxaSpan> selfSpans = <DoxaSpan>{};

  /// Spans of unapplied references that would resolve to the current method
  /// but fail elaboration before selection. Termination checking reports
  /// them with the standard diagnostic.
  final Set<DoxaSpan> unappliedSelfSpans = <DoxaSpan>{};

  _InstanceMethodScope({
    required this.className,
    required this.currentMethod,
    required this.currentIndex,
    required this.methodNames,
    required this.methodIndex,
    required this.argValues,
    required this.parentMethodNames,
    required this.implBinderCount,
    required this.earlierFieldTerms,
    required this.earlierFieldTypes,
    required this.currentFieldType,
    required this.helperName,
    required this.helperLevels,
  });
}

// ---------------------------------------------------------------------------
// Top-level environment
// ---------------------------------------------------------------------------

/// A single entry in the top-level environment produced by elaboration.
///
/// Top-level bindings are definitions with a declared [type] and a
/// fully-elaborated [term] body. The elaborator also publishes the
/// [span] at which the name was declared, to support
/// [DuplicateDeclaration] diagnostics.
final class TopBinding {
  /// The declared name.
  final String name;

  /// The type Term (already elaborated).
  final Term type;

  /// The value Term (already elaborated).
  final Term term;

  /// The source span of the declaration.
  final DoxaSpan span;

  /// For a structurally-recursive `fun`, the position of the designated
  /// decreasing argument in the elaborated lambda telescope and the
  /// number of binders in that telescope. The telescope includes implicit
  /// type parameters and inserted typeclass dictionaries; the dictionary
  /// binders follow the value parameters, matching [_funBinders]. Both
  /// fields are null for non-recursive bindings. Threaded into
  /// [TopBindingEntry] so eval can build a guarded [VFun].
  final int? recDecreasingArg;

  /// The number of binders in a recursive `fun`'s elaborated lambda
  /// chain, including implicit type parameters and inserted typeclass
  /// dictionaries. Null iff [recDecreasingArg] is null.
  final int? recArity;

  /// When true, this binding is opaque (never unfolds during conversion).
  final bool isOpaque;

  /// Ordered source names of the binding's level parameters.
  final List<String> levelParams;

  /// The automatic termination encoding selected for a `fun` binding.
  ///
  /// `acc-rect` for a single-measure function encoded by
  /// `_encodeMeasuredFun`, `lexicographic-tuple` for a two-parameter
  /// lexicographic function encoded by `_encodeLexFun`, and null for
  /// structural recursion or when no encoding was produced. This is semantic
  /// metadata for export; the core term does not inspect it.
  final String? terminationEncoding;

  /// Whether `_MeasureEncodingRewriter._recursorMatch` lowered a nested
  /// match on the measured parameter to a dependent `Nat.rec` or `Nat.ind`.
  ///
  /// Semantic provenance only; false when the rewriter did not lower a
  /// nested measured match.
  final bool nestedMeasuredMatch;

  /// When true, this binding is a mutual-block pre-binding.
  ///
  /// `_elabFunBlock` pass 1 registers a member's signature before any
  /// sibling body is elaborated; the binding has a real [type] but no
  /// elaborated value yet, so its [term] is [TUnknown]. The expression
  /// shim stubs such bindings at an `NTop` neutral instead of
  /// evaluating the stub, so a sibling's body never sees a fake value.
  final bool isPreBinding;

  /// The source method name when this binding is an internal top-level
  /// helper lowered from an instance method body. Null for ordinary
  /// declarations and for the instance binding itself.
  final String? instanceHelperMethod;

  /// Creates a top-level binding.
  const TopBinding({
    required this.name,
    required this.type,
    required this.term,
    required this.span,
    this.recDecreasingArg,
    this.recArity,
    this.isOpaque = false,
    this.levelParams = const <String>[],
    this.terminationEncoding,
    this.nestedMeasuredMatch = false,
    this.isPreBinding = false,
    this.instanceHelperMethod,
  });
}

/// A co-recursive group of `fun` bindings.
///
/// A [CorecursiveGroup] is a set of [TopBinding]s that form an
/// atomic scoping unit: they must all be in `Ctx` before any of their
/// bodies is type-checked, because each member's body may reference
/// any member (itself or siblings). Mutual-block declarations
/// (`fun f ... and fun g ...`) produce one group with all members;
/// a single recursive `fun` produces a one-member group.
///
/// Rationale for first-class group structure (vs. a boolean flag on
/// each binding): matches industry practice (Coq's `Fixpoint ... with`,
/// Lean's `mutual def`, Agda's `mutual`). Recursive groups are atomic
/// in the CIC discipline, the checker scopes them together. Carrying
/// the group as a structured value means:
///
///   * The check pipeline scopes the right bindings together without
///     guessing boundaries (critical when a file has multiple mutual
///     blocks side-by-side).
///   * Later analyses (block-wide termination analysis, per-group
///     meta-variable scoping) get group metadata as first-class input
///     rather than having to re-derive it.
///   * LSP / browser-demo tooling can render a group as one unit.
///
/// Absent (i.e. `null` on [DeclResult.corecursiveGroup]) for plain
/// non-recursive bindings (`val`, `type`, auto-emitted `T.rec`,
/// non-recursive `fun`); populated only on recursive/mutual paths.
final class CorecursiveGroup {
  /// The group's members, aligned with [DeclResult.bindings].
  final List<CorecursiveMember> members;

  /// Separate recursion groups within [members], when one declaration
  /// lowers more than one independent recursive helper. Export emits one
  /// group record per part; checking still pre-scopes all [members]
  /// together. Null means [members] is the single group.
  final List<CorecursiveGroup>? parts;

  /// Creates a co-recursive group.
  const CorecursiveGroup(this.members, {this.parts});
}

/// A single member of a [CorecursiveGroup].
///
/// Carries the surface [SFunKind] alongside the binding index as
/// "provenance": later passes (termination analysis, metavariable
/// scoping, diagnostics) need the originating surface syntax for
/// rich error messages and per-member analysis. The core `check()`
/// function remains pure, it never reads [surfaceKind]; the field
/// is orchestrator/tooling metadata.
final class CorecursiveMember {
  /// Index into the containing [DeclResult.bindings].
  final int bindingIndex;

  /// The surface `fun` declaration this member came from.
  ///
  /// Provenance only, consumed by orchestrators (CLI), diagnostics,
  /// and later analysis passes; not by the core type-checker.
  final SFunKind surfaceKind;

  /// Creates a co-recursive-group member.
  const CorecursiveMember(this.bindingIndex, this.surfaceKind);
}

/// The accumulated top-level environment after elaborating declarations.
///
/// Provides [Ctx] and [Env] views for the checker and evaluator, plus
/// name lookup for references in later declarations. This
/// additionally carries the [dataDecls] registry (see [DataDecl]) so
/// the checker can look up inductive type declarations and their
/// constructors.
final class TopEnv {
  /// The declarations in source order.
  final List<TopBinding> bindings;

  /// The inductive-type declarations in source order.
  ///
  /// Separate from [bindings] because inductive declarations contribute
  /// structured information (parameter/index/constructor telescopes)
  /// that the type checker needs to inspect, not just a type and a
  /// value. Name resolution for the data type itself and its
  /// constructors still flows through [bindings] so `indexOfFromEnd`
  /// works uniformly for all kinds of top-level names.
  final List<DataDecl> dataDecls;

  /// The typeclass registry: class name → [ClassInfo].
  ///
  /// Populated by `typeclass` declarations and consulted by instance
  /// resolution during implicit argument insertion.
  final Map<String, ClassInfo> classRegistry;

  /// Namespace-qualified name index: prefix → set of unqualified names
  /// available under that prefix.
  ///
  /// Built during import processing and data-decl elaboration.
  /// Consulted by dotted-name resolution to resolve `Nat.plus` as
  /// `plus` in the `Nat` namespace.
  final Map<String, Set<String>> namespaceBindings;

  /// The import resolution state for the current pipeline run.
  ///
  /// Carried on every [TopEnv] so that `_elabDecl` (and transitively
  /// `_processImport`) can resolve relative paths, detect cycles, and
  /// enforce import idempotency without reaching for module-level
  /// mutable globals.  Defaults to a fresh [ImportState] when the
  /// caller does not provide one (e.g. tests, the prelude).
  final ImportState importState;

  /// Creates a top environment wrapping [bindings] and optional
  /// inductive [dataDecls], [classRegistry], [namespaceBindings],
  /// and [importState].
  TopEnv(
    this.bindings, [
    this.dataDecls = const <DataDecl>[],
    this.classRegistry = const {},
    this.namespaceBindings = const {},
    ImportState? importStateArg,
  ]) : importState = importStateArg ?? ImportState();

  /// The empty top environment.
  static final empty = TopEnv(<TopBinding>[]);

  /// Look up a name qualified by namespace prefix.
  /// Returns true if [name] is registered under [namespace].
  bool lookupQualified(String namespace, String name) {
    final ns = namespaceBindings[namespace];
    return ns != null && ns.contains(name);
  }

  /// Look up a name's 1-based index from the end of the list.
  ///
  /// Returns -1 if not found. Used by elaboration to turn source
  /// references to top-level names into de Bruijn indices relative to
  /// the local scope. The caller is responsible for adjusting the index
  /// by [localDepth] (the current local binder depth).
  int indexOfFromEnd(String name) {
    for (var i = bindings.length - 1; i >= 0; i--) {
      if (bindings[i].name == name) {
        return bindings.length - 1 - i;
      }
    }
    return -1;
  }

  /// The span of an existing binding with [name], or null.
  ///
  /// Searches both [bindings] and [dataDecls], a `data Nat` must be
  /// visible to duplicate-declaration diagnostics even before its
  /// name is registered as a [TopBinding]. Returns the
  /// first match in declaration order.
  DoxaSpan? spanOf(String name) {
    for (final b in bindings) {
      if (b.name == name) return b.span;
    }
    for (final d in dataDecls) {
      if (d.name == name) return d.span;
      for (final c in d.ctors) {
        if (c.name == name) return c.span;
      }
    }
    return null;
  }

  /// Look up an inductive-type declaration by name, or null if absent.
  DataDecl? lookupData(String name) {
    for (final d in dataDecls) {
      if (d.name == name) return d;
    }
    return null;
  }

  /// Look up a constructor by its parent data name and its own name,
  /// or null if absent.
  CtorDecl? lookupCtor(String dataName, String ctorName) {
    final data = lookupData(dataName);
    if (data == null) return null;
    for (final c in data.ctors) {
      if (c.name == ctorName) return c;
    }
    return null;
  }

  /// The [Ctx] representing this top environment to the type checker.
  ///
  /// Top-level bindings go into the parallel [Env.topBindings] map
  /// (via [CNil.withRegistries]), NOT
  /// into a CCons chain. The Ctx chain is reserved for local binders
  /// introduced by [Ctx.extend] / [Ctx.extendWith]. References to
  /// top-level names resolve through [TTop(name)] at eval time.
  ///
  /// Each binding is evaluated in an env that already has all prior
  /// bindings registered, so later bindings can reference earlier
  /// ones via TTop without an out-of-scope error.
  Ctx toCtx({MetaContext? metas}) => CNil.withRegistries(
    dataDecls: dataDecls,
    topBindings: _evaluatedEntries(),
    metas: metas,
  );

  /// The evaluated entries for [bindings], reusing the cached prefix.
  ///
  /// Shared by [toCtx] and the elaborator's shim state so both see the same
  /// entries. Each binding's type and term evaluate in an env with all
  /// earlier entries registered. The previous call's prefix is reused when
  /// the current binding and inductive lists start with the same objects.
  /// Elaboration appends to both lists, so a cached prefix entry is the value
  /// a fresh evaluation would produce: the cache never spans a changed
  /// binding, a changed data declaration, or a reordered list.
  ///
  /// A mutual-block pre-binding is installed as an `NTop` neutral, matching
  /// the elaborator's pass-2 scratch environment, and its type has the
  /// `bodyIsNormal` hint stripped because the closures were built at the
  /// block's binder depth.
  Map<String, TopBindingEntry> _evaluatedEntries() {
    final cache = importState._topEntriesCache;
    Map<String, TopBindingEntry> entries;
    var start = 0;
    if (cache != null &&
        _sharesPrefix(cache.bindings, bindings) &&
        _samePrefix(cache.dataDecls, dataDecls)) {
      if (cache.bindings.length <= bindings.length) {
        entries = Map<String, TopBindingEntry>.of(cache.entries);
        start = cache.bindings.length;
      } else {
        // The cached list is longer: the elaborator cached a scratch
        // environment that pre-binds the declaration under check, and the
        // check now asks for the environment without that binding. The
        // entries for the shared prefix were evaluated under the same
        // earlier bindings, so reuse them and drop the extras. Re-evaluating
        // here costs one full pass over the environment per `fun`
        // declaration; with the rational closure imported that is about
        // 1.6 s (tool/algebravec_profile.dart).
        entries = <String, TopBindingEntry>{};
        var complete = true;
        for (var i = 0; i < bindings.length; i++) {
          final entry = cache.entries[bindings[i].name];
          if (entry == null) {
            complete = false;
            break;
          }
          entries[bindings[i].name] = entry;
        }
        if (complete) {
          start = bindings.length;
        } else {
          entries.clear();
        }
      }
    } else {
      entries = <String, TopBindingEntry>{};
    }
    // Dependency-order resolution appends a declaration whose term can
    // name a declaration later in source order (an impl embedding a later
    // parent dictionary). Evaluate newly appended entries in dependency
    // order when such a forward reference exists; keep the sequential path
    // unchanged for in-order programs.
    var needsForwardEvaluation = false;
    final newNameIndex = <String, int>{
      for (var i = start; i < bindings.length; i++) bindings[i].name: i,
    };
    final dependencies = <int, Set<int>>{};
    for (var i = start; i < bindings.length; i++) {
      final names = <String>{};
      _forEachTopReference(bindings[i].type, names.add);
      _forEachTopReference(bindings[i].term, names.add);
      final targets = <int>{};
      for (final name in names) {
        final target = newNameIndex[name];
        if (target != null && target != i) {
          targets.add(target);
          if (target > i) needsForwardEvaluation = true;
        }
      }
      dependencies[i] = targets;
    }
    if (needsForwardEvaluation) {
      final working = Map<String, TopBindingEntry>.of(entries);
      final order = _dependencyOrder(start, bindings.length, dependencies);
      for (final i in order) {
        final b = bindings[i];
        working[b.name] = _evaluatedEntry(b, working, dataDecls);
      }
      final ordered = <String, TopBindingEntry>{};
      for (final name in entries.keys) {
        final value = working[name];
        if (value != null) ordered[name] = value;
      }
      for (var i = start; i < bindings.length; i++) {
        final name = bindings[i].name;
        ordered[name] = working[name]!;
      }
      working
        ..clear()
        ..addAll(ordered);
      entries = working;
    } else {
      for (var i = start; i < bindings.length; i++) {
        final b = bindings[i];
        entries[b.name] = _evaluatedEntry(b, entries, dataDecls);
      }
    }
    importState._topEntriesCache = _TopEntriesCache(
      List<TopBinding>.unmodifiable(bindings),
      List<DataDecl>.unmodifiable(dataDecls),
      Map<String, TopBindingEntry>.of(entries),
    );
    return entries;
  }
}

/// Evaluate one top-level binding against the already-evaluated [entries].
TopBindingEntry _evaluatedEntry(
  TopBinding b,
  Map<String, TopBindingEntry> entries,
  List<DataDecl> dataDecls,
) {
  final env = ENil.withRegistries(dataDecls: dataDecls, topBindings: entries);
  var typeV = eval(b.type, env);
  final Value valueV;
  if (b.isPreBinding) {
    valueV = VNeutral(NTop(b.name));
    typeV = _stripBodyIsNormal(typeV);
  } else {
    valueV = eval(b.term, env);
  }
  return TopBindingEntry(
    typeV,
    valueV,
    recDecreasingArg: b.recDecreasingArg,
    recArity: b.recArity,
    isOpaque: b.isOpaque,
    levelParamCount: b.levelParams.length,
    declaredType: b.type,
    declaredTerm: b.term,
  );
}

/// Order [start]..[end] so each binding's referenced bindings evaluate
/// before it when possible; ties and dependency cycles stay in source
/// order. Lambda bodies make a self or mutual reference safe in source
/// order, so a cycle falls back to the smallest remaining index.
List<int> _dependencyOrder(
  int start,
  int end,
  Map<int, Set<int>> dependencies,
) {
  final remaining = <int>{for (var i = start; i < end; i++) i};
  final order = <int>[];
  while (remaining.isNotEmpty) {
    var picked = -1;
    for (final i in remaining) {
      final ready = dependencies[i]!.every((dep) => !remaining.contains(dep));
      if (ready) {
        picked = i;
        break;
      }
    }
    if (picked < 0) {
      picked = remaining.reduce((a, b) => a < b ? a : b);
    }
    remaining.remove(picked);
    order.add(picked);
  }
  return order;
}

/// Visit every top-level binding name referenced by [term].
void _forEachTopReference(Term term, void Function(String name) visit) {
  switch (term) {
    case TType() || TUnknown() || TProp() || TSProp() || TBound():
    case TFree() || TMeta():
      return;
    case TTop(:final name):
      visit(name);
    case TApp(:final fn, :final arg):
      _forEachTopReference(fn, visit);
      _forEachTopReference(arg, visit);
    case TProj(:final expr):
      _forEachTopReference(expr, visit);
    case TLam(:final domain, :final body):
      _forEachTopReference(domain, visit);
      _forEachTopReference(body, visit);
    case TLet(:final domain, :final bound, :final body):
      _forEachTopReference(domain, visit);
      _forEachTopReference(bound, visit);
      _forEachTopReference(body, visit);
    case TData(:final args):
      for (final arg in args) {
        _forEachTopReference(arg, visit);
      }
    case TRec(:final motiveSort):
      if (motiveSort != null) _forEachTopReference(motiveSort, visit);
    case TMutualRec(:final motiveSorts):
      for (final sort in motiveSorts) {
        if (sort != null) _forEachTopReference(sort, visit);
      }
    case TConstr(:final args):
      for (final arg in args) {
        _forEachTopReference(arg, visit);
      }
    case TPi(:final domain, :final codomain):
      _forEachTopReference(domain, visit);
      _forEachTopReference(codomain, visit);
    case TMatch(:final scrutinee, :final motive, :final cases):
      _forEachTopReference(scrutinee, visit);
      if (motive != null) _forEachTopReference(motive, visit);
      for (final arm in cases) {
        _forEachTopReference(arm.body, visit);
      }
    case TQuot(:final carrier, :final relation, :final sort):
      _forEachTopReference(carrier, visit);
      _forEachTopReference(relation, visit);
      _forEachTopReference(sort, visit);
    case TQuotMk(:final arg, :final sort):
      _forEachTopReference(arg, visit);
      _forEachTopReference(sort, visit);
    case TQuotLift(:final fn, :final proof):
      _forEachTopReference(fn, visit);
      _forEachTopReference(proof, visit);
    case TQuotSound(:final lhs, :final rhs, :final proof):
      _forEachTopReference(lhs, visit);
      _forEachTopReference(rhs, visit);
      _forEachTopReference(proof, visit);
    case TQuotInd(:final motive, :final proof):
      _forEachTopReference(motive, visit);
      _forEachTopReference(proof, visit);
  }
}

/// Whether either list starts with exactly the objects in the other.
///
/// The elaborator caches scratch environments that pre-bind the declaration
/// under check; a later lookup of the same environment without that binding
/// shares the whole prefix. Reusing it is sound: an entry at position `i` is
/// evaluated under positions `0..i-1` only, so the extra trailing bindings do
/// not affect it. The trimmed map drops the extras, so the pre-binding is not
/// visible in the shorter environment.
bool _sharesPrefix<T>(List<T> left, List<T> right) {
  final length = left.length < right.length ? left.length : right.length;
  for (var i = 0; i < length; i++) {
    if (!identical(left[i], right[i])) return false;
  }
  return true;
}

/// Whether [current] starts with exactly the objects in [cached].
bool _samePrefix<T>(List<T> cached, List<T> current) {
  if (cached.length > current.length) return false;
  for (var i = 0; i < cached.length; i++) {
    if (!identical(cached[i], current[i])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

/// Elaborate a [SExpr] into a kernel [Term] in an empty local scope.
///
/// Any top-level references are resolved against [topEnv]; any free
/// name not in [topEnv] raises [UnresolvedName]. The produced term is
/// in fully de-Bruijn-indexed form (no [TFree]) and is valid input to
/// the evaluator.
///
/// Implicit arguments are inserted at application sites. Solved
/// metavariables are inlined before the term is returned; an unsolved
/// metavariable remains a [TMeta].
Term elabExpr(TopEnv topEnv, SExpr expr) => elabExprWithType(topEnv, expr).term;

/// Elaborate [expr] with a fresh [MetaContext] and return the term and
/// its type.
///
/// [elabExpr] discards the type; callers that display a type without
/// re-inferring the term use this entry point. Re-inferring a bare
/// constructor term is not possible, because [infer] requires the full
/// constructor spine, while elaboration resolves the constructor to its
/// signature.
///
/// Solved metavariables are inlined into both returned terms. An
/// unsolved metavariable remains a [TMeta] and renders as a
/// metavariable.
({Term term, Term type}) elabExprWithType(TopEnv topEnv, SExpr expr) {
  final metas = MetaContext();
  final state = _shimState(topEnv, const _LocalNil(), metas: metas);
  var (term, typeValue) = _inferExpr(state, expr);
  // An application can end on a trailing implicit binder, such as the
  // dictionary of `equals zero zero`. Infer mode does not consume it in the
  // application loop, so finish it here. A bare identifier keeps its full
  // signature; a partial application keeps the explicit Pi that remains.
  if (expr.kind is SAppKind) {
    (term, typeValue) = _insertImplicits(state, term, typeValue, expr.span);
  }
  final level = state.ctx.level;
  final type = quote(level, typeValue);
  return (
    term: inlineSolvedMetas(term, metas, outerDepth: level),
    type: inlineSolvedMetas(type, metas, outerDepth: level),
  );
}

/// Elaborate [expr] against [topEnv] with local binder [names] (innermost first).
///
/// Constructs a [_LocalScope] from [names] and delegates to [_elabExpr].
/// Each local name becomes a de Bruijn binder whose type is the
/// internal unknown marker; the resulting term has correct de Bruijn
/// indices for the given local names. The calling tactic's own [infer]
/// pass uses the real [TacticState.ctx] for type checking.
Term elabExprInScope(
  TopEnv topEnv,
  List<String> names,
  SExpr expr, {
  MetaContext? metas,
}) {
  // names is innermost-first. _LocalScope.push adds to the head,
  // so push outermost-first to get the correct index order.
  var scope = const _LocalNil() as _LocalScope;
  for (var i = names.length - 1; i >= 0; i--) {
    scope = scope.push(names[i]);
  }
  return _elabExpr(topEnv, scope, expr, metas: metas);
}

/// Elaborate [expr] in check mode against [expected], using [ctx]'s
/// real binder types and the innermost-first [binderNames] for name
/// resolution.
///
/// Used by tactic blocks and the REPL so `exact e` sees the same binder
/// types the elaborator uses, and implicit insertion is driven by the
/// goal type.
Term elabCheckInCtx(
  TopEnv topEnv,
  Ctx ctx,
  List<String> binderNames,
  SExpr expr,
  Value expected,
) => _checkExpr(
  _ElabState(topEnv, ctx, _scopeOfNames(binderNames)),
  expr,
  expected,
);

/// Infer [expr] in [ctx]'s real context, resolving names against
/// [binderNames] (innermost first). Used by the `apply` and `rewrite`
/// tactics so the lemma/proof term is elaborated with real binder types
/// and implicit insertion.
(Term, Value) elabInferInCtx(
  TopEnv topEnv,
  Ctx ctx,
  List<String> binderNames,
  SExpr expr,
) => _inferExpr(_ElabState(topEnv, ctx, _scopeOfNames(binderNames)), expr);

/// Type-check every binding in [result] and return the bindings
/// with solved metavariables inlined (see [inlineSolvedMetas]).
///
/// Type-checking uses the running [topEnv] for non-recursive bindings
/// and pre-scopes [result.corecursiveGroup]'s members in Ctx for
/// recursive/mutual bindings: for a single recursive
/// `fun` or a `fun ... and ...` mutual block, all group members are
/// visible in the Ctx under which ANY of their bodies type-check.
/// Each member's `(type, VNeutral(NVar(level)))` self-neutral is
/// installed before any check fires. The body's TBound indices (laid
/// out at elab time against a scratch TopEnv that includes the
/// members) then resolve correctly into this pre-scoped Ctx.
///
/// For non-recursive paths (`val`, `type`, `data`, non-recursive
/// `fun`), [result.corecursiveGroup] is null and the loop falls back
/// to the per-binding check against the running env.
///
/// Meta inlining. After every body is checked (which is
/// where pattern unification fires and meta solutions are
/// committed), we walk each binding's `type` and `term` through
/// [inlineSolvedMetas] to replace any solved `TMeta(id)` with its
/// solution term. This is necessary because [MetaContext] is
/// per-declaration: downstream decls do
/// not see the original decl's meta context, so any raw `TMeta(id)`
/// that survived would resolve opaquely via `eval` to
/// `VNeutral(NMeta(id))` and break conv. See [inlineSolvedMetas]'s
/// block comment for the detailed rationale.
///
/// Returns the bindings from [result] with metas inlined. Callers
/// should use the returned list (not `result.bindings`) when
/// extending the running [topEnv].
///
/// Throws whatever [check] throws ([DoxaCheckError] for type errors,
/// kernel invariant exceptions otherwise).
List<TopBinding> checkDeclResult(TopEnv topEnv, DeclResult result) {
  // Thread the elaboration-time MetaContext onto the check-time Ctx
  // so `_Infer(TMeta)` and `_Conv(NMeta)` follow solutions. Null when
  // the decl never allocated metas; `Ctx.metas` is already nullable.
  final metas = result.metas;
  final group = result.corecursiveGroup;
  final hasInstanceHelpers = result.bindings.any(
    (binding) => binding.instanceHelperMethod != null,
  );
  if (group == null) {
    if (hasInstanceHelpers) {
      // Non-recursive helpers: evaluate their actual guarded entries and
      // install them before checking the instance binding and helpers, so
      // a later field type or body sees the helper's value, not a neutral.
      final baseCtx = _ctxWithMetas(topEnv.toCtx(), metas);
      final entries = _instanceHelperEntries(topEnv, result.bindings, metas);
      final ctx = _ctxWithTopBindings(baseCtx, entries, metas: metas);
      for (final binding in result.bindings) {
        final term =
            metas != null
                ? inlineSolvedMetas(binding.term, metas)
                : binding.term;
        final expectedV = eval(binding.type, ctx.env);
        check(ctx, term, expectedV);
      }
      return _finishDeclBindings(result.bindings, metas);
    }
    if (result.prescopeBindings) {
      // Class projections form a small telescope: a law projection's
      // type may name an operation projection produced by the same
      // declaration. Evaluate each binding's type and install its value
      // before moving on, so earlier siblings resolve. A forward
      // reference has no entry yet and fails. The value installed is the
      // checked term, not a neutral, so a law type that applies an
      // operation projection converts against the dictionary field.
      final baseCtx = _ctxWithMetas(topEnv.toCtx(), metas);
      final stubs = <String, TopBindingEntry>{};
      for (final binding in result.bindings) {
        final ctx = _ctxWithTopBindings(baseCtx, stubs, metas: metas);
        final typeV = eval(binding.type, ctx.env);
        final term =
            metas != null
                ? inlineSolvedMetas(binding.term, metas)
                : binding.term;
        check(ctx, term, typeV);
        final valueV = eval(term, ctx.env);
        stubs[binding.name] = TopBindingEntry(
          typeV,
          valueV,
          isOpaque: binding.isOpaque,
          levelParamCount: binding.levelParams.length,
          declaredType: binding.type,
          declaredTerm: binding.term,
        );
      }
      return _finishDeclBindings(result.bindings, metas);
    }
    // Pre-seed self-referencing bindings (decreases funs that
    // reference themselves via TTop).  Without this, checking the
    // body fails because TTop(name) can't resolve to the binding
    // being checked.
    final needsStub = result.bindings.where((b) => b.isOpaque).toList();
    if (needsStub.isNotEmpty) {
      final baseCtx = _ctxWithMetas(topEnv.toCtx(), metas);
      final stubs = <String, TopBindingEntry>{};
      for (final b in needsStub) {
        final typeV = eval(b.type, baseCtx.env);
        stubs[b.name] = TopBindingEntry(
          typeV,
          VNeutral(NTop(b.name)),
          isOpaque: true,
          levelParamCount: b.levelParams.length,
          declaredType: b.type,
          declaredTerm: b.term,
        );
      }
      final ctx = _ctxWithTopBindings(baseCtx, stubs, metas: metas);
      for (final binding in result.bindings) {
        final expectedV = eval(binding.type, ctx.env);
        check(ctx, binding.term, expectedV);
      }
      return _finishDeclBindings(result.bindings, metas);
    }
    final ctx = _ctxWithMetas(topEnv.toCtx(), metas);
    for (final binding in result.bindings) {
      check(ctx, binding.term, eval(binding.type, ctx.env));
    }
    return _finishDeclBindings(result.bindings, metas);
  }
  // Pre-scope the whole group by installing each member as a stub
  // in topBindings. The stub's type is the member's declared type;
  // the stub's value is `VNeutral(NTop(name))`, a neutral keyed
  // on the member's name, quoting back to `TTop(name)`. During
  // check-time reduction, references to the member stay stuck
  // (conv compares two NTops by name, so `f == f` at the stub
  // level holds as expected).
  //
  // Install all stubs first, THEN check each body against the
  // augmented env. This way self- and sibling-references in any
  // body resolve consistently.
  if (hasInstanceHelpers) {
    final baseCtx = topEnv.toCtx();
    final actualEntries = _instanceHelperEntries(
      topEnv,
      result.bindings,
      metas,
    );
    final groupIndices = {for (final m in group.members) m.bindingIndex};
    final stubs = <String, TopBindingEntry>{
      ...actualEntries,
      for (final m in group.members)
        result.bindings[m.bindingIndex].name: TopBindingEntry(
          eval(result.bindings[m.bindingIndex].type, baseCtx.env),
          VNeutral(NTop(result.bindings[m.bindingIndex].name)),
          isOpaque: result.bindings[m.bindingIndex].isOpaque,
          levelParamCount: result.bindings[m.bindingIndex].levelParams.length,
          declaredType: result.bindings[m.bindingIndex].type,
          declaredTerm: result.bindings[m.bindingIndex].term,
        ),
    };
    final groupCtx = _ctxWithTopBindings(baseCtx, stubs, metas: metas);
    for (var i = 0; i < result.bindings.length; i++) {
      if (!groupIndices.contains(i)) continue;
      final binding = result.bindings[i];
      final term =
          metas != null ? inlineSolvedMetas(binding.term, metas) : binding.term;
      final expectedV = eval(binding.type, groupCtx.env);
      check(groupCtx, term, expectedV);
    }
    final actualCtx = _ctxWithTopBindings(baseCtx, actualEntries, metas: metas);
    for (var i = 0; i < result.bindings.length; i++) {
      if (groupIndices.contains(i)) continue;
      final binding = result.bindings[i];
      final term =
          metas != null ? inlineSolvedMetas(binding.term, metas) : binding.term;
      final expectedV = eval(binding.type, actualCtx.env);
      check(actualCtx, term, expectedV);
    }
    return _finishDeclBindings(result.bindings, metas);
  }
  final baseCtx = topEnv.toCtx();
  final memberTypes = <Value>[];
  final stubs = <String, TopBindingEntry>{};
  for (final m in group.members) {
    final binding = result.bindings[m.bindingIndex];
    final typeV = eval(binding.type, baseCtx.env);
    memberTypes.add(typeV);
    stubs[binding.name] = TopBindingEntry(
      typeV,
      VNeutral(NTop(binding.name)),
      isOpaque: binding.isOpaque,
      levelParamCount: binding.levelParams.length,
      declaredType: binding.type,
      declaredTerm: binding.term,
    );
  }
  // Ctx with the group's stubs installed in topBindings AND the
  // elab-time MetaContext threaded. The local-binder chain is
  // unchanged (the group members are NOT de-Bruijn-indexed
  // they're name-indexed via TTop).
  final groupCtx = _ctxWithTopBindings(baseCtx, stubs, metas: metas);
  // Check each member's body. The inlined term is the one that will be
  // stored; `_finishDeclBindings` audits the solved solutions themselves.
  for (var i = 0; i < group.members.length; i++) {
    final binding = result.bindings[group.members[i].bindingIndex];
    final term =
        metas != null ? inlineSolvedMetas(binding.term, metas) : binding.term;
    check(groupCtx, term, memberTypes[i]);
  }
  return _finishDeclBindings(result.bindings, metas);
}

/// Evaluate the actual guarded entries for instance helper bindings in
/// binding order, installing each into the mutable top-binding map its
/// closures capture so self recursion sees the guarded helper and later
/// helpers see earlier ones.
Map<String, TopBindingEntry> _instanceHelperEntries(
  TopEnv topEnv,
  List<TopBinding> bindings,
  MetaContext? metas,
) {
  final baseEntries = topEnv._evaluatedEntries();
  final result = <String, TopBindingEntry>{};
  for (final binding in bindings) {
    if (binding.instanceHelperMethod == null) continue;
    final entries = <String, TopBindingEntry>{...baseEntries, ...result};
    final env = ENil.withRegistries(
      dataDecls: topEnv.dataDecls,
      topBindings: entries,
      metas: metas,
    );
    final term =
        metas != null ? inlineSolvedMetas(binding.term, metas) : binding.term;
    final typeTerm =
        metas != null ? inlineSolvedMetas(binding.type, metas) : binding.type;
    final valueV = eval(term, env);
    final typeV = eval(typeTerm, env);
    final entry = TopBindingEntry(
      typeV,
      valueV,
      recDecreasingArg: binding.recDecreasingArg,
      recArity: binding.recArity,
      isOpaque: binding.isOpaque,
      levelParamCount: binding.levelParams.length,
      declaredType: typeTerm,
      declaredTerm: term,
    );
    entries[binding.name] = entry;
    result[binding.name] = entry;
  }
  return result;
}

/// when the meta was created, then inline the solutions and return the
/// finalized bindings.
///
/// `_Infer(TMeta)` returns a solved meta's pre-solve `typeExpected`
/// without validating the solution (see the note there). That keeps the
/// kernel from re-inferring a solution in isolation, which rejects
/// legitimate pattern-unification solutions: their quoted stuck forms (a
/// `TMatch` with a null motive, for example) are well-typed only under
/// the expected type they were elaborated against. The audit therefore
/// checks the solution against its own expected type, peeling a λ-chain
/// in lockstep with the expected Pi so the annotations are compared by
/// conversion instead of re-inferred.
///
/// An ill-typed solution, such as the one-argument `Eq.rec` rewrite the
/// tactic engine used to build, is rejected here with
/// [InvalidMetaSolution] instead of being inlined into a stored
/// declaration.
/// Resolve level metavariables through [metas] plus a partial assignment.
Level _resolveWithAssignment(
  Level level,
  MetaContext metas,
  Map<int, Level> assignment,
) {
  Level walk(Level l, Set<int> visiting) => switch (l) {
    LLevel() || LVar() => l,
    LMeta(:final id) => () {
      if (!visiting.add(id)) return l;
      try {
        final assigned = assignment[id];
        if (assigned != null) return walk(assigned, visiting);
        if (id >= 0 && id < metas.levelMetaCount) {
          final entry = metas.lookupLevel(id);
          if (entry is LevelMetaSolved) return walk(entry.solution, visiting);
        }
        return l;
      } finally {
        visiting.remove(id);
      }
    }(),
    LSucc(:final of) => LSucc(walk(of, visiting)),
    LMax(:final lhs, :final rhs) => LMax(
      walk(lhs, visiting),
      walk(rhs, visiting),
    ),
    LImax(:final lhs, :final rhs) => LImax(
      walk(lhs, visiting),
      walk(rhs, visiting),
    ),
  };
  return normalizeLevel(walk(level, <int>{}));
}

void _collectLevelSubterms(Level level, Set<Level> out) {
  out.add(level);
  switch (level) {
    case LSucc(:final of):
      _collectLevelSubterms(of, out);
    case LMax(:final lhs, :final rhs) || LImax(:final lhs, :final rhs):
      _collectLevelSubterms(lhs, out);
      _collectLevelSubterms(rhs, out);
    case LLevel() || LVar() || LMeta():
      break;
  }
}

int _levelSuccDepth(Level level) => switch (level) {
  LSucc(:final of) => 1 + _levelSuccDepth(of),
  LMax(:final lhs, :final rhs) || LImax(:final lhs, :final rhs) => [
    _levelSuccDepth(lhs),
    _levelSuccDepth(rhs),
  ].reduce((a, b) => a > b ? a : b),
  LLevel() || LVar() || LMeta() => 0,
};

Map<int, List<Level>> _levelCandidates(
  List<DeferredLevelConstraint> constraints,
  MetaContext metas,
  List<int> unsolvedIds,
) {
  final subterms = <Level>{const LLevel(0)};
  var maxDepth = 0;
  for (final c in constraints) {
    final left = _resolveWithAssignment(c.left, metas, const {});
    final right = _resolveWithAssignment(c.right, metas, const {});
    _collectLevelSubterms(left, subterms);
    _collectLevelSubterms(right, subterms);
    final d1 = _levelSuccDepth(left);
    final d2 = _levelSuccDepth(right);
    if (d1 > maxDepth) maxDepth = d1;
    if (d2 > maxDepth) maxDepth = d2;
  }
  final baseCandidates = <Level>{const LLevel(0)};
  final rigidSubterms = <Level>[];
  for (final sub in subterms) {
    if (levelContainsMeta(sub)) continue;
    final resolved = normalizeLevel(sub);
    rigidSubterms.add(resolved);
    var current = resolved;
    for (var i = 0; i <= maxDepth + 1; i++) {
      if (!levelContainsImax(current) || i == 0 && resolved == lZero) {
        baseCandidates.add(current);
      }
      current = normalizeLevel(LSucc(current));
    }
  }
  // Include the maximum of all rigid subterms as an additional candidate for
  // systems whose least solution is a join not present as a subterm.
  if (rigidSubterms.isNotEmpty) {
    var allRigid = rigidSubterms.first;
    for (var i = 1; i < rigidSubterms.length; i++) {
      allRigid = levelMax(allRigid, rigidSubterms[i]);
    }
    if (!levelContainsImax(allRigid)) baseCandidates.add(allRigid);
  }

  // Direct lower bounds on each unsolved meta: a constraint `left <= ?m`
  // requires the assignment to be at least `left`. The join of all such
  // bounds is a candidate even when it is not a syntactic subterm of any
  // single constraint (for example `u <= ?w` and `v <= ?w` need
  // `?w = max(u, v)`).
  final lowerBounds = <int, List<Level>>{
    for (final id in unsolvedIds) id: <Level>[],
  };
  for (final c in constraints) {
    if (c.relation != LevelConstraintRelation.leq) continue;
    final right = normalizeLevel(
      _resolveWithAssignment(c.right, metas, const {}),
    );
    final id = bareLevelMetaId(right);
    if (id == null || !lowerBounds.containsKey(id)) continue;
    final left = normalizeLevel(
      _resolveWithAssignment(c.left, metas, const {}),
    );
    if (levelMetaIds(left).contains(id)) continue;
    lowerBounds[id]!.add(left);
  }

  final byMeta = <int, List<Level>>{};
  for (final id in unsolvedIds) {
    final accepted = <Level>{};
    void addCandidate(Level level) {
      if (levelMetaIds(level).contains(id)) return;
      var current = normalizeLevel(level);
      for (var i = 0; i <= maxDepth + 1; i++) {
        accepted.add(current);
        current = normalizeLevel(LSucc(current));
      }
    }

    for (final candidate in baseCandidates) {
      addCandidate(candidate);
    }
    final bounds = lowerBounds[id]!..sort(levelCompare);
    for (final bound in bounds) {
      addCandidate(bound);
    }
    if (bounds.isNotEmpty) {
      var join = bounds.first;
      for (var i = 1; i < bounds.length; i++) {
        join = levelMax(join, bounds[i]);
      }
      addCandidate(join);
    }
    final list = accepted.toList()..sort(levelCompare);
    byMeta[id] = list.isEmpty ? <Level>[lZero] : list;
  }
  return byMeta;
}

bool _levelConstraintHolds(
  DeferredLevelConstraint constraint,
  MetaContext metas,
  Map<int, Level> assignment,
) {
  final left = _resolveWithAssignment(constraint.left, metas, assignment);
  final right = _resolveWithAssignment(constraint.right, metas, assignment);
  return constraint.relation == LevelConstraintRelation.eq
      ? levelEq(left, right)
      : levelLeq(left, right);
}

/// Finalize level metavariables at a declaration or tactic boundary.
///
/// Solves the recorded level constraints by the lexicographically least
/// assignment in level-meta allocation order, drawn from the candidate
/// levels built from the constraint subterms and their successor offsets.
/// Every unsolved level meta is assigned; an unsatisfiable system or a
/// residual failed constraint rejects with [LevelConstraintFailed], and an
/// occurs-check failure rejects with [UnsolvedLevelMeta].
void _finalizeLevelMetas(MetaContext metas, {DoxaSpan? fallbackSpan}) {
  metas.drainConstraints();
  final active =
      metas.constraints
          .whereType<DeferredLevelConstraint>()
          .where((c) => c.state != PostponedConstraintState.solved)
          .toList()
        ..sort((a, b) => a.id.compareTo(b.id));
  for (final constraint in active) {
    if (constraint.state == PostponedConstraintState.failed) {
      _throwUnresolvedConstraint(constraint, metas, fallbackSpan: fallbackSpan);
    }
  }
  final unsolvedIds = <int>[
    for (var i = 0; i < metas.levelMetaCount; i++)
      if (!metas.isLevelSolved(i)) i,
  ];
  if (unsolvedIds.isEmpty) {
    // Retry constraints now that no level metas remain; any failure is
    // reported by the boundary checker.
    metas.drainConstraints();
    return;
  }
  final candidates = _levelCandidates(active, metas, unsolvedIds);
  final assignment = <int, Level>{};

  bool search(int index) {
    if (index == unsolvedIds.length) {
      for (final c in active) {
        if (!_levelConstraintHolds(c, metas, assignment)) return false;
      }
      return true;
    }
    final id = unsolvedIds[index];
    for (final candidate in candidates[id]!) {
      assignment[id] = candidate;
      var feasible = true;
      for (final c in active) {
        final left = _resolveWithAssignment(c.left, metas, assignment);
        final right = _resolveWithAssignment(c.right, metas, assignment);
        if (!levelContainsMeta(left) && !levelContainsMeta(right)) {
          final ok =
              c.relation == LevelConstraintRelation.eq
                  ? levelEq(left, right)
                  : levelLeq(left, right);
          if (!ok) {
            feasible = false;
            break;
          }
        }
      }
      if (feasible && search(index + 1)) return true;
      assignment.remove(id);
    }
    return false;
  }

  if (!search(0)) {
    final issuer = active.isEmpty ? null : active.first;
    final left =
        issuer == null ? null : _metaResolveLevelForError(metas, issuer.left);
    final right =
        issuer == null ? null : _metaResolveLevelForError(metas, issuer.right);
    throw LevelConstraintFailed(
      constraintId: issuer?.id ?? 0,
      relation:
          issuer == null
              ? '='
              : (issuer.relation == LevelConstraintRelation.eq ? '=' : '<='),
      left: left == null ? '?' : _renderKernelLevel(left),
      right: right == null ? '?' : _renderKernelLevel(right),
      span: issuer?.origin ?? fallbackSpan ?? DoxaSpan.synthetic,
      substitution: _renderLevelSubstitution(metas),
    );
  }
  for (final id in unsolvedIds) {
    final value = _resolveWithAssignment(assignment[id]!, metas, assignment);
    if (!metas.isLevelSolved(id)) metas.solveLevel(id, value);
  }
  metas.drainConstraints();
  final remaining =
      active
          .where(
            (c) =>
                metas.constraints.contains(c) &&
                c.state != PostponedConstraintState.solved,
          )
          .toList()
        ..sort((a, b) => a.id.compareTo(b.id));
  if (remaining.isNotEmpty) {
    final first = remaining.first;
    _throwUnresolvedConstraint(first, metas, fallbackSpan: fallbackSpan);
  }
}

Level _metaResolveLevelForError(MetaContext metas, Level level) =>
    metas.resolveLevels(level);

List<TopBinding> _finishDeclBindings(
  List<TopBinding> bindings,
  MetaContext? metas,
) {
  if (metas != null) {
    final fallbackSpan = bindings.isEmpty ? null : bindings.first.span;
    // Finalize level metavariables before installing bindings, then audit
    // the solved term metavariables and reject any unresolved constraint.
    _finalizeLevelMetas(metas, fallbackSpan: fallbackSpan);
    _rejectUnresolvedConstraints(metas, fallbackSpan: fallbackSpan);
    _validateSolvedMetas(metas);
    _finalizeLevelMetas(metas, fallbackSpan: fallbackSpan);
    _rejectUnresolvedConstraints(metas, fallbackSpan: fallbackSpan);
  }
  return _finalizeDeclBindings(bindings, metas);
}

/// The first unresolved constraint by allocation id, or null.
PostponedConstraint? _firstUnresolvedConstraint(
  MetaContext metas, {
  int minId = 0,
}) {
  final unresolved =
      metas.constraints
          .where(
            (c) => c.id >= minId && c.state != PostponedConstraintState.solved,
          )
          .toList()
        ..sort((a, b) => a.id.compareTo(b.id));
  return unresolved.isEmpty ? null : unresolved.first;
}

/// Render a kernel level for a diagnostic.
String _renderKernelLevel(Level level) => switch (level) {
  LLevel(:final level) => '$level',
  LVar(:final index) => 'u$index',
  LMeta(:final id) => '?u$id',
  LSucc(:final of) => 'succ ${_renderKernelLevel(of)}',
  LMax(:final lhs, :final rhs) =>
    'max ${_renderKernelLevel(lhs)} ${_renderKernelLevel(rhs)}',
  LImax(:final lhs, :final rhs) =>
    'imax ${_renderKernelLevel(lhs)} ${_renderKernelLevel(rhs)}',
};

String _renderLevelSubstitution(MetaContext metas) {
  final entries = <String>[];
  for (var i = 0; i < metas.levelMetaCount; i++) {
    final entry = metas.lookupLevel(i);
    if (entry is LevelMetaSolved) {
      entries.add(
        '?u$i := ${_renderKernelLevel(metas.resolveLevels(entry.solution))}',
      );
    }
  }
  return entries.isEmpty ? '{}' : '{${entries.join(', ')}}';
}

/// Throw the diagnostic for one unresolved constraint in [metas].
void _throwUnresolvedConstraint(
  PostponedConstraint constraint,
  MetaContext metas, {
  DoxaSpan? fallbackSpan,
}) {
  final origin = constraint.origin ?? fallbackSpan ?? DoxaSpan.synthetic;
  if (constraint is DeferredLevelConstraint) {
    final left = metas.resolveLevels(constraint.left);
    final right = metas.resolveLevels(constraint.right);
    final relation =
        constraint.relation == LevelConstraintRelation.eq ? '=' : '<=';
    if (constraint.state == PostponedConstraintState.failed) {
      final occurs = constraint.occursCheckMetaId;
      if (occurs != null) {
        throw UnsolvedLevelMeta(occurs, 'level occurs check', origin);
      }
      throw LevelConstraintFailed(
        constraintId: constraint.id,
        relation: relation,
        left: _renderKernelLevel(left),
        right: _renderKernelLevel(right),
        span: origin,
        substitution: _renderLevelSubstitution(metas),
      );
    }
    final unsolved =
        <int>{...levelMetaIds(left), ...levelMetaIds(right)}.toList()..sort();
    throw UnsolvedLevelConstraint(
      constraintId: constraint.id,
      relation: relation,
      left: _renderKernelLevel(left),
      right: _renderKernelLevel(right),
      unsolvedLevelMetaIds: unsolved,
      span: origin,
    );
  }
  if (constraint is DeferredTypeclassObligation) {
    if (constraint.state == PostponedConstraintState.failed) {
      final failure = constraint.failure;
      if (failure is ElabError) throw failure;
    }
    final materialized = _materializeDeferredGoal(constraint, metas);
    final unsolved = _collectTermMetaIds(materialized).toList()..sort();
    throw UnsolvedTypeclassObligation(
      constraint.className,
      _renderDeferredGoalTerm(constraint, materialized),
      unsolved,
      origin,
    );
  }
  final termConstraint = constraint as TermPostponedConstraint;
  if (constraint.state == PostponedConstraintState.failed) {
    final got = termConstraint.failureGot ?? termConstraint.leftValue;
    final expected =
        termConstraint.failureExpected ?? termConstraint.rightValue;
    throw TypeMismatch(
      got,
      expected,
      ConvMismatch(got, expected),
      level: termConstraint.level,
      span: origin,
    );
  }
  final left = prettyTermCompact(
    termConstraint.leftTerm,
    outerDepth: termConstraint.level,
  );
  final right = prettyTermCompact(
    termConstraint.rightTerm,
    outerDepth: termConstraint.level,
  );
  final unsolved = <int>[];
  for (final id in constraint.unsolvedMetaIds) {
    try {
      if (!metas.isSolved(id)) unsolved.add(id);
    } on StateError {
      unsolved.add(id);
    }
  }
  throw UnsolvedPostponedConstraint(
    kind: constraint.kind,
    left: left,
    right: right,
    unsolvedMetaIds: unsolved,
    reason: termConstraint.reason,
    span: origin,
  );
}

/// Throw the diagnostic for the first unresolved constraint in [metas]:
/// a failed constraint becomes a normal [TypeMismatch] with its origin,
/// and a pending constraint becomes [UnsolvedPostponedConstraint].
void _rejectUnresolvedConstraints(
  MetaContext metas, {
  DoxaSpan? fallbackSpan,
  int minId = 0,
}) {
  metas.drainConstraints();
  final constraint = _firstUnresolvedConstraint(metas, minId: minId);
  if (constraint == null) return;
  _throwUnresolvedConstraint(constraint, metas, fallbackSpan: fallbackSpan);
}

/// Validate every solved meta in [metas]. Solutions may solve other
/// metas through conversion while being checked, so keep scanning until
/// no new solved entry appears.
void _validateSolvedMetas(MetaContext metas) {
  final validated = <int>{};
  var changed = true;
  while (changed) {
    changed = false;
    for (var i = 0; i < metas.length; i++) {
      if (validated.contains(i)) continue;
      final entry = metas.lookup(i);
      if (entry is! TermMetaSolved) continue;
      validated.add(i);
      changed = true;
      _validateSolvedMeta(metas, i, entry);
    }
  }
}

/// Validate one solved meta's solution against its expected type, in the
/// context where the meta was created.
void _validateSolvedMeta(MetaContext metas, int id, TermMetaSolved entry) {
  final ctx = installMetaContext(entry.localCtx, metas);
  bool ok;
  try {
    ok = checkMetaSolution(
      ctx,
      inlineSolvedMetas(
        entry.solution,
        metas,
        // An open solution (free indices into localCtx) lives at the
        // declaration ambient; a closed one (its own λ-chain binds the
        // context) lives at 0. Match the root ambient the inliner assumes.
        outerDepth:
            solutionHasFreeIndices(entry.solution) ? entry.localCtx.level : 0,
      ),
      entry.typeExpected,
    );
  } on DoxaCheckError catch (e) {
    throw InvalidMetaSolution(id, entry.typeExpected, entry.localCtx.level, e);
  } on Object catch (e) {
    // Evaluation of a malformed solution (e.g. a free variable) throws a
    // StateError rather than a DoxaCheckError. Report it as an invalid
    // solution, not as a crash.
    throw InvalidMetaSolution(
      id,
      entry.typeExpected,
      entry.localCtx.level,
      UnknownTypeReached('solution could not be checked: $e'),
    );
  }
  if (!ok) {
    // The solution's validation was itself undecided by a postponed
    // conversion. Report the unresolved constraint, not an invalid
    // solved meta.
    _rejectUnresolvedConstraints(metas, fallbackSpan: entry.span);
    throw InvalidMetaSolution(
      id,
      entry.typeExpected,
      entry.localCtx.level,
      const UnknownTypeReached('solution validation was postponed'),
    );
  }
}

/// Return [bindings] with every solved meta in each binding's
/// `type` and `term` inlined (via [inlineSolvedMetas]). If [metas]
/// is null, return [bindings] unchanged (the decl never allocated
/// metas, so there is nothing to inline).
///
/// Called at the tail of [checkDeclResult]. See that function's
/// block comment and [inlineSolvedMetas]'s block comment for the
/// motivation.
/// Resolve solved term and level metavariables in every term of [d].
DataDecl _inlineDataDecl(DataDecl d, MetaContext metas) {
  Term inline(Term t) => inlineSolvedMetas(t, metas);
  return DataDecl(
    name: d.name,
    params: [
      for (final p in d.params) TelescopeEntry(p.name, inline(p.type), p.span),
    ],
    indices: [
      for (final i in d.indices) TelescopeEntry(i.name, inline(i.type), i.span),
    ],
    sort: inline(d.sort),
    ctors: [
      for (final c in d.ctors)
        CtorDecl(
          dataName: c.dataName,
          name: c.name,
          args: [
            for (final a in c.args)
              TelescopeEntry(a.name, inline(a.type), a.span),
          ],
          resultIndices: [for (final t in c.resultIndices) inline(t)],
          resultParams: [for (final t in c.resultParams) inline(t)],
          type: inline(c.type),
          source: c.source,
          span: c.span,
        ),
    ],
    paramsCovariant: d.paramsCovariant,
    levelParams: d.levelParams,
    source: d.source,
    span: d.span,
  );
}

List<TopBinding> _finalizeDeclBindings(
  List<TopBinding> bindings,
  MetaContext? metas,
) {
  if (metas == null) return bindings;
  return [
    for (final b in bindings)
      TopBinding(
        name: b.name,
        type: inlineSolvedMetas(b.type, metas),
        term: inlineSolvedMetas(b.term, metas),
        span: b.span,
        recDecreasingArg: b.recDecreasingArg,
        recArity: b.recArity,
        isOpaque: b.isOpaque,
        levelParams: b.levelParams,
        terminationEncoding: b.terminationEncoding,
        nestedMeasuredMatch: b.nestedMeasuredMatch,
        instanceHelperMethod: b.instanceHelperMethod,
      ),
  ];
}

/// Produce a Ctx identical to [base] except with [additional] entries
/// merged into its parallel env's topBindings. Preserves the local-
/// binder chain and all other state. Threads [metas] through so that
/// elab-time meta solutions are visible at check time for
/// `_Infer(TMeta)`.
///
/// The check-time helper for installing co-recursive stubs without
/// introducing mutation into the Ctx hierarchy.
Ctx _ctxWithTopBindings(
  Ctx base,
  Map<String, TopBindingEntry> additional, {
  MetaContext? metas,
}) {
  final baseEnv = base.env;
  // The base Ctx is always constructed from TopEnv.toCtx() which
  // returns a CNil with both registries populated. Rebuild a CNil
  // with the augmented topBindings.
  return CNil.withRegistries(
    dataDecls: baseEnv.dataDecls,
    topBindings: {...baseEnv.topBindings, ...additional},
    metas: metas,
  );
}

/// Rebuild [base] with [metas] installed on `Ctx.metas`. No-op when
/// [metas] is null OR [base] is not a [CNil] (local binders wrap an
/// unchanged base). Used at non-recursive-decl check entry sites.
Ctx _ctxWithMetas(Ctx base, MetaContext? metas) {
  if (metas == null) return base;
  if (base is CNil) {
    final env = base.env;
    return CNil.withRegistries(
      dataDecls: env.dataDecls,
      topBindings: env.topBindings,
      metas: metas,
    );
  }
  return base;
}

/// Elaborate a list of surface declarations into a [TopEnv].
///
/// Each declaration sees the accumulated environment of all previous
/// declarations and none of the later ones. Self- and mutual
/// recursion within `fun` declarations is allowed; the
/// structural-recursion check guards soundness.
///
/// The loop is a fold: each step produces a new [TopEnv] from the
/// previous one plus the newly-elaborated declaration. No mutation
/// of shared lists, a pure-functional fold.
///
/// This function does **not** kernel-check the bodies and does not audit
/// solved metavariables. Call [checkProgram] to elaborate and check; this
/// one is for callers that run [checkDeclResult] themselves, such as the
/// tooling pipelines.
///
/// [instanceSearchBackstop] overrides the recursive instance-search budget
/// carried by the initial [ImportState]; the configured state is preserved
/// through every derived [TopEnv]. When omitted, the default applies.
TopEnv elabProgram(SProgram program, {int? instanceSearchBackstop}) =>
    _runProgramDriver(
      program,
      checkBodies: false,
      instanceSearchBackstop: instanceSearchBackstop,
    );

TopEnv _runProgramDriver(
  SProgram program, {
  required bool checkBodies,
  int? instanceSearchBackstop,
}) {
  final initial =
      instanceSearchBackstop == null
          ? TopEnv.empty
          : TopEnv(
            <TopBinding>[],
            const <DataDecl>[],
            const {},
            const {},
            ImportState(instanceSearchBackstop: instanceSearchBackstop),
          );
  final driver = DeclarationDriver<TopEnv>(
    decls: program.decls,
    baseEnv: initial,
    attempt: ({
      required index,
      required decl,
      required env,
      required committedEnv,
      required forward,
    }) {
      try {
        final produced = elabDeclWithForward(env, decl, forward: forward);
        if (!checkBodies) {
          return DeclAttemptSuccess<TopEnv>(
            TopEnv.empty,
            DeclEnvDelta(
              bindings: produced.bindings,
              dataDecls: produced.dataDecls,
              classRegistry: produced.classRegistry,
              namespaceBindings: produced.namespaceBindings,
            ),
          );
        }
        final dataDecls = [...committedEnv.dataDecls, ...produced.dataDecls];
        final classRegistry = mergeClassRegistry(
          committedEnv.classRegistry,
          produced.classRegistry,
        );
        final namespaceBindings = mergeNamespace(
          committedEnv.namespaceBindings,
          produced.namespaceBindings,
        );
        final checked = checkDeclResult(
          TopEnv(
            committedEnv.bindings,
            dataDecls,
            classRegistry,
            namespaceBindings,
            committedEnv.importState,
          ),
          produced,
        );
        return DeclAttemptSuccess<TopEnv>(
          TopEnv.empty,
          DeclEnvDelta(
            bindings: checked,
            dataDecls: produced.dataDecls,
            classRegistry: produced.classRegistry,
            namespaceBindings: produced.namespaceBindings,
          ),
        );
      } on ElabError catch (e) {
        return DeclAttemptFailure<TopEnv>(e);
      } on DoxaCheckError catch (e) {
        return DeclAttemptFailure<TopEnv>(e);
      }
    },
  );
  final result = driver.run();
  final firstError = result.firstErrorSlot;
  if (firstError != null) throw firstError.error!;
  return applyEnvDeltas(initial, [
    for (final slot in result.slots)
      if (slot.committed) slot.delta,
  ]);
}

/// Elaborate and kernel-check a list of surface declarations into a
/// [TopEnv].
///
/// Each declaration is elaborated against the running environment, then
/// checked with [checkDeclResult] against the same running environment
/// (with the declaration's own data and class registrations installed, as
/// the tooling loops do). Every body is kernel-checked and every solved
/// metavariable is audited before the declaration joins the result.
///
/// This is the library entry point for checking a standalone program.
/// [elabProgram] elaborates without these checks. Neither function
/// resolves `import` declarations; the tooling's pipelines handle imports
/// before calling them.
///
/// [instanceSearchBackstop] overrides the recursive instance-search budget
/// carried by the initial [ImportState]; the configured state is preserved
/// through every derived [TopEnv]. When omitted, the default applies.
TopEnv checkProgram(SProgram program, {int? instanceSearchBackstop}) =>
    _runProgramDriver(
      program,
      checkBodies: true,
      instanceSearchBackstop: instanceSearchBackstop,
    );

/// The member.
Map<String, Set<String>> mergeNamespace(
  Map<String, Set<String>> a,
  Map<String, Set<String>> b,
) {
  if (b.isEmpty) return a;
  final result = Map<String, Set<String>>.from(a);
  for (final entry in b.entries) {
    result[entry.key] = {...?result[entry.key], ...entry.value};
  }
  return result;
}

/// Evaluate every top-level binding into an [Env] in dependency order.
///
/// Tooling normal-form and REPL evaluators use this shared helper so a
/// binding whose term eagerly references a later binding (a forward impl
/// embedding a later parent dictionary) captures the real value instead of
/// a placeholder stub. Bindings get placeholder stubs first, so mutual
/// references and cycles keep evaluating in source order as before; a
/// forward dependency is evaluated before its dependent.
Env buildTopBindingsEnv(List<TopBinding> bindings, List<DataDecl> dataDecls) {
  final entries = <String, TopBindingEntry>{
    for (final binding in bindings)
      binding.name: TopBindingEntry(
        const VNeutral(NVar(0)),
        VNeutral(NTop(binding.name)),
        isOpaque: binding.isOpaque,
        recDecreasingArg: binding.recDecreasingArg,
        recArity: binding.recArity,
      ),
  };
  final indexByName = <String, int>{
    for (var i = 0; i < bindings.length; i++) bindings[i].name: i,
  };
  final dependencies = <int, Set<int>>{};
  for (var i = 0; i < bindings.length; i++) {
    final names = <String>{};
    _forEachTopReference(bindings[i].type, names.add);
    _forEachTopReference(bindings[i].term, names.add);
    dependencies[i] = {
      for (final name in names)
        if (indexByName[name] case final target? when target != i) target,
    };
  }
  final order = _dependencyOrder(0, bindings.length, dependencies);
  for (final i in order) {
    final binding = bindings[i];
    final env = ENil.withRegistries(dataDecls: dataDecls, topBindings: entries);
    final typeV = eval(binding.type, env);
    final termV = eval(binding.term, env);
    entries[binding.name] = TopBindingEntry(
      typeV,
      termV,
      isOpaque: binding.isOpaque,
      recDecreasingArg: binding.recDecreasingArg,
      recArity: binding.recArity,
    );
  }
  return ENil.withRegistries(dataDecls: dataDecls, topBindings: entries);
}

/// Merge a typeclass-registry delta into [base].
///
/// A `typeclass` declaration contributes fresh class metadata with no
/// instances; an `impl` declaration contributes the class metadata from
/// the declaring environment plus the new instance. Merging source-order
/// records can therefore place an impl record before its class record,
/// where a plain map spread would drop the instance. This merge keeps the
/// class metadata current and unions instances by binding name in order,
/// so in-order records produce the same list as a plain spread.
Map<String, ClassInfo> mergeClassRegistry(
  Map<String, ClassInfo> base,
  Map<String, ClassInfo> delta,
) {
  if (delta.isEmpty) return base;
  final result = Map<String, ClassInfo>.from(base);
  for (final entry in delta.entries) {
    final existing = result[entry.key];
    if (existing == null) {
      result[entry.key] = entry.value;
      continue;
    }
    final incoming = entry.value;
    if (identical(existing, incoming)) continue;
    final instances = <InstanceInfo>[];
    final seen = <String>{};
    for (final instance in existing.instances) {
      if (seen.add(instance.bindingName)) instances.add(instance);
    }
    for (final instance in incoming.instances) {
      if (seen.add(instance.bindingName)) instances.add(instance);
    }
    result[entry.key] = ClassInfo(
      className: incoming.className,
      typeParams: incoming.typeParams,
      methods: incoming.methods,
      defaults: incoming.defaults,
      superclasses: incoming.superclasses,
      instances: instances,
    );
  }
  return result;
}

/// The output of elaborating a single declaration.
///
/// `val`, `type`, and `fun` decls contribute [TopBinding]s. A
/// `fun ... and ...` block contributes multiple bindings. A `data`
/// decl contributes one [DataDecl] and no bindings. A mixed block
/// (e.g. mutual `data`) may contribute both.
///
/// [corecursiveGroup] is non-null iff the
/// produced bindings form a recursive/mutual group that must be
/// pre-scoped together before any body type-checks. The CLI and test
/// harnesses honor this: when present, all members get pushed into
/// Ctx with self-neutral values before any single body is checked.
/// Absent for non-recursive paths (`val`, `type`, `data`, single
/// non-recursive `fun`).
typedef DeclResult =
    ({
      List<TopBinding> bindings,
      List<DataDecl> dataDecls,
      CorecursiveGroup? corecursiveGroup,
      // When true, `checkDeclResult` evaluates and installs each produced
      // binding in declaration order, so a later binding's type may name
      // an earlier sibling. Used by `typeclass`, whose law projections
      // mention operation projections produced by the same declaration.
      // False for declarations whose bindings do not reference each other.
      bool prescopeBindings,
      // The per-declaration MetaContext. Populated when elaboration
      // allocated fresh metas via `insert'` (or any other insertion
      // mechanism). Consumers that re-check the elaborated term (notably
      // `checkDeclResult`) must install this on the check-time Ctx so the
      // kernel's `_Infer(TMeta)` / `_Conv(NMeta)` paths can resolve them.
      //
      // Null when the decl's elaboration pipeline never touched metas
      // (e.g. pure `data` declarations that don't run the expression
      // elaborator).
      MetaContext? metas,
      // Typeclass registry updates: class name → ClassInfo.
      // Populated by `typeclass` declarations and updated by `impl`
      // declarations. Merged into `TopEnv.classRegistry` by callers.
      Map<String, ClassInfo> classRegistry,
      // Namespace-qualified name index updates: prefix → set of
      // unqualified names. Built during import processing and data
      // declaration elaboration. Merged into
      // `TopEnv.namespaceBindings` by callers.
      Map<String, Set<String>> namespaceBindings,
    });

/// Elaborate a single declaration in the context of [topEnv].
///
/// This does not kernel-check the produced bodies and does not audit
/// solved metavariables; call [checkDeclResult] on the result, or use
/// [checkProgram] to elaborate and check a whole program.
///
/// When [proofStateSink] is non-null, every `by { ... }` block in the
/// declaration records an immutable [ProofStateBlock] snapshot into it
/// as its elaboration finishes (see [MetaContext.proofStateSink]).
///
/// Raises [DuplicateDeclaration], [UnresolvedName],
/// [RecursionNotYetSupported], [DataSortNotASort], or
/// [CtorResultShapeMismatch] on the usual elaboration errors.
DeclResult elabDecl(
  TopEnv topEnv,
  SDecl decl, {
  List<ProofStateBlock>? proofStateSink,
}) => _elabDecl(topEnv, decl, proofStateSink: proofStateSink);

/// Elaborate one declaration with forward-resolution context.
///
/// When [forward] is non-null, a typeclass parent or impl class declared
/// later in the same list, or a direct parent instance still supplied by
/// another impl declaration, raises [DeferredForwardDependency] instead of
/// the permanent diagnostic. Callers use this through the declaration-order
/// driver and retry the declaration after the dependency resolves.
///
/// With a null [forward], elaboration is strictly sequential and reports
/// the existing permanent errors.
DeclResult elabDeclWithForward(
  TopEnv topEnv,
  SDecl decl, {
  List<ProofStateBlock>? proofStateSink,
  ForwardAttempt? forward,
}) => _elabDecl(topEnv, decl, proofStateSink: proofStateSink, forward: forward);

/// Extract all names defined by a declaration, for poison tracking /
/// diagnostic contexts.
///
/// When a declaration fails, all its names are marked as "poisoned" so
/// subsequent declarations that reference them get a clear diagnostic
/// rather than an opaque "unresolved name" error.
Set<String> declNames(SDecl decl) {
  switch (decl.kind) {
    case SValKind(:final name):
    case STypeAliasKind(:final name):
    case SFunKind(:final name):
      return {name};
    case SFunBlockKind(:final members):
      return {for (final m in members) m.fun.name};
    case SDataKind(:final name, :final ctors):
      return {
        name,
        ...{for (final c in ctors) c.name},
      };
    case SDataBlockKind(:final members):
      final names = <String>{};
      for (final m in members) {
        names.add(m.data.name);
        for (final c in m.data.ctors) {
          names.add(c.name);
        }
      }
      return names;
    case SImportKind(:final path):
      return {path};
    case STypeclassKind(:final name, :final methods):
      return {name, for (final m in methods) m.name};
    case SImplKind():
      return {};
  }
}

// ---------------------------------------------------------------------------
// Tactic elaboration
// ---------------------------------------------------------------------------

/// Elaborate a `by { ... }` tactic block against an expected type.
///
/// Creates a fresh goal meta, compiles the tactic steps, and runs them.
/// If no alternative succeeds, throws [TacticFailed].
///
/// On both outcomes (a solution returned, or every alternative
/// exhausted) an immutable proof-state snapshot is recorded into the
/// declaration's [MetaContext.proofStateSink] when the pipeline
/// requested collection: the unsolved goal metas with their binder
/// contexts and expected types. A block whose tactics closed every
/// goal snapshots as solved; a block that leaves holes snapshots its
/// open goals even though the check may pass.
Term _elabTacticBlock(
  _ElabState state,
  SByKind kind,
  Value expected,
  DoxaSpan span,
) {
  final metas = state.ctx.metas;
  if (metas == null) {
    throw StateError('SByKind elaboration requires a MetaContext');
  }
  // Create a fresh meta for the goal type.
  final goalMetaId = metas.freshTermMeta(expected, state.ctx);
  // Each alternative starts from the same unsolved root and discards
  // the metas and solutions the previous attempt produced. Without the
  // restore, an alternative that solved the root and then left a
  // subgoal open would poison the next alternative's `solve`.
  final rootSnapshot = metas.snapshot();
  final rootConstraintId = rootSnapshot.nextConstraintId;
  var attemptStart = metas.length;
  var lastEst = state;
  String? lastFail;
  DoxaSpan? lastFailSpan;
  PostponedConstraint? lastUnresolved;
  for (final alt in kind.steps) {
    metas.restore(rootSnapshot);
    attemptStart = metas.length;
    final tstate = TacticState(
      metas,
      state.ctx,
      goalMetaId,
      _localScopeNames(state.names),
    );
    final (result, newEst) = _runTacticSteps(alt, tstate, state);
    lastEst = newEst;
    if (result is TacticFail) {
      lastFail = result.message;
      lastFailSpan = result.span;
      // The next alternative starts by restoring the root snapshot, which
      // rolls back both metas and constraints.
      continue;
    }
    if (result is TacticOk) {
      // A pending or failed typeclass obligation reports its named
      // diagnostic instead of only its placeholder metavariable as a
      // generic unsolved meta.
      metas.drainConstraints();
      final typeclassObligation = _firstUnresolvedTypeclassConstraint(
        metas,
        minId: rootConstraintId,
      );
      if (typeclassObligation != null) {
        lastUnresolved = typeclassObligation;
        lastFail = 'unsolved postponed constraint ${typeclassObligation.id}';
        lastFailSpan = typeclassObligation.origin;
        continue;
      }
      // The block is closed only when every meta allocated by this
      // attempt is solved, not merely the root. A tactic that creates
      // goals without reporting them (or a `cases`-style split) leaves
      // an unsolved meta that would otherwise surface as an opaque
      // kernel failure.
      final unsolved = <int>[
        for (var i = attemptStart; i < metas.length; i++)
          if (!metas.isSolved(i)) i,
      ];
      if (unsolved.isNotEmpty) {
        lastFail = 'unsolved metas: $unsolved';
        lastFailSpan = metas.lookup(unsolved.first).span;
        continue;
      }
      // Finalize level metavariables created by the successful
      // alternative, then reject unresolved constraints, matching the
      // declaration boundary.
      try {
        _finalizeLevelMetas(metas, fallbackSpan: span);
      } on ElabError catch (error) {
        lastFail = error.toString();
        lastFailSpan = error.span;
        continue;
      }
      metas.drainConstraints();
      final unresolved = _firstUnresolvedConstraint(
        metas,
        minId: rootConstraintId,
      );
      if (unresolved != null) {
        lastUnresolved = unresolved;
        lastFail = 'unsolved postponed constraint ${unresolved.id}';
        lastFailSpan = unresolved.origin;
        continue;
      }
      try {
        final term = metas.solutionOf(goalMetaId);
        if (state.recursiveBlockMembers.isNotEmpty &&
            state.recursiveOwner != null) {
          final inlined = inlineSolvedMetas(
            term,
            metas,
            outerDepth: state.ctx.level,
          );
          if (_termReferencesBlockMember(
            inlined,
            state.recursiveBlockMembers,
          )) {
            throw RecursionInTacticBlock(state.recursiveOwner!, span);
          }
        }
        _recordProofState(metas, span, goalMetaId, attemptStart, lastEst);
        return term;
      } on RecursionInTacticBlock {
        rethrow;
      } on Object catch (_) {
        lastFail = 'goal meta unsolved';
        lastFailSpan = metas.lookup(goalMetaId).span;
        continue;
      }
    }
  }
  _recordProofState(metas, span, goalMetaId, attemptStart, lastEst);
  if (lastUnresolved != null) {
    _throwUnresolvedConstraint(
      lastUnresolved,
      metas,
      fallbackSpan: lastFailSpan ?? span,
    );
  }
  throw TacticFailed(
    'tactic block: no alternative succeeded'
    '${lastFail == null ? '' : ' ($lastFail)'}',
    lastFailSpan ?? span,
  );
}

/// Whether [term] contains a top-level reference to [blockMembers].
///
/// Bound variables are deliberately ignored: elaboration has already
/// resolved tactic binders, including binders that shadow a block member.
/// Solved metavariables are inlined by the caller before this walk.
bool _termReferencesBlockMember(Term term, Set<String> blockMembers) {
  final stack = <Term>[term];
  while (stack.isNotEmpty) {
    final current = stack.removeLast();
    switch (current) {
      case TTop(:final name):
        if (blockMembers.contains(name)) return true;
      case TType() ||
          TUnknown() ||
          TProp() ||
          TSProp() ||
          TBound() ||
          TFree() ||
          TMeta():
        break;
      case TApp(:final fn, :final arg):
        stack.add(fn);
        stack.add(arg);
      case TProj(:final expr):
        stack.add(expr);
      case TLam(:final domain, :final body):
        stack.add(domain);
        stack.add(body);
      case TLet(:final domain, :final bound, :final body):
        stack.add(domain);
        stack.add(bound);
        stack.add(body);
      case TPi(:final domain, :final codomain):
        stack.add(domain);
        stack.add(codomain);
      case TData(:final args) || TConstr(:final args):
        stack.addAll(args);
      case TRec(:final motiveSort):
        if (motiveSort != null) stack.add(motiveSort);
      case TMutualRec(:final motiveSorts):
        stack.addAll(motiveSorts.whereType<Term>());
      case TMatch(:final scrutinee, :final motive, :final cases):
        stack.add(scrutinee);
        if (motive != null) stack.add(motive);
        for (final arm in cases) {
          stack.add(arm.body);
        }
      case TQuot(:final carrier, :final relation, :final sort):
        stack.add(carrier);
        stack.add(relation);
        stack.add(sort);
      case TQuotMk(:final arg, :final sort):
        stack.add(arg);
        stack.add(sort);
      case TQuotLift(:final fn, :final proof):
        stack.add(fn);
        stack.add(proof);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        stack.add(lhs);
        stack.add(rhs);
        stack.add(proof);
      case TQuotInd(:final motive, :final proof):
        stack.add(motive);
        stack.add(proof);
    }
  }
  return false;
}

/// Record a proof-state snapshot for a `by` block, when the pipeline
/// requested collection. The snapshot pairs each unsolved goal meta
/// with the binder context in scope at its creation.
void _recordProofState(
  MetaContext metas,
  DoxaSpan span,
  int rootMetaId,
  int attemptStart,
  _ElabState est,
) {
  final sink = metas.proofStateSink;
  if (sink == null) return;
  sink.add(
    captureProofStateBlock(
      metas: metas,
      span: span,
      rootMetaId: rootMetaId,
      rangeStart: attemptStart,
      binderNames: _localScopeNames(est.names),
    ),
  );
}

/// Drain a [_LocalScope] into an innermost-first name list, aligned
/// position-for-position with the parallel [Ctx] chain.
List<String> _localScopeNames(_LocalScope scope) {
  final names = <String>[];
  var s = scope;
  while (s is _LocalCons) {
    names.add(s.name_);
    s = s.rest;
  }
  return names;
}

/// Run a sequence of tactic steps, consuming the goal queue.
///
/// Each step runs against the first unsolved goal. When a tactic creates
/// subgoals, they join the queue after the current goal, so `;`-separated
/// steps work through the arms of an induction in order. The block is
/// complete only when every queued goal is solved; a trailing step with
/// no goal left is a no-op.
///
/// Returns the result paired with the elaborator state for the current
/// goal (its name scope mirrors the tactic context).
(TacticResult, _ElabState) _runTacticSteps(
  List<STacticStep> steps,
  TacticState tstate,
  _ElabState est,
) {
  TacticState? current = tstate;
  var currentEst = est;
  var lastMetas = tstate.metas;
  for (final step in steps) {
    if (current == null) break;
    final state = current;
    final result = switch (step) {
      STacticIntro(:final name) => intro(state, name: name),
      STacticExact(:final expr) => _runExact(expr, state, currentEst),
      STacticApply(:final expr) => _runApply(expr, state, currentEst),
      STacticRefl() => refl(state),
      STacticRewrite(:final expr) => _runRewrite(expr, state, currentEst),
      STacticInduction(:final name) => _runInduction(name, state, currentEst),
      STacticRevert(:final name) => revert(name)(state),
      STacticSimp(:final lemmas) => _runSimp(lemmas, state, currentEst),
      STacticCases(:final name) => tacticCases(name)(state),
      STacticConstructor() => tacticConstructor(state),
      STacticAuto(:final depth) =>
        depth < 0 || depth > 20
            ? const TacticFail('auto: depth must be between 0 and 20')
            : auto(depth: depth)(state),
      STacticOmega() => omega(state),
      STacticTrivial() => trivial(state),
      STacticHave(:final name, :final type, :final proof) => _runHave(
        name,
        type,
        proof,
        state,
        currentEst,
      ),
    };
    switch (result) {
      case TacticOk(:final term, :final metas, :final subMeta):
        lastMetas = metas;
        if (subMeta != null) {
          solveCurrentGoal(state, term);
        }
        final next = nextGoalAfter(state, result);
        if (next != null) {
          currentEst = _ElabState(
            currentEst.topEnv,
            next.ctx,
            _scopeOfNames(next.binderNames),
            instanceScope: currentEst.instanceScope,
            recursiveBlockMembers: currentEst.recursiveBlockMembers,
            recursiveOwner: currentEst.recursiveOwner,
          );
        }
        current = next;
      case TacticFail():
        return (result, currentEst);
    }
  }
  if (current != null) {
    final remaining = 1 + current.pending.length;
    return (
      TacticFail(
        'tactic block: $remaining subgoal(s) remain',
        span: current.metas.lookup(current.currentMeta).span,
      ),
      currentEst,
    );
  }
  return (TacticOk(const TType(LLevel(0)), lastMetas), currentEst);
}

/// Build a local name scope from an innermost-first name list.
_LocalScope _scopeOfNames(List<String> innermostFirst) {
  var scope = const _LocalNil() as _LocalScope;
  for (var i = innermostFirst.length - 1; i >= 0; i--) {
    scope = scope.push(innermostFirst[i]);
  }
  return scope;
}

TacticResult _runExact(SExpr expr, TacticState tstate, _ElabState est) {
  // Elaborate the expression in the tactic's real context, in CHECK mode
  // against the goal, so implicit arguments are inserted from the
  // expected type. The `_elabExpr` shim uses VUnknown binder types and
  // cannot infer e.g. `cong`'s type parameters from a local proof.
  Term term;
  try {
    term = _checkExpr(est, expr, tstate.goalType);
  } catch (_) {
    // Fallback for a proof term that is only inferable: elaborate it in
    // infer mode and let `exact` convert its type against the goal.
    try {
      term = _inferExpr(est, expr).$1;
    } catch (_) {
      // Last resort: a simple identifier in the local scope.
      if (expr.kind case SIdentKind(:final name)) {
        final idx = est.names.indexOf(name);
        if (idx >= 0) {
          term = TBound(idx);
        } else {
          return TacticFail('exact: unresolved name "$name"');
        }
      } else {
        rethrow;
      }
    }
  }
  return exact(term)(tstate);
}

/// Run a `have` step: elaborate the declared type, check the proof against
/// it (when given), and add the fact to the goal context.
TacticResult _runHave(
  String name,
  SExpr typeExpr,
  SExpr? proofExpr,
  TacticState tstate,
  _ElabState est,
) {
  final (typeTerm, sort) = _inferExpr(est, typeExpr);
  if (sort is! VType && sort is! VProp && sort is! VSProp) {
    throw NotAType(sort);
  }
  final typeValue = eval(typeTerm, tstate.ctx.env);
  Term? proof;
  if (proofExpr != null) {
    proof = _checkExpr(est, proofExpr, typeValue);
  }
  return haveFact(tstate, name, typeTerm, proof: proof);
}

TacticResult _runApply(SExpr expr, TacticState tstate, _ElabState est) {
  // Infer the lemma in the tactic's real context so its implicit
  // arguments are inserted before `tacticApply` inspects the Pi chain.
  final (term, _) = _inferExpr(est, expr);
  return tacticApply(term)(tstate.copyWith(stepSpan: expr.span));
}

TacticResult _runRewrite(SExpr expr, TacticState tstate, _ElabState est) {
  final (term, _) = _inferExpr(est, expr);
  return rewrite(term)(tstate);
}

TacticResult _runSimp(List<SExpr> lemmas, TacticState tstate, _ElabState est) {
  final terms = <Term>[];
  for (final expr in lemmas) {
    try {
      terms.add(_inferExpr(est, expr).$1);
    } catch (_) {
      return const TacticFail('simp: could not elaborate a lemma');
    }
  }
  return simp(terms)(tstate);
}

TacticResult _runInduction(String name, TacticState tstate, _ElabState est) {
  final binderIdx = est.names.indexOf(name);
  if (binderIdx < 0) {
    return TacticFail('induction: variable "$name" not in scope');
  }
  return inductionAt(binderIdx)(tstate);
}

// ---------------------------------------------------------------------------
// Expression elaboration
// ---------------------------------------------------------------------------

/// Build `append A xs ys` from an element type and two list terms.
///
/// The top-level `append` binding carries the implicit element type, so the
/// kernel term applies it explicitly: `append A xs ys`. The caller has
/// already checked that both operands have type `List A`.
Term _appendAppTerm(
  _ElabState state,
  Value carrierV,
  Term lhsT,
  Term rhsT,
  DoxaSpan span,
) {
  if (state.ctx.env.lookupTop('append') == null) {
    throw UnresolvedName('append', span);
  }
  final carrierT = quote(state.ctx.level, carrierV);
  return TApp(TApp(TApp(const TTop('append'), carrierT), lhsT), rhsT);
}

/// The level-parameter names in scope for [state]'s declaration.
List<String> _stateLevelParams(_ElabState state) =>
    state.ctx.metas?.levelParams ?? const <String>[];

/// Elaborate a surface level expression in the declaration level scope.
Level _elabLevel(_ElabState state, SLevel level, DoxaSpan span) {
  final names = _stateLevelParams(state);
  Level walk(SLevel l, DoxaSpan at) => switch (l) {
    SLevelConst(:final value) => LLevel(value),
    SLevelVar(:final name) => () {
      final index = names.indexOf(name);
      if (index < 0) throw UnknownLevelVariable(name, at);
      return LVar(index);
    }(),
    SLevelSucc(:final of) => LSucc(walk(of, at)),
    SLevelMax(:final lhs, :final rhs) => LMax(walk(lhs, at), walk(rhs, at)),
    SLevelImax(:final lhs, :final rhs) => LImax(walk(lhs, at), walk(rhs, at)),
  };
  return normalizeLevel(walk(level, span));
}

/// Resolve a reference's level arguments: explicit levels elaborate in the
/// enclosing scope; an omitted list allocates one fresh level meta per
/// declared parameter in order.
List<Level> _referenceLevels(
  _ElabState state,
  String target,
  List<String> declared,
  List<SLevel>? explicit,
  DoxaSpan span,
) {
  if (explicit != null) {
    if (explicit.length != declared.length) {
      throw LevelAppArityMismatch(
        target,
        declared.length,
        explicit.length,
        span,
      );
    }
    return [for (final e in explicit) _elabLevel(state, e, span)];
  }
  if (declared.isEmpty) return const <Level>[];
  final metas = state.ctx.metas;
  if (metas == null) {
    return List<Level>.filled(declared.length, lZero);
  }
  return [
    for (var i = 0; i < declared.length; i++)
      LMeta(metas.freshLevelMeta(span: span)),
  ];
}

TopBinding? _elabTopBindingByName(TopEnv env, String name) {
  for (var i = env.bindings.length - 1; i >= 0; i--) {
    if (env.bindings[i].name == name) return env.bindings[i];
  }
  return null;
}

/// Instantiate a top-level binding's type with the reference's levels.
Value _instantiateTopType(
  _ElabState state,
  TopBindingEntry entry,
  List<Level> levels,
) {
  if (entry.levelParamCount == 0 || entry.declaredType == null) {
    return entry.type;
  }
  final instantiated = substituteLevelParams(entry.declaredType!, levels);
  return eval(
    instantiated,
    ENil.withRegistries(
      dataDecls: state.ctx.dataDecls,
      topBindings: state.ctx.env.topBindings,
      metas: state.ctx.metas,
    ),
  );
}

/// Infer one identifier reference, optionally with explicit level arguments.
(Term, Value) _inferIdent(
  _ElabState state,
  String name,
  DoxaSpan span, {
  List<SLevel>? explicitLevels,
}) {
  final local = state.lookupLocal(name);
  if (local != null) {
    if (explicitLevels != null) {
      throw LevelAppArityMismatch(name, 0, explicitLevels.length, span);
    }
    final (index, type, defSpan) = local;
    _recordSemInfo(
      state,
      span,
      name,
      SemInfoKind.localVar,
      type,
      defSpan.isSynthetic ? null : defSpan,
    );
    return (TBound(index), type);
  }
  final dataDecl = state.topEnv.lookupData(name);
  if (dataDecl != null) {
    final levels = _referenceLevels(
      state,
      name,
      dataDecl.levelParams,
      explicitLevels,
      span,
    );
    final sigTerm = substituteLevelParams(_dataSignatureTerm(dataDecl), levels);
    final sigValue = eval(sigTerm, state.ctx.env);
    _recordSemInfo(
      state,
      span,
      name,
      SemInfoKind.dataType,
      sigValue,
      dataDecl.span,
    );
    return (TData(name, const <Term>[], levels: levels), sigValue);
  }
  for (final d in state.topEnv.dataDecls) {
    for (final c in d.ctors) {
      if (c.name == name) {
        final levels = _referenceLevels(
          state,
          name,
          d.levelParams,
          explicitLevels,
          span,
        );
        final sigTerm = substituteLevelParams(ctorSignatureTerm(d, c), levels);
        final sigValue = eval(sigTerm, state.ctx.env);
        final definition = _generatedCtorDefinition(state, d, c);
        _recordSemInfo(
          state,
          span,
          name,
          SemInfoKind.constructor,
          sigValue,
          c.span,
          definitionName: definition.name,
          definitionSpan: definition.span,
          definitionFile: definition.file,
        );
        return (
          TConstr(d.name, name, const <Term>[], levels: levels),
          sigValue,
        );
      }
    }
  }
  final topIndex = state.topEnv.indexOfFromEnd(name);
  final qualified = _resolveBareClassMethod(state, name, span, topIndex);
  if (qualified != null) {
    final classEntry = state.ctx.env.lookupTop(qualified);
    if (classEntry != null) {
      final binding = _elabTopBindingByName(state.topEnv, qualified);
      final levels = _referenceLevels(
        state,
        qualified,
        binding?.levelParams ?? const <String>[],
        explicitLevels,
        span,
      );
      final entryType = _instantiateTopType(state, classEntry, levels);
      _recordSemInfo(
        state,
        span,
        qualified,
        SemInfoKind.topBinding,
        entryType,
        state.topEnv.spanOf(qualified),
      );
      return (TTop(qualified, levels: levels), entryType);
    }
  }
  if (topIndex < 0) {
    throw UnresolvedName(name, span);
  }
  final topEntry = state.ctx.env.lookupTop(name);
  if (topEntry == null) {
    throw StateError(
      '_inferExpr: TTop($name) has no env.topBindings entry '
      'but topEnv.indexOfFromEnd resolved it. Kernel invariant '
      'violation.',
    );
  }
  final binding = _elabTopBindingByName(state.topEnv, name);
  final levels = _referenceLevels(
    state,
    name,
    binding?.levelParams ?? const <String>[],
    explicitLevels,
    span,
  );
  final entryType = _instantiateTopType(state, topEntry, levels);
  _recordSemInfo(
    state,
    span,
    name,
    SemInfoKind.topBinding,
    entryType,
    state.topEnv.spanOf(name),
  );
  return (TTop(name, levels: levels), entryType);
}

/// Infer-mode elaboration: produce a Term paired with its inferred
/// type as a Value.
///
/// The returned [Value] is correct whenever [state.ctx] faithfully
/// models the local binders. The [_elabExpr] shim may call this with a
/// state whose [Ctx] carries [VUnknown] for the binders it does not
/// track. Unknown types do not convert with real ones, so the shim's
/// callers reject the term rather than accepting a guessed type.
(Term, Value) _inferExpr(_ElabState state, SExpr expr) {
  // Provenance seed (see `_checkExpr`): attach `expr.span` to a
  // `TypeMismatch` raised while inferring this expression, innermost
  // frame winning. Also publish the span on the meta context so a
  // postponed constraint records its innermost origin.
  final metas = state.ctx.metas;
  final previousSpan = metas?.activeSpan;
  metas?.activeSpan = expr.span;
  try {
    return _inferExprInner(state, expr);
  } on TypeMismatch catch (e) {
    throw e.withSpan(expr.span);
  } finally {
    metas?.activeSpan = previousSpan;
  }
}

(Term, Value) _inferExprInner(_ElabState state, SExpr expr) {
  switch (expr.kind) {
    case SCalcHoleKind():
      throw CalcEndpointUnresolved(
        'an endpoint `_` stands only inside calc(lhs = rhs := proof)',
        expr.span,
      );
    case SIdentKind(:final name):
      return _inferIdent(state, name, expr.span);

    case SLevelAppKind(:final target, :final levels):
      switch (target.kind) {
        case SIdentKind(:final name):
          return _inferIdent(state, name, expr.span, explicitLevels: levels);
        case SDotKind():
          final flat = _flattenDottedIdent(target);
          if (flat != null) {
            return _inferIdent(state, flat, expr.span, explicitLevels: levels);
          }
          throw UnresolvedName(
            '<explicit level application on non-name>',
            expr.span,
          );
        default:
          throw UnresolvedName(
            '<explicit level application on non-name>',
            expr.span,
          );
      }

    case STypeKind(:final level, :final levelExpr):
      final Level lvl;
      if (levelExpr != null) {
        lvl = _elabLevel(state, levelExpr, expr.span);
      } else {
        lvl = LLevel(level ?? 0);
      }
      return (TType(lvl), VType(normalizeLevel(LSucc(lvl))));

    case SPropKind():
      return (const TProp(), _vType1);

    case SSPropKind():
      return (const TSProp(), _vType1);

    case SDotKind(:final qualifier, :final name):
      // Try record projection first: elaborate the qualifier; if its
      // type is a record type, treat .name as a field projection.
      try {
        final (qualT, qualV) = _inferExpr(state, qualifier);
        if (qualV is VData && _isRecord(qualV.name, state.topEnv.dataDecls)) {
          final fieldType = _fieldType(
            qualV,
            name,
            state.topEnv.dataDecls,
            qualifier: qualT,
            outerEnv: state.ctx.env,
          );
          final dataDecl = state.topEnv.lookupData(qualV.name);
          DoxaSpan? fieldSpan;
          for (final field
              in dataDecl?.source.productFields ?? const <SCtorDecl>[]) {
            if (field.name == name) {
              fieldSpan = field.span;
              break;
            }
          }
          _recordSemInfo(
            state,
            expr.span,
            name,
            SemInfoKind.fieldProj,
            fieldType,
            fieldSpan,
            definitionName: fieldSpan == null ? null : name,
            definitionSpan: fieldSpan,
            definitionFile:
                dataDecl == null
                    ? null
                    : state.topEnv.importState.definitionFiles[dataDecl.name],
          );
          return (TProj(qualT, name), fieldType);
        }
      } catch (_) {
        // Fall through to name qualification.
      }

      // The qualifier's head name, for class-qualified projections and
      // namespace-qualified names. Handles a bare identifier and a
      // type-applied qualifier like `Acc[Nat].rec` whose head is an
      // identifier.
      String? qualName;
      if (qualifier.kind is SIdentKind) {
        qualName = (qualifier.kind as SIdentKind).name;
      } else if (qualifier.kind is SAppKind) {
        final fn = (qualifier.kind as SAppKind).fn.kind;
        if (fn is SIdentKind) qualName = fn.name;
      }

      // Try a class-qualified projection: `Class.method`. The record
      // attempt above runs first, so a dictionary projection is never
      // shadowed. A method inherited from a parent resolves to the
      // parent's projection, which is where the dictionary field lives.
      if (qualName != null) {
        final declaredClasses = _declaringClasses(
          state.topEnv.classRegistry,
          qualName,
          name,
        );
        if (declaredClasses.isNotEmpty) {
          if (declaredClasses.length > 1) {
            throw AmbiguousClassMethod(name, [
              for (final candidate in declaredClasses) '$candidate.$name',
            ], expr.span);
          }
          final qualified = '${declaredClasses.single}.$name';
          final entry = state.ctx.env.lookupTop(qualified);
          if (entry != null) {
            final scope = state.instanceScope;
            if (scope != null && qualName == scope.className) {
              final index = scope.methodIndex[name];
              if (index != null && index > scope.currentIndex) {
                scope.pushQualifiedLaterSpan(name, expr.span);
              }
            }
            final binding = _elabTopBindingByName(state.topEnv, qualified);
            final levels = _referenceLevels(
              state,
              qualified,
              binding?.levelParams ?? const <String>[],
              null,
              expr.span,
            );
            final entryType = _instantiateTopType(state, entry, levels);
            _recordSemInfo(
              state,
              expr.span,
              qualified,
              SemInfoKind.topBinding,
              entryType,
              state.topEnv.spanOf(qualified),
            );
            return (TTop(qualified, levels: levels), entryType);
          }
        }
      }

      // Try namespace-qualified lookup: Nat.plus → look up `plus`
      // in namespace `Nat`. Also handles type-applied qualifiers
      // like `Acc[Nat].rec` where the qualifier is `App(Ident("Acc"), ...)`.
      if (qualName != null && state.topEnv.lookupQualified(qualName, name)) {
        // Resolve `name` against the full registry: constructors,
        // data types, and top bindings, in that order (mirroring
        // SIdentKind resolution).
        //
        // A qualifier that names a data type owns its constructors, so
        // resolve `Record.mk` against that data first. Two product-form
        // records each generate a constructor named `mk`; the qualifier
        // selects which one. Other namespace prefixes (module aliases)
        // fall back to the module-wide scan.
        final owner = state.topEnv.lookupData(qualName);
        final ctorOwners = <DataDecl>[
          if (owner != null) owner,
          for (final d in state.topEnv.dataDecls)
            if (d.name != qualName) d,
        ];
        for (final d in ctorOwners) {
          for (final c in d.ctors) {
            if (c.name == name) {
              final levels = _referenceLevels(
                state,
                '$qualName.$name',
                d.levelParams,
                null,
                expr.span,
              );
              final sigTerm = substituteLevelParams(
                ctorSignatureTerm(d, c),
                levels,
              );
              final sigValue = eval(sigTerm, state.ctx.env);
              final definition = _generatedCtorDefinition(state, d, c);
              _recordSemInfo(
                state,
                expr.span,
                '$qualName.$name',
                SemInfoKind.constructor,
                sigValue,
                c.span,
                definitionName: definition.name,
                definitionSpan: definition.span,
                definitionFile: definition.file,
              );
              return (
                TConstr(d.name, name, const <Term>[], levels: levels),
                sigValue,
              );
            }
          }
        }
        final dataDecl = state.topEnv.lookupData(name);
        if (dataDecl != null) {
          final levels = _referenceLevels(
            state,
            '$qualName.$name',
            dataDecl.levelParams,
            null,
            expr.span,
          );
          final sigTerm = substituteLevelParams(
            _dataSignatureTerm(dataDecl),
            levels,
          );
          final sigValue = eval(sigTerm, state.ctx.env);
          _recordSemInfo(
            state,
            expr.span,
            '$qualName.$name',
            SemInfoKind.dataType,
            sigValue,
            dataDecl.span,
          );
          return (TData(name, const <Term>[], levels: levels), sigValue);
        }
        final topEntry = state.ctx.env.lookupTop(name);
        if (topEntry != null) {
          final binding = _elabTopBindingByName(state.topEnv, name);
          final levels = _referenceLevels(
            state,
            name,
            binding?.levelParams ?? const <String>[],
            null,
            expr.span,
          );
          final entryType = _instantiateTopType(state, topEntry, levels);
          _recordSemInfo(
            state,
            expr.span,
            '$qualName.$name',
            SemInfoKind.topBinding,
            entryType,
            state.topEnv.spanOf(name),
          );
          return (TTop(name, levels: levels), entryType);
        }
      }

      final flat = _flattenDottedIdent(expr);
      if (flat == null) {
        throw UnresolvedName(
          '<non-literal qualifier in dotted reference>',
          expr.span,
        );
      }
      final local = state.lookupLocal(flat);
      if (local != null) {
        final (index, type, defSpan) = local;
        _recordSemInfo(
          state,
          expr.span,
          flat,
          SemInfoKind.localVar,
          type,
          defSpan.isSynthetic ? null : defSpan,
        );
        return (TBound(index), type);
      }
      if (state.topEnv.indexOfFromEnd(flat) < 0) {
        throw UnresolvedName(flat, expr.span);
      }
      final topEntry = state.ctx.env.lookupTop(flat);
      if (topEntry == null) {
        throw StateError(
          '_inferExpr: dotted TTop($flat) has no env.topBindings '
          'entry but topEnv.indexOfFromEnd resolved it. Kernel '
          'invariant violation.',
        );
      }
      final binding = _elabTopBindingByName(state.topEnv, flat);
      final levels = _referenceLevels(
        state,
        flat,
        binding?.levelParams ?? const <String>[],
        null,
        expr.span,
      );
      final entryType = _instantiateTopType(state, topEntry, levels);
      _recordSemInfo(
        state,
        expr.span,
        flat,
        SemInfoKind.topBinding,
        entryType,
        state.topEnv.spanOf(flat),
      );
      return (TTop(flat, levels: levels), entryType);

    case SPiKind(
      :final param,
      :final paramSpan,
      :final domain,
      :final codomain,
      :final icit,
    ):
      // Pi-type elaboration. Sort computation follows `_piSort` in
      // eval.dart (SPEC §8.2 PTS rules). We infer both sides and
      // compute the Pi's sort when both sides inferred cleanly.
      // Otherwise the sort is unknown: report it as such rather than
      // claiming `Type 0`, which would let the Pi pass a universe
      // check it never satisfied.
      final (domT, domSort) = _inferExpr(state, domain);
      final domV = eval(domT, state.ctx.env);
      final binderName = param ?? ' _';
      final (codT, codSort) = _inferExpr(
        state.push(binderName, domV, paramSpan),
        codomain,
      );
      final resultV = _computePiSort(domSort, codSort) ?? const VUnknown();
      return (TPi(domT, codT, name: param, icit: icit), resultV);

    case final SLetKind letKind:
      return _elabLet(state, letKind, elabBody: _inferExpr);

    case SLamKind(
      :final param,
      :final paramSpan,
      :final domain,
      :final body,
      :final icit,
    ):
      // Lambda elaboration in infer mode. An unannotated lambda
      // (`(x) => body`) cannot synthesize its domain here; it only
      // elaborates in check mode against an explicit Pi (see `_checkExpr`
      // case 2). Reject it with a dedicated error.
      if (domain == null) {
        throw LambdaRequiresAnnotation(param, expr.span);
      }
      //
      // Body elaboration pushes the binder with its REAL Value-level
      // type (domV) into state and recursively calls `_inferExpr`.
      // Implicit-arg insertion inside a lambda body needs the real
      // type when resolving identifier refs.
      //
      // The returned VPi's codomain closure holds the body's INFERRED
      // TYPE quoted back to a term. A fabricated type here would be
      // fine when the returned VPi is discarded but LIES when a
      // lambda is passed as an argument to an implicit function (the
      // arg type unification would see `Type` instead of the real
      // codomain and solve the implicit incorrectly). So we compute the
      // real codomain, quote(bodyV) at pushed depth, wrapped in a
      // closure over the outer env.
      //
      // `bodyIsNormal` stays set since quote produces a normal
      // form by construction (keeps the linear-time Pi-quote fast
      // path).
      final (domT, _) = _inferExpr(state, domain);
      final domV = eval(domT, state.ctx.env);
      final pushed = state.push(param, domV, paramSpan);
      final (bodyT, bodyV) = _inferExpr(pushed, body);
      final bodyTypeT = quote(pushed.ctx.level, bodyV);
      return (
        TLam(domT, bodyT, name: param, icit: icit),
        VPi(
          domV,
          Closure(state.ctx.env, bodyTypeT, bodyIsNormal: true),
          name: param,
          icit: icit,
        ),
      );

    case SEqKind(:final lhs, :final rhs):
      // `lhs = rhs` is sugar for `Eq A lhs rhs`. Infer the left endpoint to
      // obtain the carrier, check the right endpoint against it, and build
      // the `Eq` value directly. The explicit `Eq A lhs rhs` form is an
      // ordinary application and reaches the same value. `Eq` is
      // universe-polymorphic, so its level is the sort level of the carrier.
      final (lhsT, lhsTypeV) = _inferExpr(state, lhs);
      final carrierT = quote(state.ctx.level, lhsTypeV);
      Level? eqLevel;
      if (lhsTypeV is! VUnknown) {
        final sortV = infer(state.ctx, carrierT);
        if (sortV is! VType) {
          throw NotAType(sortV);
        }
        eqLevel = sortV.level;
      }
      final rhsT = _checkExpr(state, rhs, lhsTypeV);
      final eqLevelParams =
          state.topEnv.lookupData('Eq')?.levelParams.length ?? 1;
      return (
        TData(
          'Eq',
          [carrierT, lhsT, rhsT],
          levels:
              eqLevelParams > 0 && eqLevel != null
                  ? [eqLevel]
                  : const <Level>[],
        ),
        const VProp(),
      );

    case SAppendKind(:final lhs, :final rhs):
      // `xs ++ ys` is sugar for `append A xs ys`. Infer the left list to
      // obtain the element type A, check the right list against `List A`,
      // and build the append application. The explicit `append A xs ys`
      // form reaches the same term.
      final (lhsT, lhsTypeV) = _inferExpr(state, lhs);
      final forced = forceHeadMeta(state.ctx, lhsTypeV);
      if (forced is! VData ||
          forced.name != 'List' ||
          forced.args.length != 1) {
        const expectedList = VData('List', [VUnknown()]);
        throw TypeMismatch(
          lhsTypeV,
          expectedList,
          ConvMismatch(lhsTypeV, expectedList),
          level: state.ctx.level,
        );
      }
      final rhsT = _checkExpr(state, rhs, lhsTypeV);
      final term = _appendAppTerm(state, forced.args[0], lhsT, rhsT, expr.span);
      return (term, lhsTypeV);

    case SAppKind():
      // Fully iterative SApp processing — O(1) stack regardless of
      // nesting depth. Collects all application levels (handling both
      // left-deep multi-arg `f(a)(b)(c)` and right-deep nested
      // `f(g(...(x)...))` chains) into a flat list, then processes
      // from innermost to outermost in a single loop.

      // 1. Walk the expression collecting all SApp levels.
      //    Follow the fn chain for left-deep, arg chain for right-deep.
      //    Each entry: (fnExpr, argExpr, followFn).
      final fns = <SExpr>[], argExprs = <SExpr>[], followFn = <bool>[];
      var cur = expr;
      while (cur.kind is SAppKind) {
        final k = cur.kind as SAppKind;
        fns.add(k.fn);
        argExprs.add(k.arg);
        if (k.fn.kind is SAppKind) {
          followFn.add(true);
          cur = k.fn;
        } else if (k.arg.kind is SAppKind) {
          followFn.add(false);
          cur = k.arg;
        } else {
          followFn.add(false);
          break;
        }
      }

      // 1.5. Propagate a known outer domain into a right-deep nested
      //      constructor argument. The reverse pass below elaborates the
      //      innermost application first; a constructor application in
      //      argument position would allocate its own parameter metas
      //      before the enclosing Pi domain is available, so its parameter
      //      meta would meet the outer one in subtype. Pre-solve the nested
      //      constructor's parameters from the known Pi domain and seed the
      //      flattened head entry. Ordinary right-deep chains skip this
      //      pass and keep the existing iterative path and allocation
      //      order.
      final n = fns.length;
      final headTs = List<Term?>.filled(n, null);
      final headVs = List<Value?>.filled(n, null);
      final headPis = List<VPi?>.filled(n, null);

      (Term, Value, VPi?) rawHead(int i) {
        final cachedT = headTs[i];
        final cachedV = headVs[i];
        if (cachedT != null && cachedV != null) {
          return (cachedT, cachedV, headPis[i]);
        }
        // Innermost or right-deep: infer the fn expression.
        final (rawFT, rawFV) = _inferExpr(state, fns[i]);
        final (impT, impV) = _insertImplicits(state, rawFT, rawFV, expr.span);
        final pi = _asHeadPi(state, impV);
        headTs[i] = impT;
        headVs[i] = impV;
        headPis[i] = pi;
        return (impT, impV, pi);
      }

      for (var i = 0; i < n - 1; i++) {
        if (followFn[i]) continue;
        final rootExpr = argExprs[i];
        final ctorApp = _constructorApplication(state, rootExpr);
        if (ctorApp == null) continue;
        final (_, _, outerPi) = rawHead(i);
        if (outerPi == null) continue;
        final expected = outerPi.domain;
        if (expected is! VData || state.ctx.metas == null) continue;
        final (dataDecl, ctorDecl, head, args) = ctorApp;
        if (dataDecl.name != expected.name ||
            args.length != ctorDecl.args.length ||
            dataDecl.params.length > expected.args.length) {
          continue;
        }
        final metas = state.ctx.metas!;
        if (expected.args
            .take(dataDecl.params.length)
            .any(
              (arg) =>
                  _containsUnsolvedMeta(arg, metas, state.ctx.env.topBindings),
            )) {
          continue;
        }
        // The nested root's constructor head is the first non-followFn
        // entry after the root.
        var k = i + 1;
        while (followFn[k]) {
          k++;
        }
        if (headTs[k] != null) continue;
        final solved = _solveCtorHead(
          state,
          dataDecl,
          ctorDecl,
          head,
          expected,
        );
        if (solved == null) continue;
        headTs[k] = solved.headT;
        headVs[k] = solved.headV;
        headPis[k] = _asHeadPi(state, solved.headV);
      }

      // 2. Process from innermost (last) to outermost (first).
      //    Maintain running (resultT, resultV).
      Term? resultT;
      Value? resultV;
      for (var i = n - 1; i >= 0; i--) {
        // 2a. Determine function head term and value.
        final Term headT;
        final Value headV;
        if (i == n - 1 || !followFn[i]) {
          // Innermost or right-deep: infer the fn expression, or reuse
          // the head pre-solved from an outer domain.
          final (rawT, rawV, _) = rawHead(i);
          headT = rawT;
          headV = rawV;
        } else {
          // Left-deep non-innermost: the fn is the previous result.
          final (impT, impV) = _insertImplicits(
            state,
            resultT!,
            resultV!,
            expr.span,
          );
          headT = impT;
          headV = impV;
        }

        // 2b. Determine the argument term.
        final Term argT;
        // When an opaque placeholder is resolved via TTop, headV is a
        // VNeutral(NTop(name)).  Extract the real Pi type from
        // topBindings so argument elaboration checks against the
        // correct domain.
        final headVAsPi = _asHeadPi(state, headV);
        if (i == fns.length - 1 || followFn[i]) {
          // Innermost or left-deep: arg is a raw SExpr.
          if (headVAsPi != null) {
            argT = _checkExpr(state, argExprs[i], headVAsPi.domain);
          } else {
            argT = _inferExpr(state, argExprs[i]).$1;
          }
        } else {
          // Right-deep non-innermost: the argument is the previous
          // result. Any leading implicit binders it still exposes are
          // trailing implicits of the inner application; insert them
          // before converting against the head's domain. Without this,
          // an implicit argument left unconsumed by inference (a
          // method projection's dictionary, for example) would be
          // compared as a function type against the domain.
          final (argTSrc, argVSrc) = _insertImplicits(
            state,
            resultT!,
            resultV!,
            expr.span,
          );
          if (headVAsPi != null) {
            final sr = subtype(
              state.ctx.level,
              argVSrc,
              headVAsPi.domain,
              dataDecls: state.ctx.dataDecls,
              metas: state.ctx.metas,
              topBindings: state.ctx.env.topBindings,
            );
            if (sr is ConvMismatch) {
              throw TypeMismatch(
                argVSrc,
                headVAsPi.domain,
                sr,
                level: state.ctx.level,
              );
            }
          }
          argT = argTSrc;
        }

        // 2b.5. A function-typed argument must not be an incomplete
        // constructor spine. Constructors are not first-class functions:
        // the kernel rejects a short TConstr, but the codomain evaluated
        // below would apply the argument, and a partial VConstr is not
        // applicable. Report the arity mismatch here instead.
        if (headVAsPi != null && headVAsPi.domain is VPi && argT is TConstr) {
          final incomplete = _incompleteConstructor(state, argT);
          if (incomplete != null) {
            final (dataDecl, ctorDecl) = incomplete;
            throw InductiveArityMismatch(
              dataName: dataDecl.name,
              ctorName: ctorDecl.name,
              gotArity: argT.args.length,
              expectedArity: dataDecl.params.length + ctorDecl.args.length,
            );
          }
        }

        // 2c. Build result term.
        final builtT = switch (headT) {
          TData(:final name, :final args, :final levels) =>
            TData(name, [...args, argT], levels: levels) as Term,
          TConstr(
            :final dataName,
            :final ctorName,
            :final args,
            :final levels,
          ) =>
            TConstr(dataName, ctorName, [...args, argT], levels: levels),
          _ => TApp(headT, argT),
        };

        // 2d. Advance type value to codomain. When the head's Pi
        // shape is unavailable (an unknown-typed head), the result
        // type is unknown, not `Type 0`.
        Value builtV = const VUnknown();
        if (headVAsPi != null) {
          final metas = state.ctx.metas;
          final argKey = eval(argT, state.ctx.env);
          final argV =
              metas == null
                  ? argKey
                  : forceMetaHead(argKey, metas, state.ctx.env.topBindings);
          final codEnv =
              metas == null
                  ? headVAsPi.codomain.env
                  : forceEnvMetaHeads(headVAsPi.codomain.env, metas);
          try {
            builtV = eval(headVAsPi.codomain.body, codEnv.extend(argV));
          } on StateError catch (_) {
            // The codomain eval failed — the VPi was built at a
            // different env depth.  Use the current elaboration env
            // which has the function params pushed at the right depth.
            final strippedV = _stripBodyIsNormal(headVAsPi) as VPi;
            builtV = eval(strippedV.codomain.body, state.ctx.env.extend(argV));
          }
        }

        resultT = builtT;
        resultV = builtV;
      }

      return (resultT!, resultV!);

    case SMatchKind():
      // SMatchKind routed to `_elabMatch`, which consumes
      // `_ElabState` directly, with real motive inference for the
      // explicit-motive case.
      //
      // Doxa motive convention (SPEC §8.5, matches kernel
      // `_InferMatchAfterMotive`): the motive IS the match's result
      // type directly, NOT a function from scrutinee-and-indices to
      // result type. `match n returning Nat -> Nat { ... }` means
      // the whole match-expression has type `Nat -> Nat`. Evaluating
      // the elaborated motive term under `state.ctx.env` yields the
      // inferred Value.
      //
      // No-returning path (motive is null in the emitted TMatch)
      // returns [VUnknown]. The kernel's _Infer(TMatch) would throw
      // `MatchMotiveRequired` there; the check-mode path handles
      // no-motive by synthesizing from `expected` (and pattern
      // unification solves indexed-family motives).
      //
      // A family motive (`returning (k: T) => P k`) is lowered to the
      // data type's recursor, so `_elabMatch` returns a recursor
      // application instead of a TMatch. Its type is inferred normally.
      final term = _elabMatch(state, expr);
      if (term is TMatch) {
        final matchTerm = term;
        if (matchTerm.motive == null) {
          return (term, const VUnknown());
        }
        final motiveV = eval(matchTerm.motive!, state.ctx.env);
        return (term, motiveV);
      }
      return (term, infer(state.ctx, term));

    case SQuotKind(:final carrier, :final relation):
      final (carrierT, carrierV) = _inferExpr(state, carrier);
      // `Quot(A, R)` is sort-preserving: its sort is the carrier's type,
      // which must be a sort (`Type u`, `Prop`, or `SProp`).
      if (carrierV is! VType && carrierV is! VProp && carrierV is! VSProp) {
        throw NotAType(carrierV);
      }
      // The relation must be `A -> A -> Prop`. Checking it here (rather
      // than inferring and discarding its type) keeps the diagnostic on
      // the relation's own span; the kernel rule repeats the check as the
      // authority.
      final relationT = _checkExpr(
        state,
        relation,
        quotRelationType(state.ctx, eval(carrierT, state.ctx.env)),
      );
      final sortT = quotSortValueTerm(carrierV, metas: state.ctx.metas);
      final quotTerm = TQuot(carrierT, relationT, sortT);
      return (quotTerm, carrierV);

    // The three quotient forms are check-mode rules: the expected type
    // supplies the quotient, the relation, and the result type.
    case SQuotMkKind():
      throw QuotientNeedsExpectedType('mk', expr.span);

    case SQuotLiftKind():
      throw QuotientNeedsExpectedType('lift', expr.span);

    case SQuotSoundKind():
      throw QuotientNeedsExpectedType('Quot.sound', expr.span);

    case SQuotIndKind():
      throw QuotientNeedsExpectedType('Quot.ind', expr.span);

    case SIntersectionKind(:final constraints):
      throw UnresolvedName(
        'intersection constraint (${constraints.join(" & ")}) used as an expression',
        expr.span,
      );

    case SCalcKind(:final steps):
      return _inferCalc(state, steps);

    case SByKind():
      throw TacticFailed(
        'by { ... } requires an expected type (check mode)',
        expr.span,
      );
  }
}

/// Record a [SemInfo] entry during elaboration, if semantic metadata
/// collection is enabled on the current [MetaContext].
void _recordSemInfo(
  _ElabState state,
  DoxaSpan span,
  String name,
  SemInfoKind kind,
  Value type,
  DoxaSpan? defSpan, {
  String? definitionName,
  DoxaSpan? definitionSpan,
  String? definitionFile,
}) {
  final infos = state.ctx.metas?.semInfos;
  if (infos == null) return;
  infos.add(
    SemInfo(
      span: span,
      name: name,
      kind: kind,
      type: prettyTerm(quote(state.ctx.level, type), outerDepth: 0),
      defSpan: defSpan?.isSynthetic == true ? null : defSpan,
      defFile:
          defSpan == null
              ? null
              : state.topEnv.importState.definitionFiles[name.contains('.')
                  ? name.substring(name.lastIndexOf('.') + 1)
                  : name],
      definitionName: definitionName,
      definitionSpan:
          definitionSpan?.isSynthetic == true ? null : definitionSpan,
      definitionFile: definitionFile,
    ),
  );
}

/// The definition target for a constructor reference.
///
/// A product-form record's `mk` constructor is generated by the parser and
/// has no source span. Its definition is the owning data declaration, so
/// navigation, references, and rename use the data name and span. Every
/// other constructor returns null overrides and keeps its own span.
({String? name, DoxaSpan? span, String? file}) _generatedCtorDefinition(
  _ElabState state,
  DataDecl dataDecl,
  CtorDecl ctor,
) {
  if (!ctor.span.isSynthetic || dataDecl.source.productFields == null) {
    return (name: null, span: null, file: null);
  }
  return (
    name: dataDecl.name,
    span: dataDecl.span,
    file: state.topEnv.importState.definitionFiles[dataDecl.name],
  );
}

/// Check-mode elaboration: produce a Term whose type is [expected].
///
/// Dispatch order (following the check rule in Kovács's
/// elaboration-zoo implicit-arguments stage):
///
///   1. **Implicit-Pi auto-λ**. If [expected] is
///      `VPi(_, _, Icit.implicit)`, regardless of [expr]'s shape,
///      introduce an implicit lambda and recurse against the opened
///      codomain, i.e. `check Γ e (Pi x {A} B) = Lam x {A} (check
///      (Γ, x:A) e B)`. The user need not write a lambda; the
///      elaborator supplies one.
///
///   2. **SLamKind against explicit Pi**. Sort-check the
///      SLam's annotation, unify with `expected.domain`, push state,
///      check body against the opened codomain. The surface grammar
///      only produces annotated SLam today, so the no-domain branch
///      is substrate for future unannotated-lambda inference.
///
///   3. **SMatchKind without `returning`**. Emit
///      TMatch with motive=null; the kernel's check-mode TMatch path
///      (`_CheckMatchScrutineeType` in eval.dart) uses `expected` as
///      the constant motive at each arm. Handles all non-dependent
///      check-mode matches end-to-end. Dependent-motive cases where
///      `expected`'s shape depends on scrutinee indices are handled by
///      index refinement via pattern unification at elab time, the
///      kernel stays dumb per SPEC §4.5's linear-time invariant.
///
///   4. **Infer-then-conv fallback**. For every other
///      combination: infer [expr]'s type, conv against [expected],
///      raise `TypeMismatch` on mismatch. This is also the hook at
///      which coercion insertion, typeclass resolution, and the
///      elaborator's own `insert'` plug in.
///
/// Invariant: the returned [Term] has type [expected] in [state.ctx]
/// modulo whatever meta-solves conv commits (see [conv]'s metas
/// parameter, pattern unification).
// ignore: unused_element
Term _checkExpr(_ElabState state, SExpr expr, Value expected) {
  // Provenance seed: a `TypeMismatch` raised while checking `expr` (or
  // any sub-expression, since `_checkExpr`/`_inferExpr` recurse) carries
  // no span when it leaves the kernel's conv. We attach `expr.span` here.
  // `withSpan` keeps the innermost attach: the deepest `_checkExpr` frame
  // (smallest sub-expression) tags the error first, and the enclosing
  // frames' re-throws leave that precise span intact. This is the first
  // consumer of the elaborator's source-to-semantic map; the same site
  // is where a future hover/go-to-def channel would record facts. The
  // span is also published on the meta context so postponed constraints
  // record their innermost origin.
  final metas = state.ctx.metas;
  final previousSpan = metas?.activeSpan;
  metas?.activeSpan = expr.span;
  try {
    return _checkExprInner(state, expr, expected);
  } on TypeMismatch catch (e) {
    throw e.withSpan(expr.span);
  } finally {
    metas?.activeSpan = previousSpan;
  }
}

/// Elaborate a let-binding, shared by infer mode and check mode.
///
/// [elabBody] elaborates the body under [state] extended with the
/// binding. Infer mode passes `_inferExpr`; check mode passes a callback
/// that checks the body against the expected type. Binder elaboration,
/// the emitted `TLet`, and its `recDecreasingArg`/`recArity` metadata are
/// the same in both modes; only the body elaboration differs.
(Term, Value) _elabLet(
  _ElabState state,
  SLetKind kind, {
  required (Term, Value) Function(_ElabState, SExpr) elabBody,
}) {
  final param = kind.param;
  final paramSpan = kind.paramSpan;
  final domain = kind.domain;
  final bound = kind.bound;
  final body = kind.body;
  if (kind.isRec) {
    // Recursive local binding `val rec f(x: T): R = body; result`.
    // The domain is a Pi type built by the parser, and the bound is
    // a lambda chain. Self-references inside the lambda body are NOT
    // supported (use a top-level `fun` for full recursion). The
    // result body CAN reference the function via the TLet binder.
    // At eval time, the TLet wraps the bound in a VFun guard.
    final (piTerm, _) = _inferExpr(state, domain!);
    final piV = eval(piTerm, state.ctx.env);

    // Extract params and inner body from the lambda chain bound.
    final List<SExpr> paramDomains = [];
    final List<String> paramNames = [];
    final List<DoxaSpan> paramSpans = [];
    SExpr innerBody = bound;
    var extracting = true;
    while (extracting) {
      switch (innerBody.kind) {
        case SLamKind(
          :final param,
          :final paramSpan,
          :final domain,
          :final body,
        ):
          paramNames.add(param);
          paramDomains.add(domain!);
          paramSpans.add(paramSpan);
          innerBody = body;
        default:
          extracting = false;
      }
    }

    // Elaborate param domains and build the TLam chain.
    // The lambda body is elaborated WITHOUT the rec name in scope.
    var funState = state;
    final domainTerms = <Term>[];
    for (var i = 0; i < paramNames.length; i++) {
      final (domT, _) = _inferExpr(funState, paramDomains[i]);
      final domV = eval(domT, funState.ctx.env);
      domainTerms.add(domT);
      funState = funState.push(paramNames[i], domV, paramSpans[i]);
    }
    Term funcBody = _inferExpr(funState, innerBody).$1;
    for (var i = paramNames.length - 1; i >= 0; i--) {
      funcBody = TLam(domainTerms[i], funcBody, name: paramNames[i]);
    }
    final boundV = eval(funcBody, state.ctx.env);
    // Build TLet with isRec: the body elaborates under pushWith
    // so TBound(0) resolves to the VFun at eval time.
    const decreasingArg = 0;
    final arity = paramNames.length;
    final (bodyTerm, bodyV) = elabBody(
      state.pushWith(param, piV, boundV, paramSpan),
      body,
    );
    return (
      TLet(
        piTerm,
        funcBody,
        bodyTerm,
        name: param,
        isRec: true,
        recDecreasingArg: decreasingArg,
        recArity: arity,
      ),
      bodyV,
    );
  }
  // Non-recursive let-binding.
  final Term domainTerm;
  final Term boundTerm;
  if (domain == null) {
    // Inferred binder: synthesize the bound expr's type and quote
    // it back to a domain term in the current scope.
    final (inferredBound, boundType) = _inferExpr(state, bound);
    boundTerm = inferredBound;
    domainTerm = quote(state.ctx.level, boundType);
  } else {
    // Annotated binder: elaborate domain, then check bound against it.
    final (annTerm, _) = _inferExpr(state, domain);
    domainTerm = annTerm;
    final domainV = eval(domainTerm, state.ctx.env);
    boundTerm = _checkExpr(state, bound, domainV);
  }
  final domainV = eval(domainTerm, state.ctx.env);
  final boundV = eval(boundTerm, state.ctx.env);
  final (bodyTerm, bodyV) = elabBody(
    state.pushWith(param, domainV, boundV, paramSpan),
    body,
  );
  return (TLet(domainTerm, boundTerm, bodyTerm, name: param), bodyV);
}

/// True when [value] is a neutral whose head is an unsolved metavariable.
///
/// [forceMetaHead] resolves solved heads; a neutral that still has an
/// [NMeta] head is therefore unsolved. The helper only needs the head
/// shape, so a spine is walked to its function.
bool _hasUnsolvedMetaHead(Value value) {
  Neutral? neutral = value is VNeutral ? value.neutral : null;
  while (neutral is NApp) {
    neutral = neutral.fn;
  }
  return neutral is NMeta;
}

/// True when [value] contains an unsolved metavariable anywhere.
///
/// Reifies [value] at the current context level so data and constructor
/// arguments, neutral spines, and Pi/lambda closures are all inspected
/// precisely. Solved metavariables are inlined before the scan, so a
/// concrete function type is not mistaken for an unsolved closure.
bool _containsUnsolvedMetaPrecise(_ElabState state, Value value) {
  final metas = state.ctx.metas;
  if (metas == null) return false;
  final quoted = quoteWithMetas(state.ctx.level, value, metas);
  final inlined = inlineSolvedMetas(quoted, metas, outerDepth: state.ctx.level);
  return firstMetaIdIn(inlined) != null;
}

/// A class projection reference resolved for check-mode elaboration.
typedef _ProjectionRef =
    ({
      String qualified,
      ClassInfo classInfo,
      String methodName,
      TopBindingEntry entry,
      DataDecl? qualifierData,
      DoxaSpan? qualifierSpan,
      String? qualifierName,
    });

/// Resolve [expr] to a class projection through the inference path's
/// resolution rules, or null when it names a local, a constructor, a
/// top-level binding, a record field, or anything else.
_ProjectionRef? _resolveProjectionRef(_ElabState state, SExpr expr) {
  final kind = expr.kind;
  String? qualified;
  DataDecl? qualifierData;
  DoxaSpan? qualifierSpan;
  String? qualifierName;
  if (kind is SIdentKind) {
    final name = kind.name;
    if (state.lookupLocal(name) != null) return null;
    if (state.topEnv.lookupData(name) != null) return null;
    if (_constructorRef(state, name) != null) return null;
    final topIndex = state.topEnv.indexOfFromEnd(name);
    qualified = _resolveBareClassMethod(state, name, expr.span, topIndex);
    if (qualified == null) return null;
  } else if (kind is SDotKind) {
    final qualifier = kind.qualifier;
    String? qualName;
    if (qualifier.kind is SIdentKind) {
      qualName = (qualifier.kind as SIdentKind).name;
    } else if (qualifier.kind is SAppKind) {
      final fn = (qualifier.kind as SAppKind).fn.kind;
      if (fn is SIdentKind) qualName = fn.name;
    }
    if (qualName == null) return null;
    // A record-typed local qualifier goes through the record projection path
    // before class-qualified lookup, as it does in inference.
    if (qualifier.kind is SIdentKind) {
      final local = state.lookupLocal(qualName);
      if (local != null) {
        final type = local.$2;
        if (type is VData && _isRecord(type.name, state.topEnv.dataDecls)) {
          return null;
        }
      } else {
        qualifierData = state.topEnv.lookupData(qualName);
        qualifierSpan = qualifier.span;
        qualifierName = qualName;
      }
    }
    final declared = _declaringClasses(
      state.topEnv.classRegistry,
      qualName,
      kind.name,
    );
    if (declared.isEmpty) return null;
    if (declared.length > 1) {
      throw AmbiguousClassMethod(kind.name, [
        for (final candidate in declared) '$candidate.${kind.name}',
      ], expr.span);
    }
    qualified = '${declared.single}.${kind.name}';
  } else {
    return null;
  }
  final dot = qualified.indexOf('.');
  if (dot < 0) return null;
  final className = qualified.substring(0, dot);
  final methodName = qualified.substring(dot + 1);
  final classInfo = state.topEnv.classRegistry[className];
  if (classInfo == null) return null;
  final entry = state.ctx.env.lookupTop(qualified);
  if (entry == null) return null;
  return (
    qualified: qualified,
    classInfo: classInfo,
    methodName: methodName,
    entry: entry,
    qualifierData: qualifierData,
    qualifierSpan: qualifierSpan,
    qualifierName: qualifierName,
  );
}

/// Check a class projection with no explicit method arguments against
/// [expected], or return null to leave the expression to the ordinary
/// infer-then-convert path.
///
/// A known expected type solves the class parameters before the dictionary
/// is resolved, so `Monoid.one`, `AddMonoid.addZero`, and `Ring.one` work
/// where their result type is known. An unsolved expected meta or an
/// undetermined class parameter is not guessed.
Term? _checkClassProjection(_ElabState state, SExpr expr, Value expected) {
  final expectedV = forceHeadMeta(state.ctx, expected);
  if (expectedV is VUnknown || _hasUnsolvedMetaHead(expectedV)) return null;
  final metas = state.ctx.metas;
  if (metas == null) return null;
  final ref = _resolveProjectionRef(state, expr);
  if (ref == null) return null;
  SExpr? methodType;
  for (final method in ref.classInfo.methods) {
    if (method.$1 == ref.methodName) {
      methodType = method.$2;
      break;
    }
  }
  if (methodType == null) return null;
  final (methodBinders, _) = _peelMethodType(methodType);
  if (methodBinders.isNotEmpty) return null;

  final snapshot = metas.snapshot();
  var curT = TTop(ref.qualified) as Term;
  var curV = ref.entry.type;
  final classMetaValues = <Value>[];
  for (var i = 0; i < ref.classInfo.typeParams.length; i++) {
    if (curV is! VPi || curV.icit != Icit.implicit) {
      metas.restore(snapshot);
      return null;
    }
    final pi = curV;
    final (_, metaTerm, metaValue) = _freshImplicitMeta(
      state,
      pi.domain,
      expr.span,
    );
    classMetaValues.add(metaValue);
    curT = TApp(curT, metaTerm);
    curV = eval(pi.codomain.body, pi.codomain.env.extend(metaValue));
  }
  if (curV is! VPi || curV.icit != Icit.implicit) {
    metas.restore(snapshot);
    return null;
  }
  final dictPi = curV;
  final dictDomain = forceHeadMeta(state.ctx, dictPi.domain);
  if (dictDomain is! VData || dictDomain.name != ref.classInfo.className) {
    metas.restore(snapshot);
    return null;
  }

  final resultV = _evalPiCodomain(
    state,
    dictPi,
    VNeutral(NVar(state.ctx.level)),
  );
  final solve = subtype(
    state.ctx.level,
    resultV,
    expectedV,
    dataDecls: state.ctx.dataDecls,
    metas: metas,
    topBindings: state.ctx.env.topBindings,
  );
  if (solve is ConvMismatch) {
    throw TypeMismatch(resultV, expectedV, solve, level: state.ctx.level);
  }

  final initialTarget = VData(ref.classInfo.className, [
    for (final value in classMetaValues) _forceInstanceArg(state, value),
  ], levels: dictDomain.levels);
  final localIndex = _localDictionaryIndex(
    state,
    ref.classInfo.className,
    initialTarget,
  );
  final solvedParams = [
    for (final value in classMetaValues) _forceInstanceArg(state, value),
  ];
  final target = VData(
    ref.classInfo.className,
    solvedParams,
    levels: dictDomain.levels,
  );
  ({Term term, Value type})? direct;
  final Term dictionary;
  if (localIndex != null) {
    dictionary = TBound(localIndex);
  } else if (state.instanceScope != null &&
      state.instanceScope!.methodIndex.containsKey(ref.methodName) &&
      _currentInstanceMatchesGoal(state, target)) {
    direct = _selectCurrentInstanceMethod(state, ref.methodName, expr.span);
    dictionary = const TUnknown();
  } else if (solvedParams.any(
    (value) => _containsUnsolvedMetaPrecise(state, value),
  )) {
    final (placeholderId, placeholderTerm, _) = _freshImplicitMeta(
      state,
      dictPi.domain,
      expr.span,
      typeclassPlaceholder: true,
    );
    _recordDeferredTypeclassObligation(
      state,
      className: ref.classInfo.className,
      target: target,
      placeholderMetaId: placeholderId,
      span: expr.span,
    );
    dictionary = placeholderTerm;
  } else {
    final found = _searchInstance(
      state,
      ref.classInfo,
      target,
      _InstanceSearchContext.fresh(
        state.topEnv.importState.instanceSearchBackstop,
      ),
      expr.span,
    );
    if (found == null) {
      throw NoInstanceFound(
        ref.classInfo.className,
        _renderInstanceGoal(state, target),
        expr.span,
      );
    }
    dictionary = found;
  }
  final Term term;
  final Value finalV;
  if (direct != null) {
    term = direct.term;
    finalV = direct.type;
  } else {
    final consumed = _consumeImplicit(state, curT, dictPi, dictionary);
    term = consumed.$1;
    finalV = consumed.$2;
  }
  final finalCheck = subtype(
    state.ctx.level,
    finalV,
    expectedV,
    dataDecls: state.ctx.dataDecls,
    metas: metas,
    topBindings: state.ctx.env.topBindings,
  );
  if (finalCheck is ConvMismatch) {
    throw TypeMismatch(finalV, expectedV, finalCheck, level: state.ctx.level);
  }
  if (ref.qualifierData != null) {
    final dataDecl = ref.qualifierData!;
    _recordSemInfo(
      state,
      ref.qualifierSpan!,
      ref.qualifierName!,
      SemInfoKind.dataType,
      eval(_dataSignatureTerm(dataDecl), state.ctx.env),
      dataDecl.span,
    );
  }
  _recordSemInfo(
    state,
    expr.span,
    ref.qualified,
    SemInfoKind.topBinding,
    ref.entry.type,
    state.topEnv.spanOf(ref.qualified),
  );
  return term;
}

Term _checkExprInner(_ElabState state, SExpr expr, Value expected) {
  // 0. Auto-`refl`. A bare `refl` (a plain identifier resolving to the
  // prelude's `Eq.refl`) checked against `Eq[A] x y` is sugar for
  // `refl x` with the type and index inferred. Emit the full
  // `TConstr('Eq', 'refl', [A, x])` here rather than the bare nullary
  // spine: the kernel's check-mode rule would fill the arguments from
  // the expected type, but the stored term is later re-evaluated by
  // `_shimState`, where a zero-argument `VConstr('Eq', 'refl')` that
  // reaches an `Eq.rec`/`Eq.ind` match violates the constructor-arity
  // invariant. Quoting `A` and `x` from the expected type keeps the
  // elaborated term self-contained.
  final ek = expr.kind;
  if (ek is SIdentKind &&
      ek.name == 'refl' &&
      state.topEnv.lookupData('Eq') != null) {
    final expectedV = forceHeadMeta(state.ctx, expected);
    if (expectedV is VData &&
        expectedV.name == 'Eq' &&
        expectedV.args.length == 3 &&
        state.topEnv.lookupData('Eq')?.levelParams.length ==
            expectedV.levels.length) {
      final a = expectedV.args[0];
      var x = expectedV.args[1];
      var y = expectedV.args[2];
      final metas = state.ctx.metas;
      if (metas != null) {
        x = forceMetaHead(x, metas, state.ctx.env.topBindings);
        y = forceMetaHead(y, metas, state.ctx.env.topBindings);
        if (_hasUnsolvedMetaHead(x) && _hasUnsolvedMetaHead(y)) {
          // Both sides are unconstrained. Synthesizing `refl x` here would
          // put an unsolved meta into the term and guess the index, so the
          // natural form is rejected with the same mismatch diagnostic the
          // kernel would raise for two distinct neutral sides.
          throw TypeMismatch(
            x,
            y,
            ConvMismatch(y, x),
            level: state.ctx.level,
            span: expr.span,
          );
        }
      }
      final convResult = conv(
        state.ctx.level,
        x,
        y,
        dataDecls: state.ctx.dataDecls,
        metas: metas,
        topBindings: state.ctx.env.topBindings,
      );
      if (convResult is ConvMismatch) {
        // The two sides are not definitionally equal. The structural check
        // would report an arity error on the nullary constructor spine, so
        // raise the actual divergence against the equation's two indices.
        throw TypeMismatch(
          x,
          y,
          convResult,
          level: state.ctx.level,
          span: expr.span,
        );
      }
      if (metas != null) {
        x = forceMetaHead(x, metas, state.ctx.env.topBindings);
        y = forceMetaHead(y, metas, state.ctx.env.topBindings);
        if (_hasUnsolvedMetaHead(x) || _hasUnsolvedMetaHead(y)) {
          // Conversion accepted the pair but left one side undetermined.
          // The index is not fixed by the expected equation, so do not
          // choose a representative for it.
          throw TypeMismatch(
            x,
            y,
            ConvMismatch(y, x),
            level: state.ctx.level,
            span: expr.span,
          );
        }
      }
      final aTerm = quote(state.ctx.level, a);
      final xTerm = quote(state.ctx.level, x);
      return TConstr('Eq', 'refl', [aTerm, xTerm], levels: expectedV.levels);
    }
  }

  // 0b. Quotient forms. Each reads its type from [expected]: the quotient
  // for `mk`, the function type for `lift`, and the equation for
  // `Quot.sound`.
  switch (ek) {
    case SQuotMkKind(:final arg):
      final expectedV = forceHeadMeta(state.ctx, expected);
      if (expectedV is! VQuot) throw NotAQuotient(expectedV);
      final argT = _checkExpr(state, arg, expectedV.carrier);
      return TQuotMk(
        argT,
        quotSortValueTerm(expectedV.sort, metas: state.ctx.metas),
      );
    case SQuotLiftKind(:final fn, :final proof):
      final expectedV = forceHeadMeta(state.ctx, expected);
      if (expectedV is! VPi) throw NotAFunction(expectedV);
      final quotV = expectedV.domain;
      if (quotV is! VQuot) throw NotAQuotient(quotV);
      // The result type is fixed by `lift`'s type, so a codomain that
      // reads the quotient element would be a dependent elimination.
      // The slice has no dependent elimination. Mirrors the kernel rule
      // in `_Check(TQuotLift)`.
      if (mentionsEnclosingBinder(expectedV.codomain.body)) {
        throw QuotLiftNeedsConstantResult(expectedV);
      }
      final resultSort = quotLiftResultSort(
        state.ctx,
        quotV,
        expectedV.codomain,
      );
      if (resultSort is! VType) {
        throw QuotLiftNeedsTypeResult(expectedV, resultSort);
      }
      final level = state.ctx.level;
      final bodyV = eval(
        expectedV.codomain.body,
        expectedV.codomain.env.extend(VNeutral(NVar(level))),
      );
      final fnT = _checkExpr(
        state,
        fn,
        arrowType(state.ctx, quotV.carrier, bodyV),
      );
      final compatV = quotLiftCompatibilityType(
        state.ctx,
        carrier: quotV.carrier,
        relation: quotV.relation,
        fn: eval(fnT, state.ctx.env),
        body: bodyV,
        resultLevel: resultSort.level,
      );
      final Term proofT;
      try {
        proofT = _checkExpr(state, proof, compatV);
      } on TypeMismatch catch (e) {
        // The failure is the compatibility condition.
        throw QuotFnNotRespectingRelation(e.got, compatV);
      }
      return TQuotLift(fnT, proofT);
    case SQuotSoundKind(:final proof):
      final shape = quotSoundShape(
        forceHeadMeta(state.ctx, expected),
        metas: state.ctx.metas,
      );
      if (shape == null) {
        throw QuotSoundNeedsInjection(forceHeadMeta(state.ctx, expected));
      }
      final relationV = apply(
        apply(shape.quot.relation, shape.lhs, state.ctx.dataDecls),
        shape.rhs,
        state.ctx.dataDecls,
      );
      final proofT = _checkExpr(state, proof, relationV);
      return TQuotSound(
        quote(state.ctx.level, shape.lhs),
        quote(state.ctx.level, shape.rhs),
        proofT,
      );
    case SQuotIndKind(:final proof):
      final expectedV = forceHeadMeta(state.ctx, expected);
      if (expectedV is! VPi) throw NotAFunction(expectedV);
      final quotV = expectedV.domain;
      if (quotV is! VQuot) throw NotAQuotient(quotV);
      final resultSort = quotIndResultSort(
        state.ctx,
        quotV,
        expectedV.codomain,
      );
      if (resultSort is! VProp) {
        throw QuotIndNeedsPropResult(expectedV, resultSort);
      }
      final parts = quotIndParts(state.ctx, quotV, expectedV.codomain);
      final proofT = _checkExpr(state, proof, parts.proofType);
      return TQuotInd(parts.motive, proofT);
    case SEqKind(:final lhs, :final rhs):
      // When the goal is already `Eq A l r`, use its carrier and check both
      // endpoints against it. Otherwise fall through to the infer path, which
      // reads the carrier from the left endpoint's inferred type.
      final expectedV = forceHeadMeta(state.ctx, expected);
      if (expectedV is VData &&
          expectedV.name == 'Eq' &&
          expectedV.args.length == 3 &&
          state.topEnv.lookupData('Eq')?.levelParams.length ==
              expectedV.levels.length) {
        final carrierV = expectedV.args[0];
        final carrierT = quote(state.ctx.level, carrierV);
        final lhsT = _checkExpr(state, lhs, carrierV);
        final rhsT = _checkExpr(state, rhs, carrierV);
        return TData('Eq', [carrierT, lhsT, rhsT], levels: expectedV.levels);
      }
      break;
    case SAppendKind(:final lhs, :final rhs):
      // When the goal is `List A`, use A as the element type and check both
      // operands against it. Otherwise fall through to the infer path.
      final expectedV = forceHeadMeta(state.ctx, expected);
      if (expectedV is VData &&
          expectedV.name == 'List' &&
          expectedV.args.length == 1) {
        final lhsT = _checkExpr(state, lhs, expectedV);
        final rhsT = _checkExpr(state, rhs, expectedV);
        return _appendAppTerm(state, expectedV.args[0], lhsT, rhsT, expr.span);
      }
      break;
    case _:
      break;
  }

  // 1. Implicit-Pi auto-λ.
  //    Introduces an implicit λ when the expression is not already an
  //    implicit lambda written by the user.  If the user wrote
  //    `{x: A} => body` and the expected type is `{x: A} -> B`, the
  //    SLamKind check (case 2 below) will handle it directly.
  if (expected is VPi &&
      expected.icit == Icit.implicit &&
      !(expr.kind is SLamKind &&
          (expr.kind as SLamKind).icit == Icit.implicit)) {
    final name = expected.name ?? '_';
    // Domain term for the introduced TLam: quote expected.domain at
    // the outer level so it's a well-scoped Term relative to the
    // current state. (The kernel re-evals it at check time.)
    final domTerm = quote(state.ctx.level, expected.domain);
    // Open the codomain at the current level; the introduced lambda's
    // body will be checked under the extended state at level+1.
    final opened = eval(
      expected.codomain.body,
      expected.codomain.env.extend(VNeutral(NVar(state.ctx.level))),
    );
    final pushed = state.push(name, expected.domain);
    final bodyT = _checkExpr(pushed, expr, opened);
    return TLam(domTerm, bodyT, name: expected.name, icit: Icit.implicit);
  }

  // 2. SLamKind against explicit or implicit Pi.
  //    When the expected Pi is implicit but the lambda is explicit, or
  //    vice versa, the icit mismatch is handled by the auto-λ case (1)
  //    or falls through to infer-then-conv below.  Here we match the
  //    common case where both sides agree.
  final kind = expr.kind;
  if (kind is SLamKind && expected is VPi) {
    // The domain term for the introduced TLam. When the lambda carries
    // an annotation, infer it and unify with expected.domain (sort-check
    // is subsumed by the conv, a non-sort domain would still mismatch
    // expected.domain structurally). When unannotated (`(x) => body`),
    // take the domain straight from the expected Pi by quoting
    // expected.domain at the outer level.
    final lamDomain = kind.domain;
    final Term domT;
    if (lamDomain == null) {
      domT = quote(state.ctx.level, expected.domain);
    } else {
      final (annT, _) = _inferExpr(state, lamDomain);
      final domV = eval(annT, state.ctx.env);
      final domConv = conv(
        state.ctx.level,
        domV,
        expected.domain,
        dataDecls: state.ctx.dataDecls,
        metas: state.ctx.metas,
        topBindings: state.ctx.env.topBindings,
      );
      if (domConv is ConvMismatch) {
        throw TypeMismatch(
          domV,
          expected.domain,
          domConv,
          level: state.ctx.level,
        );
      }
      domT = annT;
    }
    // Check body against the opened codomain under the pushed state.
    // We use expected.domain for the binder's type, for the annotated
    // case it's been conv'd equal to the annotation, and it's the
    // original closure-captured shape the codomain closure was built
    // against.
    final opened = eval(
      expected.codomain.body,
      expected.codomain.env.extend(VNeutral(NVar(state.ctx.level))),
    );
    final pushed = state.push(kind.param, expected.domain, kind.paramSpan);
    final bodyT = _checkExpr(pushed, kind.body, opened);
    return TLam(domT, bodyT, name: kind.param, icit: kind.icit);
  }

  // 3. SMatchKind without explicit `returning` motive: pass
  //    `expected` to `_elabMatch` to drive per-arm check-mode
  //    elaboration with first-order index refinement. For non-
  //    indexed data or when refinement is trivial, this collapses
  //    to checking each arm body against `expected` directly (a
  //    constant motive). For indexed families, first-order refinement
  //    solves the `Vec.tail`-shape cases where the result type depends
  //    on the scrutinee's index.
  //
  //    The explicit-motive case (`match n returning P { ... }`) falls
  //    through to the infer-then-conv path: the evaluated P is the
  //    inferred Value, and conv checks P ≡ expected. Non-first-order
  //    cases (a motive that needs higher-order unification) still
  //    fail here, closing that gap requires a meta-driven path.
  if (kind is SMatchKind && kind.motive == null) {
    return _elabMatch(state, expr, expected: expected);
  }

  // 3.4. SCalcKind: an endpoint `_` reads from the goal. When [expected] is
  //    an equality, its carrier and endpoints resolve the first left and
  //    last right holes; the elaborated chain is then compared as subtype.
  if (kind is SCalcKind) {
    return _checkCalc(state, kind, expected);
  }

  // 3.5. SByKind: tactic block. Check against expected type.
  if (kind is SByKind) {
    return _elabTacticBlock(state, kind, expected, expr.span);
  }

  // 3.55. A bare constructor against a function type is a partial
  //    application. Constructors are not first-class values: the kernel
  //    rejects a TConstr spine shorter than the constructor's declared
  //    arity, and the application spine would otherwise evaluate a
  //    codomain over a non-function VConstr (see the SAppKind case).
  //    Report the arity mismatch at the constructor head instead. A
  //    nullary constructor is complete; checking it against a function
  //    type is an ordinary type mismatch, so leave it to the
  //    infer-then-conv fallback.
  if (expected is VPi && kind is SIdentKind) {
    final ctor = _constructorRef(state, kind.name);
    if (ctor != null) {
      final (dataDecl, ctorDecl) = ctor;
      final arity = dataDecl.params.length + ctorDecl.args.length;
      if (arity > 0) {
        throw InductiveArityMismatch(
          dataName: dataDecl.name,
          ctorName: ctorDecl.name,
          gotArity: 0,
          expectedArity: arity,
        );
      }
    }
  }

  // 3.6. Constructor application against a matching expected data type.
  //    Elaborating a constructor application by inference first leaves
  //    the data parameters as unsolved metas while the explicit
  //    arguments are checked. When an argument's type mentions such a
  //    parameter (e.g. `(y: A) -> R y x -> Box3 A R`), the expected
  //    domain contains a non-pattern meta spine (`?R y x`) that pattern
  //    unification cannot solve later. Solve the parameters from the
  //    expected type first, then check the arguments against the
  //    instantiated Pi domains.
  if (expected is VData && state.ctx.metas != null) {
    final ctorApp = _constructorApplication(state, expr);
    if (ctorApp != null) {
      final (dataDecl, ctorDecl, head, args) = ctorApp;
      if (dataDecl.name == expected.name &&
          args.length == ctorDecl.args.length &&
          dataDecl.params.length <= expected.args.length) {
        final checked = _checkCtorApp(
          state,
          dataDecl,
          ctorDecl,
          head,
          args,
          expected,
        );
        if (checked != null) return checked;
      }
    }
  }

  // 3.7. SLetKind. A block checked against a result type elaborates its
  //    tail expression in the block's scope, so a `val` binding of a
  //    dictionary type supplies the trailing implicit of a call in tail
  //    position. Binder and bound-expression handling is shared with infer
  //    mode; only the body is checked against [expected].
  if (kind is SLetKind) {
    return _elabLet(
      state,
      kind,
      elabBody:
          (pushed, body) => (_checkExpr(pushed, body, expected), expected),
    ).$1;
  }

  // 3.8. Class projections with no explicit method arguments. The expected
  //    type solves the class parameters before the dictionary is resolved,
  //    so a bare or class-qualified projection such as `Monoid.one` works
  //    where its result type is known. Explicit-argument methods keep the
  //    application path, and an unknown expected type falls through.
  final projection = _checkClassProjection(state, expr, expected);
  if (projection != null) return projection;

  // 4. Infer-then-conv fallback.
  final (rawTerm, rawInferred) = _inferExpr(state, expr);
  // Insert trailing implicit arguments before converting against the
  // expected type. A term whose inferred type still has leading implicit
  // Pi binders, e.g. a bare constructor `nil : {A: Type} -> List A`, or
  // `cons x xs` whose element type is implicit, is finished here by
  // solving those implicits against `expected` via metavariables, unless
  // `expected` is itself an implicit Pi (case 1 above already handled
  // that by introducing a λ). This is the leaf counterpart to the
  // implicit insertion done at application heads.
  final (term, inferred) =
      expected is VPi && expected.icit == Icit.implicit
          ? (rawTerm, rawInferred)
          : _insertImplicits(state, rawTerm, rawInferred, expr.span);
  // Check mode accepts a subtype: `inferred ≤ expected` (cumulative on
  // universes), not strict equality, matching the kernel's `_Check`
  // fallback. Using strict conv here would reject e.g.
  // `val x: Type 1 = Type` (where `Type : Type 1`).
  final result = subtype(
    state.ctx.level,
    inferred,
    expected,
    dataDecls: state.ctx.dataDecls,
    metas: state.ctx.metas,
    topBindings: state.ctx.env.topBindings,
  );
  if (result is ConvMismatch) {
    if (_instanceUnappliedSelfTarget(state, expr) != null) {
      final scope = state.instanceScope!;
      scope.selfSpans.add(expr.span);
      scope.unappliedSelfSpans.add(expr.span);
      scope.usedCurrentInstance = true;
      return const TUnknown();
    }
    if (kind is SMatchKind && kind.motive?.kind is SLamKind) {
      throw MatchFamilyResultMismatch(
        inferred,
        expected,
        result,
        level: state.ctx.level,
        span: expr.span,
      );
    }
    throw TypeMismatch(inferred, expected, result, level: state.ctx.level);
  }
  return term;
}

/// Return the method name when [expr] is an unapplied bare or
/// current-class-qualified reference to the method being defined.
String? _instanceUnappliedSelfTarget(_ElabState state, SExpr expr) {
  final scope = state.instanceScope;
  if (scope == null) return null;
  final kind = expr.kind;
  if (kind is SIdentKind) {
    if (kind.name != scope.currentMethod) return null;
    if (state.lookupLocal(kind.name) != null) return null;
    return kind.name;
  }
  if (kind is SDotKind &&
      kind.name == scope.currentMethod &&
      _isCurrentClassQualifier(kind.qualifier, scope.className)) {
    final q = kind.qualifier.kind;
    if (q is SIdentKind && state.lookupLocal(q.name) != null) return null;
    return kind.name;
  }
  return null;
}

/// Elaborate a `calc` chain.
///
/// The chain's carrier `A` fixes the type of every endpoint, and it must be
/// a `Type` (`Eq` takes its carrier there). Each step's proof is checked
/// against `Eq A lhs rhs`. A step's left endpoint must convert with the
/// previous step's right endpoint, so the steps compose. The chain elaborates
/// to a right fold of transitivity, so a one-step chain is its own proof.
///
/// An endpoint written `_` is inferred. On a later step the left endpoint is
/// the previous step's right endpoint, so the step's left term is that
/// previous term. On the first step the left endpoint and on the last step
/// the right endpoint come from [goalLhs] and [goalRhs], which the check-mode
/// caller reads from an expected `Eq A lhs rhs`. A `_` on a non-final right
/// endpoint has no source and is rejected.
(Term, Value) _inferCalc(
  _ElabState state,
  List<SCalcStep> steps, {
  Value? goalLhs,
  Value? goalRhs,
  Value? goalCarrier,
}) {
  final level = state.ctx.level;
  final firstStep = steps.first;
  final Value carrier;
  final Term firstTerm;
  if (firstStep.lhs.kind is SCalcHoleKind) {
    if (goalLhs == null || goalCarrier == null) {
      throw CalcEndpointUnresolved(
        'the first endpoint `_` needs the goal type: the chain is used '
        'where its result is not a known equality',
        firstStep.lhs.span,
      );
    }
    carrier = goalCarrier;
    firstTerm = quote(level, goalLhs);
  } else {
    final (term, inferredCarrier) = _inferExpr(state, firstStep.lhs);
    carrier = inferredCarrier;
    firstTerm = term;
  }

  final carrierSort = infer(state.ctx, quote(level, carrier));
  if (carrierSort is! VType) {
    throw NotAType(carrierSort);
  }
  final eqLevel = carrierSort.level;

  Value eqOf(Value lhs, Value rhs) =>
      VData('Eq', [carrier, lhs, rhs], levels: [eqLevel]);

  final lhsValues = <Value>[eval(firstTerm, state.ctx.env)];
  final rhsValues = <Value>[];
  final proofs = <Term>[];
  for (var i = 0; i < steps.length; i++) {
    final step = steps[i];
    if (i > 0) {
      if (step.lhs.kind is SCalcHoleKind) {
        lhsValues.add(rhsValues[i - 1]);
      } else {
        final lhsTerm = _checkExpr(state, step.lhs, carrier);
        final lhsValue = eval(lhsTerm, state.ctx.env);
        final prev = rhsValues[i - 1];
        final c = conv(
          level,
          lhsValue,
          prev,
          dataDecls: state.ctx.dataDecls,
          metas: state.ctx.metas,
          topBindings: state.ctx.env.topBindings,
        );
        if (c is ConvMismatch) {
          throw TypeMismatch(
            lhsValue,
            prev,
            c,
            level: level,
            span: step.lhs.span,
          );
        }
        lhsValues.add(lhsValue);
      }
    }
    final Term rhsTerm;
    if (step.rhs.kind is SCalcHoleKind) {
      if (i != steps.length - 1) {
        throw CalcEndpointUnresolved(
          'a non-final step cannot end in `_`: only the last endpoint can '
          'be read from the goal',
          step.rhs.span,
        );
      }
      if (goalRhs == null) {
        throw CalcEndpointUnresolved(
          'the last endpoint `_` needs the goal type: the chain is used '
          'where its result is not a known equality',
          step.rhs.span,
        );
      }
      rhsTerm = quote(level, goalRhs);
    } else {
      rhsTerm = _checkExpr(state, step.rhs, carrier);
    }
    final rhsValue = eval(rhsTerm, state.ctx.env);
    final proof = _checkExpr(state, step.proof, eqOf(lhsValues[i], rhsValue));
    rhsValues.add(rhsValue);
    proofs.add(proof);
  }

  final last = rhsValues.last;
  var chain = proofs.last;
  for (var i = steps.length - 2; i >= 0; i--) {
    chain = _chainTrans(
      state,
      level,
      eqLevel,
      carrier,
      lhsValues[i],
      rhsValues[i],
      last,
      proofs[i],
      chain,
    );
  }
  return (chain, eqOf(lhsValues.first, last));
}

/// Compose two equalities into one.
///
/// When a top-level `transE` with the transitivity type is in scope, the
/// chain uses it. The library lemma is a definition, so its declared type
/// keeps the kernel from re-inferring the recursor motive at every use
/// site. Without it, the chain falls back to the inlined [Eq.rec]
/// transitivity. Both terms inhabit `Eq A x z`.
Term _chainTrans(
  _ElabState state,
  int level,
  Level eqLevel,
  Value carrier,
  Value x,
  Value y,
  Value z,
  Term p,
  Term q,
) {
  final entry = state.ctx.env.lookupTop('transE');
  if (entry != null && _isTransitivityType(entry.type)) {
    Term term = TTop(
      'transE',
      levels: entry.levelParamCount == 0 ? const <Level>[] : [eqLevel],
    );
    for (final arg in [
      quote(level, carrier),
      quote(level, x),
      quote(level, y),
      quote(level, z),
      p,
      q,
    ]) {
      term = TApp(term, arg);
    }
    return term;
  }
  return _eqTrans(level, eqLevel, carrier, x, y, z, eval(p, state.ctx.env), q);
}

/// Whether [type] is shaped like the six-argument transitivity type.
///
/// The check walks the Pi chain, instantiating each binder with a fresh
/// neutral, and accepts a final `Eq`. It rejects a definition whose shape
/// is not six explicit Pis ending in an `Eq`, so an unrelated `transE` is
/// not used. The exact domain shapes are left to the kernel check.
bool _isTransitivityType(Value type) {
  var cur = type;
  const base = 100000;
  for (var i = 0; i < 6; i++) {
    if (cur is! VPi || cur.icit != Icit.explicit) return false;
    cur = eval(
      cur.codomain.body,
      cur.codomain.env.extend(VNeutral(NVar(base + i))),
    );
  }
  return cur is VData &&
      cur.name == 'Eq' &&
      cur.args.length == 3 &&
      cur.levels.length == 1;
}

/// Check a `calc` chain against an expected type.
///
/// When [expected] is an `Eq`, its carrier and endpoints are the goal that a
/// leading or trailing `_` reads. The elaborated chain is then compared with
/// [expected] as subtype, so an explicit endpoint that differs from the goal
/// is still rejected with a type mismatch.
Term _checkCalc(_ElabState state, SCalcKind kind, Value expected) {
  final expectedV = forceHeadMeta(state.ctx, expected);
  Value? goalLhs;
  Value? goalRhs;
  Value? goalCarrier;
  if (expectedV is VData &&
      expectedV.name == 'Eq' &&
      expectedV.args.length == 3 &&
      expectedV.levels.length == 1) {
    goalCarrier = expectedV.args[0];
    goalLhs = expectedV.args[1];
    goalRhs = expectedV.args[2];
  }
  final (term, inferred) = _inferCalc(
    state,
    kind.steps,
    goalLhs: goalLhs,
    goalRhs: goalRhs,
    goalCarrier: goalCarrier,
  );
  final result = subtype(
    state.ctx.level,
    inferred,
    expected,
    dataDecls: state.ctx.dataDecls,
    metas: state.ctx.metas,
    topBindings: state.ctx.env.topBindings,
  );
  if (result is ConvMismatch) {
    throw TypeMismatch(
      inferred,
      expected,
      result,
      level: state.ctx.level,
      span: kind.steps.first.lhs.span,
    );
  }
  return term;
}

/// The transitivity proof for two equalities.
///
/// From `p : Eq A x y` and `q : Eq A y z`, build
/// `{ val r: Eq A y z = q; val t: Eq A y z -> Eq A x z =
/// Eq.rec A (λ a b e. Eq A b z -> Eq A a z) x y (λ w r. r) p; t r }`,
/// which inhabits `Eq A x z`. The method's type, `Eq A w z -> Eq A w z`,
/// is the motive at `refl w` because the motive ignores the proof.
///
/// The two let bindings are deliberate. The recursor's result is a
/// function (`Eq A y z -> Eq A x z`), and inferring an application of it
/// directly can leave the kernel with a delayed value in the function
/// position, which it reports as not a function. Binding `q` and the
/// recursor's result to explicitly typed let variables makes the final
/// application a use of a variable whose type is the written Pi. The
/// recursor and [p] are quoted at [level] + 1 because the recursor sits
/// under the binding of `q`.
Term _eqTrans(
  int level,
  Level eqLevel,
  Value carrier,
  Value x,
  Value y,
  Value z,
  Value p,
  Term q,
) {
  final inner = level + 1;
  final aVar = VNeutral(NVar(inner));
  final bVar = VNeutral(NVar(inner + 1));
  final eqAB = VData('Eq', [carrier, aVar, bVar], levels: [eqLevel]);
  final motive = TLam(
    quote(inner, carrier),
    TLam(
      quote(inner + 1, carrier),
      TLam(
        quote(inner + 2, eqAB),
        TPi(
          quote(inner + 3, VData('Eq', [carrier, bVar, z], levels: [eqLevel])),
          quote(inner + 4, VData('Eq', [carrier, aVar, z], levels: [eqLevel])),
        ),
      ),
    ),
  );
  final method = TLam(
    quote(inner, carrier),
    TLam(
      quote(
        inner + 1,
        VData('Eq', [carrier, VNeutral(NVar(inner)), z], levels: [eqLevel]),
      ),
      const TBound(0),
    ),
  );
  Term rec = TRec('Eq', levels: [eqLevel]);
  for (final arg in [
    quote(inner, carrier),
    motive,
    quote(inner, x),
    quote(inner, y),
    method,
    quote(inner, p),
  ]) {
    rec = TApp(rec, arg);
  }
  final eqYZ = VData('Eq', [carrier, y, z], levels: [eqLevel]);
  final eqXZ = VData('Eq', [carrier, x, z], levels: [eqLevel]);
  final transType = TPi(quote(inner, eqYZ), quote(inner + 1, eqXZ));
  final apply = TLet(
    transType,
    rec,
    const TApp(TBound(0), TBound(1)),
    name: '_trans',
  );
  return TLet(quote(level, eqYZ), q, apply, name: '_q');
}

/// If [expr] is a constructor-headed application, return its data
/// declaration, constructor declaration, and explicit argument
/// expressions in application order.
///
/// Follows the left-deep `.fn` spine only; arguments are returned as
/// written. Returns null for a non-constructor head, a locally shadowed
/// name, or a data-type identifier.
(DataDecl, CtorDecl, SExpr, List<SExpr>)? _constructorApplication(
  _ElabState state,
  SExpr expr,
) {
  final args = <SExpr>[];
  var cur = expr;
  while (cur.kind is SAppKind) {
    final k = cur.kind as SAppKind;
    args.add(k.arg);
    cur = k.fn;
  }
  final kind = cur.kind;
  if (kind is! SIdentKind) return null;
  final name = kind.name;
  if (state.lookupLocal(name) != null) return null;
  if (state.topEnv.lookupData(name) != null) return null;
  for (final d in state.topEnv.dataDecls) {
    for (final c in d.ctors) {
      if (c.name == name) {
        return (d, c, cur, args.reversed.toList());
      }
    }
  }
  return null;
}

/// Resolve [name] to a constructor declaration when no local binder or
/// data-type name shadows it. Mirrors the head resolution in
/// [_constructorApplication].
(DataDecl, CtorDecl)? _constructorRef(_ElabState state, String name) {
  if (state.lookupLocal(name) != null) return null;
  if (state.topEnv.lookupData(name) != null) return null;
  for (final d in state.topEnv.dataDecls) {
    for (final c in d.ctors) {
      if (c.name == name) return (d, c);
    }
  }
  return null;
}

/// Return the declarations when [term] is a constructor spine shorter
/// than the constructor's declared arity, else null. An incomplete
/// spine cannot be a first-class function value: the elaborator folds
/// constructor arguments into [TConstr.args] and the kernel rejects a
/// short spine.
(DataDecl, CtorDecl)? _incompleteConstructor(_ElabState state, TConstr term) {
  for (final d in state.topEnv.dataDecls) {
    if (d.name != term.dataName) continue;
    for (final c in d.ctors) {
      if (c.name != term.ctorName) continue;
      final expected = d.params.length + c.args.length;
      return term.args.length < expected ? (d, c) : null;
    }
    return null;
  }
  return null;
}

/// True when [v] may contain an unsolved metavariable. Conservative:
/// shapes whose contents are not inspected (closures, stuck matches)
/// report true so pre-solving from a parameter skips them rather than
/// committing an intersection or meta-to-meta solution.
bool _containsUnsolvedMeta(
  Value v,
  MetaContext metas,
  Map<String, TopBindingEntry>? topBindings,
) {
  final forced = forceMetaHead(v, metas, topBindings);
  switch (forced) {
    case VType():
    case VProp():
    case VSProp():
      return false;
    case VData(:final args):
    case VConstr(:final args):
      return args.any((arg) => _containsUnsolvedMeta(arg, metas, topBindings));
    case VNeutral(:final neutral):
      var n = neutral;
      while (n is NApp) {
        if (_containsUnsolvedMeta(n.arg, metas, topBindings)) return true;
        n = n.fn;
      }
      return switch (n) {
        NVar() || NTop() => false,
        _ => true,
      };
    default:
      return true;
  }
}

/// Return [headV] as a [VPi], resolving an opaque placeholder's
/// `VNeutral(NTop(name))` through `topBindings`.
VPi? _asHeadPi(_ElabState state, Value headV) {
  if (headV is VPi) return headV;
  if (headV is VNeutral && headV.neutral is NTop) {
    final name = (headV.neutral as NTop).name;
    final type = state.ctx.env.lookupTop(name)?.type;
    if (type is VPi) return type;
  }
  return null;
}

/// Solve a constructor application's data parameters from [expected]
/// and return the instantiated head term and type, or null when there
/// are no metas or the parameter prefix does not match.
({TConstr headT, Value headV})? _solveCtorHead(
  _ElabState state,
  DataDecl dataDecl,
  CtorDecl ctorDecl,
  SExpr head,
  VData expected,
) {
  final metas = state.ctx.metas;
  if (metas == null) return null;
  final ctorLevels = _referenceLevels(
    state,
    ctorDecl.name,
    dataDecl.levelParams,
    null,
    head.span,
  );
  final bareT = TConstr(
    dataDecl.name,
    ctorDecl.name,
    const <Term>[],
    levels: ctorLevels,
  );
  final sigV = eval(
    substituteLevelParams(ctorSignatureTerm(dataDecl, ctorDecl), ctorLevels),
    state.ctx.env,
  );
  final (headT, headV) = _insertImplicits(state, bareT, sigV, head.span);
  if (headT is! TConstr) return null;
  if (headT.args.length != dataDecl.params.length) return null;

  // Solve each data parameter from the expected type's parameter
  // prefix. The constructor's result starts with exactly these
  // parameters; indices follow and are checked after the arguments.
  // A mismatch means this constructor cannot have the expected type,
  // so fall back rather than commit to a diagnostic here.
  for (var i = 0; i < dataDecl.params.length; i++) {
    final actual = eval(headT.args[i], state.ctx.env);
    final r = subtype(
      state.ctx.level,
      actual,
      expected.args[i],
      dataDecls: state.ctx.dataDecls,
      metas: metas,
      topBindings: state.ctx.env.topBindings,
    );
    if (r is ConvMismatch) return null;
  }

  // The parameters are solved, so this path is committed. Record the
  // constructor reference for the LSP, matching the infer path's
  // SIdentKind case.
  final definition = _generatedCtorDefinition(state, dataDecl, ctorDecl);
  _recordSemInfo(
    state,
    head.span,
    ctorDecl.name,
    SemInfoKind.constructor,
    sigV,
    ctorDecl.span,
    definitionName: definition.name,
    definitionSpan: definition.span,
    definitionFile: definition.file,
  );
  return (headT: headT, headV: headV);
}

/// Check a constructor application against [expected], solving the
/// data parameters from [expected] before checking the explicit
/// arguments.
///
/// Returns null when parameter unification fails, so the caller can
/// fall back to the existing infer-then-conv path and preserve its
/// diagnostics. Argument checking and the final result check throw
/// [TypeMismatch] on a genuine error.
Term? _checkCtorApp(
  _ElabState state,
  DataDecl dataDecl,
  CtorDecl ctorDecl,
  SExpr head,
  List<SExpr> args,
  VData expected,
) {
  final metas = state.ctx.metas;
  if (metas == null) return null;
  final solved = _solveCtorHead(state, dataDecl, ctorDecl, head, expected);
  if (solved == null) return null;
  final headT = solved.headT;
  final headV = solved.headV;

  // Check the explicit arguments in order against the instantiated
  // Pi domains, advancing the codomain after each one.
  var curT = headT;
  var curV = headV;
  for (final argExpr in args) {
    if (curV is! VPi) return null;
    final argT = _checkExpr(state, argExpr, curV.domain);
    curT = TConstr(dataDecl.name, ctorDecl.name, [
      ...curT.args,
      argT,
    ], levels: curT.levels);
    curV = _evalPiCodomain(state, curV, eval(argT, state.ctx.env));
  }

  // The constructor's result indices are determined by the checked
  // arguments. Compare the whole result with the expected type, which
  // also catches an index mismatch with the same diagnostic the
  // infer-then-conv path would produce.
  final result = subtype(
    state.ctx.level,
    curV,
    expected,
    dataDecls: state.ctx.dataDecls,
    metas: metas,
    topBindings: state.ctx.env.topBindings,
  );
  if (result is ConvMismatch) {
    throw TypeMismatch(curV, expected, result, level: state.ctx.level);
  }
  return curT;
}

/// Evaluate a Pi codomain applied to [argV], falling back to the
/// elaborator's current environment when the closure's captured depth
/// differs. Mirrors the application path in `_inferExprInner`.
Value _evalPiCodomain(_ElabState state, VPi pi, Value argV) {
  try {
    return eval(pi.codomain.body, pi.codomain.env.extend(argV));
  } on StateError {
    final stripped = _stripBodyIsNormal(pi) as VPi;
    return eval(stripped.codomain.body, state.ctx.env.extend(argV));
  }
}

/// Build the Term-level telescope-Pi signature of an inductive-type
/// head: `(params) -> (indices) -> sort`.
///
/// Each telescope entry's [type] is closed under the preceding
/// entries (registry invariant); the result is closed under params
/// and indices. Eval under any env: the Pi chain shadows outer
/// bindings at these indices, so local bindings in a caller's env
/// don't leak into the signature's scope, and `env.topBindings`
/// threads through so `TTop` references in telescope types resolve.
Term _dataSignatureTerm(DataDecl d) {
  Term result = d.sort;
  for (var i = d.indices.length - 1; i >= 0; i--) {
    final e = d.indices[i];
    result = TPi(e.type, result, name: e.name);
  }
  for (var i = d.params.length - 1; i >= 0; i--) {
    final e = d.params[i];
    result = TPi(e.type, result, name: e.name);
  }
  return result;
}

/// Build the Term-level telescope-Pi signature of a constructor:
/// `(params) -> (args) -> TData(dataName, <paramRefs> ++ resultIndices)`.
///
/// [CtorDecl.resultIndices] stores ONLY the index-arity portion
/// (constructed as `ccData.args.sublist(params.length)` in
/// `_elabDataCtors`), so we must prepend `TBound`-refs to the
/// surrounding params. At the innermost point of the built Pi
/// chain, param `i` sits at de Bruijn index
/// `args.length + (params.length - 1 - i)`, i.e. `args.length` for
/// `params[p-1]` and `args.length + p - 1` for `params[0]`.
Term ctorSignatureTerm(DataDecl d, CtorDecl c) {
  final paramCount = d.params.length;
  final argCount = c.args.length;
  final resultArgs = <Term>[
    for (var i = 0; i < paramCount; i++)
      TBound(argCount + (paramCount - 1 - i)),
    ...c.resultIndices,
  ];
  Term result = TData(
    d.name,
    resultArgs,
    levels: [for (var i = 0; i < d.levelParams.length; i++) LVar(i)],
  );
  for (var i = argCount - 1; i >= 0; i--) {
    final e = c.args[i];
    result = TPi(e.type, result, name: e.name);
  }
  // The data type's parameters are IMPLICIT on a constructor: they are
  // inferred at the use site from the expected type, so `cons x xs` and
  // `nil` are written without spelling out the element type (the data
  // type itself keeps them explicit, see `_dataSignatureTerm`, so
  // `List[Nat]` as a type expression still takes its argument). The
  // inserted-implicit machinery fills the corresponding `TConstr` arg
  // slots with metavariables that pattern unification then solves.
  for (var i = paramCount - 1; i >= 0; i--) {
    final e = d.params[i];
    result = TPi(e.type, result, name: e.name, icit: Icit.implicit);
  }
  return result;
}

/// Peel leading implicit Pi's from [fV] by allocating fresh metas,
/// appending them to [fT] (folded into TData/TConstr args lists;
/// wrapped in TApp otherwise), and opening the codomain closure with
/// the meta's neutral value (the elaboration-zoo insertion technique).
///
/// No-op when `state.ctx.metas` is null (paths without a meta context).
/// When present, every implicit Pi in the head's type consumes one
/// fresh meta.
///
/// Pattern unification scope. The inserted meta is NOT a bare
/// `TMeta(id)`: it is applied to all outer bound variables visible
/// at [state] (the inserted-meta shape used by elaboration-zoo), so
/// the pattern-unification solve can produce a λ-abstracted solution
/// that's well-typed under the meta's allocation context. Without
/// this, a nullary meta has an empty allowed-scope and can only solve
/// to closed terms, so recursive implicit functions
/// (`dup{A}(xs) = match xs { ... dup rest }`) fail because the
/// solution `?0 := A` isn't closed.
///
/// The "fold into args vs wrap in TApp" discipline mirrors the SApp
/// arm's result-term construction: TData/TConstr heads carry args
/// lists because the kernel's `_Apply` rejects them as non-function
/// values; wrapping them in TApp would produce an ill-typed term.
/// In practice data types and constructors today declare their
/// params explicitly (no `{A}` on `data`), so the TData/TConstr
/// branches are forward-compat substrate, not hit by current
/// programs.
(Term, Value) _insertImplicits(
  _ElabState state,
  Term fT,
  Value fV,
  DoxaSpan span,
) {
  final metas = state.ctx.metas;
  if (metas == null) return (fT, fV);
  var curT = fT;
  var curV = fV;
  // An unknown head type exposes no Pi structure to peel. Inserting a
  // meta here would invent a type the real context cannot justify, so
  // the application keeps its arguments as written and its result type
  // stays [VUnknown]; the kernel then rejects any check that needs the
  // missing type instead of accepting a guessed one.
  if (curV is VUnknown) return (fT, fV);
  while (curV is VPi && curV.icit == Icit.implicit) {
    final pi = curV;
    final domain = pi.domain;
    if (domain is VUnknown) {
      // No instance resolution and no meta allocation against an unknown
      // domain: stop peeling and let the consumer report the unknown.
      break;
    }
    if (domain is VData &&
        state.topEnv.classRegistry.containsKey(domain.name)) {
      final className = domain.name;
      final classInfo = state.topEnv.classRegistry[className]!;
      // A class-constrained parameter in scope is the dictionary to use.
      // This is checked before the global table so `[A: Eqb]` resolves
      // to its own implicit dictionary even when a concrete instance
      // exists for the type that the local parameter later stands for.
      final (head, args) = _termAppSpine(curT);
      String? projectionMethod;
      if (head is TTop) {
        final dot = head.name.indexOf('.');
        if (dot > 0 && head.name.substring(0, dot) == className) {
          final methodName = head.name.substring(dot + 1);
          if (state.instanceScope?.className == className &&
              state.instanceScope!.methodIndex.containsKey(methodName)) {
            projectionMethod = methodName;
          }
        }
      }
      DoxaSpan? qualifiedLaterSpan;
      if (projectionMethod != null && state.instanceScope != null) {
        final scope = state.instanceScope!;
        final methodIndex = scope.methodIndex[projectionMethod]!;
        if (methodIndex > scope.currentIndex) {
          qualifiedLaterSpan = scope.popQualifiedLaterSpan(projectionMethod);
        }
      }
      final localIndex = _localDictionaryIndex(state, className, domain);
      final Term dictionary;
      if (localIndex != null) {
        dictionary = TBound(localIndex);
      } else {
        final target = VData(domain.name, [
          for (final arg in domain.args) _forceInstanceArg(state, arg),
        ], levels: domain.levels);
        ({Term term, Value type})? direct;
        if (projectionMethod != null &&
            state.instanceScope != null &&
            _currentInstanceMatchesGoal(state, target)) {
          final selected = _selectCurrentInstanceMethod(
            state,
            projectionMethod,
            qualifiedLaterSpan ?? span,
          );
          final typeArgCount = classInfo.typeParams.length;
          if (selected != null && args.length >= typeArgCount) {
            var t = selected.term;
            var v = selected.type;
            for (final arg in args.skip(typeArgCount)) {
              t = TApp(t, arg);
              if (v is VPi) {
                v = _evalPiCodomain(state, v, eval(arg, state.ctx.env));
              } else {
                v = const VUnknown();
              }
            }
            direct = (term: t, type: v);
          }
        }
        if (direct != null) {
          curT = direct.term;
          curV = direct.type;
          continue;
        }
        if (target.args.any(
          (arg) => _containsUnsolvedMetaPrecise(state, arg),
        )) {
          final (placeholderId, placeholderTerm, _) = _freshImplicitMeta(
            state,
            domain,
            span,
            typeclassPlaceholder: true,
          );
          _recordDeferredTypeclassObligation(
            state,
            className: className,
            target: target,
            placeholderMetaId: placeholderId,
            span: span,
          );
          dictionary = placeholderTerm;
        } else {
          final found = _searchInstance(
            state,
            classInfo,
            target,
            _InstanceSearchContext.fresh(
              state.topEnv.importState.instanceSearchBackstop,
            ),
            span,
          );
          if (found == null) {
            throw NoInstanceFound(
              className,
              _renderInstanceGoal(state, target),
              span,
            );
          }
          dictionary = found;
        }
      }
      final (appliedT, appliedV) = _consumeImplicit(
        state,
        curT,
        pi,
        dictionary,
      );
      curT = appliedT;
      curV = appliedV;
      continue;
    }

    // Allocate a fresh term-meta. To allow the solution to reference
    // outer bound variables, the meta's STORED TYPE is the domain
    // closed over the current Ctx's binders. The meta at the use site
    // is then APPLIED to each outer bound variable (the inserted-meta
    // shape), making the solution a function that opens back to
    // the value at the use site. Without this, a bare meta can
    // only solve to closed terms and implicit inference fails for
    // any function whose solution references a surrounding binder.
    final (_, insertedMetaTerm, metaValue) = _freshImplicitMeta(
      state,
      pi.domain,
      span,
    );
    curT = switch (curT) {
      TData(:final name, :final args, :final levels) =>
        TData(name, [...args, insertedMetaTerm], levels: levels) as Term,
      TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
        TConstr(dataName, ctorName, [
          ...args,
          insertedMetaTerm,
        ], levels: levels),
      _ => TApp(curT, insertedMetaTerm),
    };
    // Open the codomain with the meta's value; the resulting Value
    // is fV with the implicit binder consumed.
    curV = eval(pi.codomain.body, pi.codomain.env.extend(metaValue));
  }
  return (curT, curV);
}

/// Allocate one fresh implicit-argument meta for [domain] and return its
/// use-site term and value.
///
/// The meta's stored type is [domain] closed over the current context, and
/// its use-site term applies the meta to every outer bound variable. The
/// value the unifier sees applies the meta to each binder's meta-neutral,
/// not its value: a let binder's value is its bound expression (or an
/// alias of an outer variable), which gives a constant or repeated spine
/// that pattern unification cannot solve.
(int, Term, Value) _freshImplicitMeta(
  _ElabState state,
  Value domain,
  DoxaSpan span, {
  bool typeclassPlaceholder = false,
}) {
  final metas = state.ctx.metas!;
  final closedType = closeValueOverCtx(domain, state.ctx);
  final metaId = metas.freshTermMeta(
    closedType,
    state.ctx,
    span: span,
    typeclassPlaceholder: typeclassPlaceholder,
  );
  Term term = TMeta(metaId);
  for (var k = state.ctx.level - 1; k >= 0; k--) {
    term = TApp(term, TBound(k));
  }
  return (metaId, term, eval(term, state.ctx.metaEnv));
}

/// Collect every metavariable id mentioned by [term], in no particular order.
Set<int> _collectTermMetaIds(Term term) {
  final ids = <int>{};
  final stack = <Term>[term];
  while (stack.isNotEmpty) {
    final cur = stack.removeLast();
    switch (cur) {
      case TMeta(:final id):
        ids.add(id);
      case TType() ||
          TUnknown() ||
          TProp() ||
          TSProp() ||
          TBound() ||
          TFree() ||
          TTop() ||
          TRec() ||
          TMutualRec():
        break;
      case TApp(:final fn, :final arg):
        stack.add(fn);
        stack.add(arg);
      case TLam(:final domain, :final body):
        stack.add(domain);
        stack.add(body);
      case TPi(:final domain, :final codomain):
        stack.add(domain);
        stack.add(codomain);
      case TLet(:final domain, :final bound, :final body):
        stack.add(domain);
        stack.add(bound);
        stack.add(body);
      case TData(:final args):
        stack.addAll(args);
      case TConstr(:final args):
        stack.addAll(args);
      case TMatch(:final scrutinee, :final motive, :final cases):
        stack.add(scrutinee);
        if (motive != null) stack.add(motive);
        for (final c in cases) {
          stack.add(c.body);
        }
      case TQuot(:final carrier, :final relation):
        stack.add(carrier);
        stack.add(relation);
      case TQuotMk(:final arg):
        stack.add(arg);
      case TQuotLift(:final fn, :final proof):
        stack.add(fn);
        stack.add(proof);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        stack.add(lhs);
        stack.add(rhs);
        stack.add(proof);
      case TQuotInd(:final motive, :final proof):
        stack.add(motive);
        stack.add(proof);
      case TProj(:final expr):
        stack.add(expr);
    }
  }
  return ids;
}

/// Materialize a deferred typeclass goal with solved metavariables visible.
///
/// A snapshot restore can truncate the metavariables a recorded goal names
/// (for example after a failed tactic alternative). Such ids are treated as
/// unsolved and the original goal term is returned for diagnostics.
Term _materializeDeferredGoal(
  DeferredTypeclassObligation constraint,
  MetaContext metas,
) {
  final ids = _collectTermMetaIds(constraint.goalTerm);
  if (ids.any((id) => id < 0 || id >= metas.length)) {
    return constraint.goalTerm;
  }
  return inlineSolvedMetas(
    constraint.goalTerm,
    metas,
    outerDepth: constraint.level,
  );
}

/// Render a materialized deferred class goal for diagnostics.
String _renderDeferredGoalTerm(
  DeferredTypeclassObligation constraint,
  Term materialized,
) {
  final outerNames = constraint.localNames.reversed.toList();
  final Term target;
  if (materialized is TData &&
      materialized.name == constraint.className &&
      materialized.args.length == 1) {
    target = materialized.args.single;
  } else {
    target = materialized;
  }
  try {
    return prettyTerm(
      target,
      outerDepth: constraint.level,
      outerNames: outerNames,
    );
  } catch (_) {
    return '_';
  }
}

/// Mark the metas named by [goalTerm] and their solved solution chains so
/// identity-spine applications nested inside a solved meta's solution
/// collapse when the declaration is inlined.
void _markNestedTypeclassMetaSolutions(MetaContext metas, Term goalTerm) {
  final visited = <int>{};
  void visit(int id) {
    if (id < 0 || id >= metas.length) return;
    if (!visited.add(id)) return;
    final entry = metas.lookup(id);
    if (entry is! TermMetaSolved) return;
    entry.collapseNestedMetaSpines = true;
    for (final ref in _collectTermMetaIds(entry.solution)) {
      visit(ref);
    }
  }

  for (final id in _collectTermMetaIds(goalTerm)) {
    visit(id);
  }
}

/// Record a deferred typeclass obligation whose class goal still contains
/// unsolved term metavariables.
DeferredTypeclassObligation _recordDeferredTypeclassObligation(
  _ElabState state, {
  required String className,
  required VData target,
  required int placeholderMetaId,
  required DoxaSpan span,
}) {
  final metas = state.ctx.metas!;
  final level = state.ctx.level;
  final localCtx = installMetaContext(state.ctx, metas);
  final goalTerm = quoteWithMetas(level, target, metas);
  final materialized = inlineSolvedMetas(goalTerm, metas, outerDepth: level);
  final unsolved = _collectTermMetaIds(materialized).toList()..sort();
  final constraint = DeferredTypeclassObligation(
    id: metas.allocateConstraintId(),
    origin: span,
    unsolvedMetaIds: unsolved,
    className: className,
    goalTerm: goalTerm,
    level: level,
    localCtx: localCtx,
    placeholderMetaId: placeholderMetaId,
    localNames: _localScopeNames(state.names),
    recursiveBlockMembers: state.recursiveBlockMembers,
    recursiveOwner: state.recursiveOwner,
  );
  final topEnv = state.topEnv;
  constraint.retry =
      () => _retryDeferredTypeclassObligation(constraint, metas, topEnv);
  metas.addConstraint(constraint);
  return constraint;
}

/// Retry one deferred typeclass obligation when metavariables change.
ConstraintRetryOutcome _retryDeferredTypeclassObligation(
  DeferredTypeclassObligation constraint,
  MetaContext metas,
  TopEnv topEnv,
) {
  if (metas.isSolved(constraint.placeholderMetaId)) {
    constraint.failure = null;
    return ConstraintRetryOutcome.solved;
  }
  final materialized = _materializeDeferredGoal(constraint, metas);
  if (_collectTermMetaIds(materialized).isNotEmpty) {
    return ConstraintRetryOutcome.pending;
  }
  _markNestedTypeclassMetaSolutions(metas, constraint.goalTerm);
  final localCtx = installMetaContext(constraint.localCtx, metas);
  final state = _ElabState(
    topEnv,
    localCtx,
    _scopeOfNames(constraint.localNames),
    recursiveBlockMembers: constraint.recursiveBlockMembers,
    recursiveOwner: constraint.recursiveOwner,
  );
  final goalValue = eval(materialized, localCtx.env);
  final origin = constraint.origin ?? DoxaSpan.synthetic;
  final info = topEnv.classRegistry[constraint.className];
  if (goalValue is! VData || info == null) {
    constraint.failure = NoInstanceFound(
      constraint.className,
      _renderDeferredGoalTerm(constraint, materialized),
      origin,
    );
    return ConstraintRetryOutcome.failed;
  }
  try {
    final localIndex = _localDictionaryIndex(
      state,
      constraint.className,
      goalValue,
    );
    final Term? found;
    if (localIndex != null) {
      found = TBound(localIndex);
    } else {
      found = _searchInstance(
        state,
        info,
        goalValue,
        _InstanceSearchContext.fresh(topEnv.importState.instanceSearchBackstop),
        origin,
      );
    }
    if (found == null) {
      constraint.failure = NoInstanceFound(
        constraint.className,
        _renderInstanceGoal(state, goalValue),
        origin,
      );
      return ConstraintRetryOutcome.failed;
    }
    metas.solve(
      constraint.placeholderMetaId,
      closeTermOverCtx(found, localCtx),
    );
    constraint.failure = null;
    return ConstraintRetryOutcome.solved;
  } on ElabError catch (error) {
    constraint.failure = error;
    return ConstraintRetryOutcome.failed;
  }
}

/// The first unresolved deferred typeclass obligation by allocation id.
DeferredTypeclassObligation? _firstUnresolvedTypeclassConstraint(
  MetaContext metas, {
  int minId = 0,
}) {
  final unresolved =
      metas.constraints
          .whereType<DeferredTypeclassObligation>()
          .where(
            (c) => c.id >= minId && c.state != PostponedConstraintState.solved,
          )
          .toList()
        ..sort((a, b) => a.id.compareTo(b.id));
  return unresolved.isEmpty ? null : unresolved.first;
}

/// Apply one implicit argument [arg] to [t], advancing the head type from
/// [pi] to its codomain. Data-type and constructor heads keep their
/// argument spine (the kernel rejects an applied [TApp] there).
(Term, Value) _consumeImplicit(_ElabState state, Term t, VPi pi, Term arg) {
  final argV = eval(arg, state.ctx.env);
  final newT = switch (t) {
    TData(:final name, :final args, :final levels) =>
      TData(name, [...args, arg], levels: levels) as Term,
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [...args, arg], levels: levels),
    _ => TApp(t, arg),
  };
  final newV = eval(pi.codomain.body, pi.codomain.env.extend(argV));
  return (newT, newV);
}

/// The de Bruijn index of an in-scope dictionary whose type converts with
/// [domain], or null when no local binder supplies one.
///
/// Candidates are inspected innermost-first. A candidate that does not
/// convert must leave the meta context as it found it, hence the
/// snapshot/restore around each comparison.
int? _localDictionaryIndex(_ElabState state, String className, VData domain) {
  final metas = state.ctx.metas;
  for (var i = 0; i < state.ctx.level; i++) {
    final binderType = state.ctx.lookupType(i);
    if (binderType is! VData || binderType.name != className) continue;
    final snapshot = metas?.snapshot();
    final result = subtype(
      state.ctx.level,
      binderType,
      domain,
      dataDecls: state.ctx.dataDecls,
      metas: metas,
      topBindings: state.ctx.env.topBindings,
    );
    if (result is! ConvMismatch) return i;
    if (snapshot != null) metas!.restore(snapshot);
  }
  return null;
}

/// Shift every free bound variable in [term] by [amount] at the current
/// binder depth.
///
/// Used when an earlier instance method's field term (elaborated at the
/// instance binder depth) is embedded in a method body that has additional
/// binders in scope.
Term _shiftFreeBound(Term term, int amount) {
  if (amount == 0) return term;
  Term walk(Term t, int depth) => switch (t) {
    TType() ||
    TUnknown() ||
    TProp() ||
    TSProp() ||
    TFree() ||
    TMeta() ||
    TTop() ||
    TRec() ||
    TMutualRec() => t,
    TBound(:final index) =>
      index >= depth ? TBound(index + amount) : TBound(index),
    TApp(:final fn, :final arg) => TApp(walk(fn, depth), walk(arg, depth)),
    TLam(:final domain, :final body, name: final n, :final icit) => TLam(
      walk(domain, depth),
      walk(body, depth + 1),
      name: n,
      icit: icit,
    ),
    TPi(:final domain, :final codomain, name: final n, :final icit) => TPi(
      walk(domain, depth),
      walk(codomain, depth + 1),
      name: n,
      icit: icit,
    ),
    TLet(
      :final domain,
      :final bound,
      :final body,
      name: final n,
      :final isRec,
      :final recDecreasingArg,
      :final recArity,
    ) =>
      TLet(
        walk(domain, depth),
        walk(bound, depth),
        walk(body, depth + 1),
        name: n,
        isRec: isRec,
        recDecreasingArg: recDecreasingArg,
        recArity: recArity,
      ),
    TData(name: final dn, :final args, :final levels) => TData(dn, [
      for (final a in args) walk(a, depth),
    ], levels: levels),
    TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
      TConstr(dataName, ctorName, [
        for (final a in args) walk(a, depth),
      ], levels: levels),
    TProj(:final expr, :final fieldName) => TProj(walk(expr, depth), fieldName),
    TMatch(:final scrutinee, :final motive, :final cases) => TMatch(
      walk(scrutinee, depth),
      motive == null ? null : walk(motive, depth),
      [
        for (final c in cases)
          TMatchCase(
            c.ctorName,
            c.nBinders,
            walk(c.body, depth + c.nBinders),
            c.binderNames,
            span: c.span,
          ),
      ],
    ),
    TQuot(:final carrier, :final relation, :final sort) => TQuot(
      walk(carrier, depth),
      walk(relation, depth),
      sort,
    ),
    TQuotMk(:final arg, :final sort) => TQuotMk(walk(arg, depth), sort),
    TQuotLift(:final fn, :final proof) => TQuotLift(
      walk(fn, depth),
      walk(proof, depth),
    ),
    TQuotSound(:final lhs, :final rhs, :final proof) => TQuotSound(
      walk(lhs, depth),
      walk(rhs, depth),
      walk(proof, depth),
    ),
    TQuotInd(:final motive, :final proof) => TQuotInd(
      walk(motive, depth),
      walk(proof, depth),
    ),
  };
  return walk(term, 0);
}

/// Build the application of helper [helperName] to the [count] leading
/// instance binders at context depth [level].
Term _helperApplicationTerm(
  String helperName,
  int level,
  int count, {
  List<Level> levels = const <Level>[],
}) {
  Term result = TTop(helperName, levels: levels);
  for (var i = 0; i < count; i++) {
    result = TApp(result, TBound(level - 1 - i));
  }
  return result;
}

/// Split a term's `TApp` spine into its head and arguments in source order.
(Term, List<Term>) _termAppSpine(Term term) {
  final args = <Term>[];
  var cursor = term;
  while (cursor is TApp) {
    args.add(cursor.arg);
    cursor = cursor.fn;
  }
  return (cursor, args.reversed.toList());
}

/// The classes in the superclass graph of [className] that declare
/// [methodName], nearest first along each branch, ignoring [className]
/// itself.
List<String> _parentDeclaringClasses(
  Map<String, ClassInfo> registry,
  String className,
  String methodName,
) {
  final result = <String>[];
  final seen = <String>{className};
  void walk(String current) {
    final info = registry[current];
    if (info == null) return;
    for (final parent in info.superclasses) {
      final parentName = parent.className;
      if (!seen.add(parentName)) continue;
      final parentInfo = registry[parentName];
      if (parentInfo == null) continue;
      if (parentInfo.methods.any((method) => method.$1 == methodName)) {
        if (!result.contains(parentName)) result.add(parentName);
      } else {
        walk(parentName);
      }
    }
  }

  walk(className);
  return result;
}

/// The method names declared by any ancestor of [className].
Set<String> _parentMethodNames(
  Map<String, ClassInfo> registry,
  String className,
) {
  final result = <String>{};
  final seen = <String>{className};
  void walk(String current) {
    final info = registry[current];
    if (info == null) return;
    for (final parent in info.superclasses) {
      final parentName = parent.className;
      if (!seen.add(parentName)) continue;
      final parentInfo = registry[parentName];
      if (parentInfo == null) continue;
      for (final method in parentInfo.methods) {
        result.add(method.$1);
      }
      walk(parentName);
    }
  }

  walk(className);
  return result;
}

/// The later-method diagnostic for an instance method body.
ElabError _laterInstanceMethodError(
  _InstanceMethodScope scope,
  String methodName,
  DoxaSpan span,
) => TypeclassUnsupported(
  span,
  reason:
      'the body of instance method "${scope.className}.${scope.currentMethod}" '
      'may not reference later method "${scope.className}.$methodName"',
);

/// Resolve a bare class-method reference [name] in [state], honoring the
/// instance method scope when present.
///
/// Local dictionaries keep their existing precedence. Inside an instance
/// method body the current class supplies its own and its parents'
/// methods; a later method of the current class is rejected unless a
/// top-level binding resolves the name first.
String? _resolveBareClassMethod(
  _ElabState state,
  String name,
  DoxaSpan span,
  int topIndex,
) {
  final localQualified = _resolveLocalClassMethod(state, name, span);
  if (localQualified != null) return localQualified;
  final scope = state.instanceScope;
  if (scope == null) {
    return topIndex < 0 ? _resolveUniqueClassMethod(state, name, span) : null;
  }
  final ownIndex = scope.methodIndex[name];
  final parents = _parentDeclaringClasses(
    state.topEnv.classRegistry,
    scope.className,
    name,
  );
  if (ownIndex != null) {
    if (ownIndex < scope.currentIndex) {
      return '${scope.className}.$name';
    }
    if (ownIndex == scope.currentIndex) {
      // The current method's own name keeps the existing bare-name order:
      // a top-level binding of that name resolves first, so existing
      // instances whose bodies call a same-named top-level function keep
      // their elaborated terms. Without one, the name resolves through
      // the current class projection and selection sees the current
      // instance (recursion).
      if (topIndex >= 0) return null;
      return '${scope.className}.$name';
    }
    if (parents.isNotEmpty) {
      if (parents.length > 1) {
        throw AmbiguousClassMethod(name, [
          for (final candidate in parents) '$candidate.$name',
        ], span);
      }
      return '${parents.single}.$name';
    }
    if (topIndex >= 0) return null;
    throw _laterInstanceMethodError(scope, name, span);
  }
  if (parents.isNotEmpty) {
    if (parents.length > 1) {
      throw AmbiguousClassMethod(name, [
        for (final candidate in parents) '$candidate.$name',
      ], span);
    }
    return '${parents.single}.$name';
  }
  return topIndex < 0 ? _resolveUniqueClassMethod(state, name, span) : null;
}

/// Whether [goal] names the class and target of the current instance.
bool _currentInstanceMatchesGoal(_ElabState state, VData goal) {
  final scope = state.instanceScope;
  if (scope == null || goal.name != scope.className) return false;
  final instanceArgs = _instanceArgValues(state);
  if (instanceArgs == null || instanceArgs.length != goal.args.length) {
    return false;
  }
  final metas = state.ctx.metas;
  final snapshot = metas?.snapshot();
  for (var i = 0; i < goal.args.length; i++) {
    final result = subtype(
      state.ctx.level,
      _forceInstanceArg(state, goal.args[i]),
      _forceInstanceArg(state, instanceArgs[i]),
      dataDecls: state.ctx.dataDecls,
      metas: metas,
      topBindings: state.ctx.env.topBindings,
    );
    if (result is ConvMismatch) {
      if (snapshot != null) metas!.restore(snapshot);
      return false;
    }
  }
  return true;
}

/// The instance's class argument values, stored on the scope at creation.
List<Value>? _instanceArgValues(_ElabState state) =>
    state.instanceScope?.argValues;

/// Select [methodName] from the current instance, rewriting it to the
/// current method's helper or the earlier method's field term.
({Term term, Value type})? _selectCurrentInstanceMethod(
  _ElabState state,
  String methodName,
  DoxaSpan span,
) {
  final scope = state.instanceScope;
  if (scope == null) return null;
  final index = scope.methodIndex[methodName];
  if (index == null) return null;
  if (index > scope.currentIndex) {
    throw _laterInstanceMethodError(scope, methodName, span);
  }
  scope.usedCurrentInstance = true;
  if (index == scope.currentIndex) {
    scope.selfSpans.add(span);
    return (
      term: _helperApplicationTerm(
        scope.helperName,
        state.ctx.level,
        scope.implBinderCount,
        levels: scope.helperLevels,
      ),
      type: scope.currentFieldType,
    );
  }
  final fieldTerm = scope.earlierFieldTerms[methodName]!;
  final fieldType = scope.earlierFieldTypes[methodName]!;
  final extra = state.ctx.level - scope.implBinderCount;
  return (term: _shiftFreeBound(fieldTerm, extra), type: fieldType);
}

/// The state of one top-level instance search.
///
/// [activeGoals] is shared by every branch of the search and holds the
/// canonical keys of the goals on the current path. A goal key is the class
/// name and the canonical quoted target. [remaining] is passed functionally
/// to each recursive branch, so sibling branches receive the same budget.
final class _InstanceSearchContext {
  final List<String> activeGoals;

  /// The configured backstop for this search.
  final int backstop;

  /// The remaining recursive steps for this branch.
  final int remaining;

  const _InstanceSearchContext({
    required this.activeGoals,
    required this.backstop,
    required this.remaining,
  });

  /// Start a search with an empty active stack and the full [backstop].
  factory _InstanceSearchContext.fresh(int backstop) => _InstanceSearchContext(
    activeGoals: <String>[],
    backstop: backstop,
    remaining: backstop,
  );

  /// A child context for a branch that has consumed one backstop unit.
  _InstanceSearchContext consume() => _InstanceSearchContext(
    activeGoals: activeGoals,
    backstop: backstop,
    remaining: remaining - 1,
  );
}

/// The classes in [className]'s superclass graph that declare [methodName],
/// in declaration order, with a shared ancestor deduplicated.
///
/// A subclass that inherits a method without redeclaring it resolves to
/// the ancestor's projection. Within one branch the nearest declaring
/// class shadows its ancestors; distinct branches may supply distinct
/// declaring classes. The walk stops on a cycle so a malformed registry
/// cannot loop.
List<String> _declaringClasses(
  Map<String, ClassInfo> registry,
  String className,
  String methodName,
) {
  final result = <String>[];
  final seen = <String>{};
  void walk(String current) {
    if (!seen.add(current)) return;
    final info = registry[current];
    if (info == null) return;
    if (info.methods.any((method) => method.$1 == methodName)) {
      if (!result.contains(current)) result.add(current);
      return;
    }
    for (final parent in info.superclasses) {
      walk(parent.className);
    }
  }

  walk(className);
  return result;
}

/// The classes reachable from [start] through the superclass graph,
/// including [start], in declaration order, with cycles stopped.
List<String> _reachableClassNames(
  Map<String, ClassInfo> registry,
  String start,
) {
  final result = <String>[];
  final seen = <String>{};
  void walk(String current) {
    if (!seen.add(current)) return;
    final info = registry[current];
    if (info == null) return;
    result.add(current);
    for (final parent in info.superclasses) {
      walk(parent.className);
    }
  }

  walk(start);
  return result;
}

/// Reject a class default when its superclass branches supply the same
/// inherited method name from more than one declaring class.
///
/// A shared ancestor reached through several branches is one declaring
/// class and stays allowed. The check names the method and every distinct
/// declaring class so the default parameter binding stays deterministic.
void _validateDefaultParentMethods(
  TopEnv topEnv,
  String className,
  List<SuperclassInfo> parents,
  DoxaSpan span,
) {
  final registry = topEnv.classRegistry;
  final methodNames = <String>[];
  for (final entry in parents) {
    for (final reachable in _reachableClassNames(registry, entry.className)) {
      final info = registry[reachable];
      if (info == null) continue;
      for (final method in info.methods) {
        if (!methodNames.contains(method.$1)) methodNames.add(method.$1);
      }
    }
  }
  for (final methodName in methodNames) {
    final declaring = <String>[];
    for (final entry in parents) {
      for (final candidate in _declaringClasses(
        registry,
        entry.className,
        methodName,
      )) {
        if (!declaring.contains(candidate)) declaring.add(candidate);
      }
    }
    if (declaring.length > 1) {
      throw TypeclassUnsupported(
        span,
        reason:
            'the inherited method "$methodName" of class "$className" is '
            'declared by more than one class (${declaring.join(", ")}); a '
            'default method body requires a unique declaring class',
      );
    }
  }
}

/// Whether [className] is [ancestor] or a subclass of it, walking the
/// superclass graph.
bool _classChainContains(
  Map<String, ClassInfo> registry,
  String className,
  String ancestor,
) {
  final seen = <String>{};
  bool visit(String current) {
    if (!seen.add(current)) return false;
    if (current == ancestor) return true;
    final info = registry[current];
    if (info == null) return false;
    for (final parent in info.superclasses) {
      if (visit(parent.className)) return true;
    }
    return false;
  }

  return visit(className);
}

/// Whether a local binder in [state] supplies a dictionary for
/// [candidate] or for a subclass of it.
///
/// A constrained parameter lowers to an implicit dictionary binder, so
/// this is the same test for `[A: Ring]` and for a local
/// `val d : Ring A` binding whose type is in scope.
bool _classHasLocalDictionary(_ElabState state, String candidate) {
  for (var i = 0; i < state.ctx.level; i++) {
    final type = state.ctx.lookupType(i);
    if (type is VData &&
        _classChainContains(state.topEnv.classRegistry, type.name, candidate)) {
      return true;
    }
  }
  return false;
}

/// Resolve a bare class-method reference [name] through the current class
/// or a local dictionary, or null when neither selects one.
///
/// Inside a class declaration the current class wins, then its parents.
/// Elsewhere a local dictionary for a declaring class (or a subclass of
/// one) wins. Two classes selected by local dictionaries raise
/// [AmbiguousClassMethod].
///
/// This is the first step of the bare-name order in SPEC "Projection
/// names"; a top-level binding comes next, so a rename that gives a class
/// method and a top-level function the same name still resolves in a
/// constrained body.
String? _resolveLocalClassMethod(_ElabState state, String name, DoxaSpan span) {
  final registry = state.topEnv.classRegistry;
  final current = state.currentClass;
  if (current != null) {
    final declared = _declaringClasses(registry, current, name);
    if (declared.isNotEmpty) {
      if (declared.length > 1) {
        throw AmbiguousClassMethod(name, [
          for (final candidate in declared) '$candidate.$name',
        ], span);
      }
      return '${declared.single}.$name';
    }
  }
  final local = [
    for (final info in registry.values)
      if (info.methods.any((method) => method.$1 == name) &&
          _classHasLocalDictionary(state, info.className))
        info.className,
  ];
  if (local.isEmpty) return null;
  if (local.length == 1) return '${local.single}.$name';
  throw AmbiguousClassMethod(name, [
    for (final candidate in local) '$candidate.$name',
  ], span);
}

/// Resolve a bare class-method reference [name] to a unique declaring
/// class, or null when no class declares it.
///
/// Runs after the top-level lookup, so an explicit top-level function wins
/// over a single declaring class. Several declaring classes raise
/// [AmbiguousClassMethod] naming each `Class.method` form.
String? _resolveUniqueClassMethod(
  _ElabState state,
  String name,
  DoxaSpan span,
) {
  final candidates = [
    for (final info in state.topEnv.classRegistry.values)
      if (info.methods.any((method) => method.$1 == name)) info.className,
  ];
  if (candidates.isEmpty) return null;
  if (candidates.length == 1) return '${candidates.single}.$name';
  throw AmbiguousClassMethod(name, [
    for (final candidate in candidates) '$candidate.$name',
  ], span);
}

/// The level arguments the instance binding receives at [goal].
///
/// The instance's declared level parameters are mapped from the goal's
/// class level arguments through [InstanceInfo.classLevels]. Missing entries
/// fall back to the goal's level at the same index, or to zero.
List<Level> _instanceLevelArguments(InstanceInfo instance, VData goal) {
  final count = instance.levelParameters.length;
  final resolved = List<Level?>.filled(count, null);
  if (goal.levels.length == instance.classLevels.length) {
    for (var i = 0; i < instance.classLevels.length; i++) {
      final classLevel = instance.classLevels[i];
      if (classLevel is LVar && classLevel.index < count) {
        resolved[classLevel.index] = goal.levels[i];
      }
    }
  }
  for (var i = 0; i < count; i++) {
    resolved[i] ??= i < goal.levels.length ? goal.levels[i] : lZero;
  }
  return [for (final level in resolved) level!];
}

/// Substitute an instance's level parameters into [term].
Term _substituteInstanceLevels(Term term, List<Level> levelArgs) =>
    levelArgs.isEmpty ? term : substituteLevelParams(term, levelArgs);

/// Whether two instance values convert without solving goal metavariables.
///
/// Matching runs conversion with no meta context, so a conversion either
/// succeeds structurally or does not commit the match. A postponed result
/// is not a match.
bool _instanceValuesConvert(
  _ElabState state,
  Value left,
  Value right,
  DoxaSpan span,
) {
  final result = conv(
    state.ctx.level,
    left,
    right,
    dataDecls: state.ctx.dataDecls,
    topBindings: state.ctx.env.topBindings,
    span: span,
  );
  return result is ConvOk;
}

/// Whether the pattern's level arguments match the goal's level arguments.
///
/// An unresolved level metavariable from the declaration's registration
/// context is treated as undetermined; goal level metas are followed through
/// the search meta context.
bool _matchInstanceLevels(
  _ElabState state,
  List<Level> patternLevels,
  List<Level> goalLevels,
  List<Level> levelArgs,
) {
  if (patternLevels.length != goalLevels.length) return false;
  final vars = <int, Level>{
    for (var i = 0; i < levelArgs.length; i++) i: levelArgs[i],
  };
  final metas = state.ctx.metas;
  for (var i = 0; i < patternLevels.length; i++) {
    var patternLevel = patternLevels[i];
    if (vars.isNotEmpty) {
      patternLevel = substituteLevel(patternLevel, vars: vars);
    }
    if (levelContainsMeta(patternLevel)) continue;
    var goalLevel = goalLevels[i];
    if (metas != null) goalLevel = metas.resolveLevels(goalLevel);
    if (!levelEq(normalizeLevel(patternLevel), normalizeLevel(goalLevel))) {
      return false;
    }
  }
  return true;
}

/// Match an application pattern against a neutral or stuck-function value.
bool _matchInstanceApplication(
  _ElabState state,
  InstanceTargetPattern fn,
  InstanceTargetPattern arg,
  Value value,
  Map<int, Value> substitution,
  List<Level> levelArgs,
  DoxaSpan span,
) {
  if (value is VNeutral) {
    final neutral = value.neutral;
    if (neutral is! NApp) return false;
    if (!_matchInstancePattern(
      state,
      arg,
      neutral.arg,
      substitution,
      levelArgs,
      span,
    )) {
      return false;
    }
    return _matchInstancePattern(
      state,
      fn,
      VNeutral(neutral.fn),
      substitution,
      levelArgs,
      span,
    );
  }
  if (value is VFun) {
    if (value.spine.isEmpty) return false;
    final last = value.spine.last;
    if (!_matchInstancePattern(
      state,
      arg,
      last,
      substitution,
      levelArgs,
      span,
    )) {
      return false;
    }
    final rest = VFun(
      value.name,
      value.lam,
      value.decreasingArg,
      value.arity,
      value.spine.sublist(0, value.spine.length - 1),
      levels: value.levels,
    );
    return _matchInstancePattern(
      state,
      fn,
      rest,
      substitution,
      levelArgs,
      span,
    );
  }
  return false;
}

/// Match [pattern] against one goal class argument.
///
/// A closed subtree compares with the goal by conversion. A parameter binds
/// a goal value, or compares a later occurrence by conversion. Composite
/// patterns decompose the goal value and match their arguments.
bool _matchInstancePattern(
  _ElabState state,
  InstanceTargetPattern pattern,
  Value rawValue,
  Map<int, Value> substitution,
  List<Level> levelArgs,
  DoxaSpan span,
) {
  final value = _forceInstanceArg(state, rawValue);
  if (!pattern.hasParameter) {
    final expected = eval(
      _substituteInstanceLevels(pattern.term, levelArgs),
      state.ctx.env,
    );
    return _instanceValuesConvert(state, value, expected, span);
  }
  switch (pattern) {
    case InstancePatternVariable(:final index):
      final existing = substitution[index];
      if (existing != null) {
        return _instanceValuesConvert(
          state,
          _forceInstanceArg(state, existing),
          value,
          span,
        );
      }
      substitution[index] = value;
      return true;
    case InstancePatternData(:final name, :final args, :final levels):
      if (value is! VData ||
          value.name != name ||
          value.args.length != args.length) {
        return false;
      }
      if (!_matchInstanceLevels(state, levels, value.levels, levelArgs)) {
        return false;
      }
      for (var i = 0; i < args.length; i++) {
        if (!_matchInstancePattern(
          state,
          args[i],
          value.args[i],
          substitution,
          levelArgs,
          span,
        )) {
          return false;
        }
      }
      return true;
    case InstancePatternConstructor(
      :final dataName,
      :final ctorName,
      :final args,
      :final levels,
    ):
      if (value is! VConstr ||
          value.dataName != dataName ||
          value.ctorName != ctorName ||
          value.args.length != args.length) {
        return false;
      }
      if (!_matchInstanceLevels(state, levels, value.levels, levelArgs)) {
        return false;
      }
      for (var i = 0; i < args.length; i++) {
        if (!_matchInstancePattern(
          state,
          args[i],
          value.args[i],
          substitution,
          levelArgs,
          span,
        )) {
          return false;
        }
      }
      return true;
    case InstancePatternApplication(:final fn, :final arg):
      return _matchInstanceApplication(
        state,
        fn,
        arg,
        value,
        substitution,
        levelArgs,
        span,
      );
    case InstancePatternTerm():
      return false;
  }
}

/// A matched instance and the value bound to each of its parameters.
final class _InstanceMatch {
  /// The registered instance.
  final InstanceInfo instance;

  /// The value bound to each of the instance's target parameters.
  final Map<String, Value> substitution;

  const _InstanceMatch(this.instance, this.substitution);
}

/// Whether [moreSpecific] is a substitution instance of [lessSpecific].
///
/// Each variable of [lessSpecific] maps to one subpattern of [moreSpecific];
/// repeated variables require structurally equal subpatterns. Closed
/// subterms compare by their normalized closed-term keys, and rigid data,
/// constructor, and application nodes require the same node kind, name,
/// arity, and levels.
bool _instancePatternMatches(
  _ElabState state,
  InstanceTargetPattern moreSpecific,
  InstanceTargetPattern lessSpecific,
  Map<int, InstanceTargetPattern> bindings,
) {
  if (!lessSpecific.hasParameter) {
    if (moreSpecific.hasParameter) return false;
    final moreKey = _instanceTermKey(
      _normalizeInstanceClosedTerm(moreSpecific.term, state),
    );
    final lessKey = _instanceTermKey(
      _normalizeInstanceClosedTerm(lessSpecific.term, state),
    );
    return moreKey == lessKey;
  }
  switch (lessSpecific) {
    case InstancePatternVariable(:final index):
      final existing = bindings[index];
      if (existing != null) {
        return _instancePatternsStructurallyEqual(
          state,
          moreSpecific,
          existing,
        );
      }
      bindings[index] = moreSpecific;
      return true;
    case InstancePatternData(:final name, :final args, :final levels):
      if (moreSpecific is! InstancePatternData) return false;
      if (moreSpecific.name != name ||
          moreSpecific.args.length != args.length ||
          _instanceLevelsKey(moreSpecific.levels) !=
              _instanceLevelsKey(levels)) {
        return false;
      }
      for (var i = 0; i < args.length; i++) {
        if (!_instancePatternMatches(
          state,
          moreSpecific.args[i],
          args[i],
          bindings,
        )) {
          return false;
        }
      }
      return true;
    case InstancePatternConstructor(
      :final dataName,
      :final ctorName,
      :final args,
      :final levels,
    ):
      if (moreSpecific is! InstancePatternConstructor) return false;
      if (moreSpecific.dataName != dataName ||
          moreSpecific.ctorName != ctorName ||
          moreSpecific.args.length != args.length ||
          _instanceLevelsKey(moreSpecific.levels) !=
              _instanceLevelsKey(levels)) {
        return false;
      }
      for (var i = 0; i < args.length; i++) {
        if (!_instancePatternMatches(
          state,
          moreSpecific.args[i],
          args[i],
          bindings,
        )) {
          return false;
        }
      }
      return true;
    case InstancePatternApplication(:final fn, :final arg):
      if (moreSpecific is! InstancePatternApplication) return false;
      return _instancePatternMatches(state, moreSpecific.fn, fn, bindings) &&
          _instancePatternMatches(state, moreSpecific.arg, arg, bindings);
    case InstancePatternTerm():
      return false;
  }
}

/// Whether two more-specific subpatterns are structurally equal.
///
/// Raw parameter indices are preserved, so two occurrences of a pattern
/// variable agree only at the same index.
bool _instancePatternsStructurallyEqual(
  _ElabState state,
  InstanceTargetPattern a,
  InstanceTargetPattern b,
) {
  if (!a.hasParameter || !b.hasParameter) {
    if (a.hasParameter != b.hasParameter) return false;
    return _instanceTermKey(_normalizeInstanceClosedTerm(a.term, state)) ==
        _instanceTermKey(_normalizeInstanceClosedTerm(b.term, state));
  }
  switch (a) {
    case InstancePatternVariable(:final index):
      return b is InstancePatternVariable && b.index == index;
    case InstancePatternData(:final name, :final args, :final levels):
      if (b is! InstancePatternData ||
          b.name != name ||
          b.args.length != args.length ||
          _instanceLevelsKey(b.levels) != _instanceLevelsKey(levels)) {
        return false;
      }
      for (var i = 0; i < args.length; i++) {
        if (!_instancePatternsStructurallyEqual(state, args[i], b.args[i])) {
          return false;
        }
      }
      return true;
    case InstancePatternConstructor(
      :final dataName,
      :final ctorName,
      :final args,
      :final levels,
    ):
      if (b is! InstancePatternConstructor ||
          b.dataName != dataName ||
          b.ctorName != ctorName ||
          b.args.length != args.length ||
          _instanceLevelsKey(b.levels) != _instanceLevelsKey(levels)) {
        return false;
      }
      for (var i = 0; i < args.length; i++) {
        if (!_instancePatternsStructurallyEqual(state, args[i], b.args[i])) {
          return false;
        }
      }
      return true;
    case InstancePatternApplication(:final fn, :final arg):
      return b is InstancePatternApplication &&
          _instancePatternsStructurallyEqual(state, fn, b.fn) &&
          _instancePatternsStructurallyEqual(state, arg, b.arg);
    case InstancePatternTerm():
      return false;
  }
}

/// Whether target pattern list [moreSpecific] is a substitution instance of
/// [lessSpecific].
bool _instancePatternListMatches(
  _ElabState state,
  List<InstanceTargetPattern> moreSpecific,
  List<InstanceTargetPattern> lessSpecific,
) {
  if (moreSpecific.length != lessSpecific.length) return false;
  final bindings = <int, InstanceTargetPattern>{};
  for (var i = 0; i < moreSpecific.length; i++) {
    if (!_instancePatternMatches(
      state,
      moreSpecific[i],
      lessSpecific[i],
      bindings,
    )) {
      return false;
    }
  }
  return true;
}

/// Whether [moreSpecific] is strictly more specific than [lessSpecific].
bool _instancePatternListMoreSpecific(
  _ElabState state,
  List<InstanceTargetPattern> moreSpecific,
  List<InstanceTargetPattern> lessSpecific,
) =>
    _instancePatternListMatches(state, moreSpecific, lessSpecific) &&
    !_instancePatternListMatches(state, lessSpecific, moreSpecific);

/// All registered instances of [info] whose target patterns match [goal].
///
/// Each class argument of the goal is matched against the corresponding
/// target pattern. Parameter occurrences bind goal values and repeated
/// occurrences compare by conversion; closed subterms compare by conversion.
/// Matching does not allocate metavariables or solve goal metavariables.
List<_InstanceMatch> _matchingInstances(
  _ElabState state,
  ClassInfo info,
  VData goal,
  DoxaSpan span,
) {
  final matches = <_InstanceMatch>[];
  final goalArgs = goal.args;
  for (final instance in info.instances) {
    if (instance.targetPatterns.length != goalArgs.length) continue;
    final substitution = <int, Value>{};
    final levelArgs = _instanceLevelArguments(instance, goal);
    var ok = true;
    for (var i = 0; i < goalArgs.length && ok; i++) {
      final arg = _forceInstanceArg(state, goalArgs[i]);
      ok = _matchInstancePattern(
        state,
        instance.targetPatterns[i],
        arg,
        substitution,
        levelArgs,
        span,
      );
    }
    if (!ok) continue;
    if (substitution.length != instance.parameters.length) continue;
    final named = <String, Value>{
      for (final entry in substitution.entries)
        instance.parameters[entry.key]: entry.value,
    };
    matches.add(_InstanceMatch(instance, named));
  }
  return matches;
}

/// Build the dictionary term for a matched [instance], discharging its
/// constraints at the types bound in [match].
Term? _selectInstance(
  _ElabState state,
  ClassInfo info,
  _InstanceMatch match,
  VData goal,
  _InstanceSearchContext search,
  DoxaSpan span,
) {
  final instance = match.instance;
  final substitution = match.substitution;
  final dictionaries = <Term>[];
  if (instance.constraints.isNotEmpty) {
    if (search.remaining <= 0) {
      throw InstanceSearchDepthExceeded(
        info.className,
        _renderInstanceGoal(state, goal),
        search.backstop,
        span,
      );
    }
    final branchSearch = search.consume();
    for (final constraint in instance.constraints) {
      final parameterType = substitution[constraint.parameterName];
      if (parameterType == null) return null;
      dictionaries.add(
        _findInstanceDictionary(
          state,
          constraint.className,
          VData(constraint.className, [parameterType]),
          branchSearch,
          span,
        ),
      );
    }
  }
  final instanceLevels = _instanceLevelArguments(instance, goal);
  Term result = TTop(instance.bindingName, levels: instanceLevels);
  for (final parameter in instance.parameters) {
    final argument = substitution[parameter];
    if (argument == null) return null;
    result = TApp(result, quote(state.ctx.level, argument));
  }
  for (final dictionary in dictionaries) {
    result = TApp(result, dictionary);
  }
  return result;
}

/// Find a dictionary for [target] in [info]'s instance table.
///
/// When more than one direct instance matches, the maximal matches under
/// pattern specificity are kept; a unique maximal match is selected, and
/// several maximal matches raise [OverlappingInstances]. A direct instance
/// wins. When none matches, the search considers
/// direct subclasses whose superclass is [info] and projects the embedded
/// parent dictionary from the subclass dictionary. Each direct subclass's
/// parent argument patterns are matched against the goal's class arguments
/// to build the subclass goal; the recursion covers longer chains.
///
/// Each constraint is discharged recursively at the type bound to its
/// parameter, consuming one backstop unit. A failed inner discharge raises
/// [NoInstanceFound] for the inner class and type, not the outer goal.
///
/// A goal already on the active path raises [InstanceSearchCycle] before it
/// is matched again. Returns null when no instance matches; the caller turns
/// the top-level absence into [NoInstanceFound].
Term? _searchInstance(
  _ElabState state,
  ClassInfo info,
  Value target,
  _InstanceSearchContext search,
  DoxaSpan span,
) {
  if (target is! VData || target.name != info.className) return null;
  final goalKey = _instanceGoalKey(state, info, target);
  if (search.activeGoals.contains(goalKey)) {
    throw InstanceSearchCycle(
      info.className,
      _renderInstanceGoal(state, target),
      span,
    );
  }
  search.activeGoals.add(goalKey);
  try {
    final direct = _matchingInstances(state, info, target, span);
    if (direct.length > 1) {
      final maximal = <_InstanceMatch>[];
      for (var i = 0; i < direct.length; i++) {
        final candidate = direct[i];
        var dominated = false;
        for (var j = 0; j < direct.length; j++) {
          if (i == j) continue;
          final other = direct[j];
          if (_instancePatternListMoreSpecific(
            state,
            other.instance.targetPatterns,
            candidate.instance.targetPatterns,
          )) {
            dominated = true;
            break;
          }
        }
        if (!dominated) maximal.add(candidate);
      }
      if (maximal.length == 1) {
        return _selectInstance(
          state,
          info,
          maximal.single,
          target,
          search,
          span,
        );
      }
      throw OverlappingInstances(
        info.className,
        _renderInstanceGoal(state, target),
        [for (final match in maximal) match.instance.bindingName],
        span,
      );
    }
    if (direct.length == 1) {
      return _selectInstance(state, info, direct.single, target, search, span);
    }
    return _derivedSearch(state, info, target, search, span);
  } finally {
    search.activeGoals.removeLast();
  }
}

/// The canonical key for one instance goal: the class name and the
/// canonical quoted target.
String _instanceGoalKey(_ElabState state, ClassInfo info, VData target) =>
    '${info.className}|${_instanceTermKey(quote(state.ctx.level, target))}';

/// Search direct subclasses of [info] for a dictionary that embeds the
/// requested parent dictionary.
///
/// Each direct subclass's parent argument patterns are matched against the
/// goal's class arguments over one substitution map. Every subclass type
/// parameter must be bound; the subclass goal is built from the solved
/// values in the subclass's type-parameter order.
///
/// A cycle from one subclass provider is treated as a failed provider so
/// another direct subclass can still be tried. When no provider succeeds,
/// the first cycle is thrown if one occurred; otherwise the first
/// [NoInstanceFound] from a provider is thrown, preserving the existing
/// behavior when no provider matches.
Term? _derivedSearch(
  _ElabState state,
  ClassInfo info,
  VData goal,
  _InstanceSearchContext search,
  DoxaSpan span,
) {
  if (search.remaining <= 0) {
    throw InstanceSearchDepthExceeded(
      info.className,
      _renderInstanceGoal(state, goal),
      search.backstop,
      span,
    );
  }
  final branchSearch = search.consume();
  final providers = <({String name, Term term})>[];
  Object? firstError;
  InstanceSearchCycle? firstCycle;
  for (final subclass in state.topEnv.classRegistry.values) {
    if (subclass.className == info.className) continue;
    SuperclassInfo? matchingParent;
    for (final parent in subclass.superclasses) {
      if (parent.className == info.className) {
        matchingParent = parent;
        break;
      }
    }
    if (matchingParent == null) continue;
    final patterns = matchingParent.argumentPatterns;
    if (patterns.length != goal.args.length) continue;
    final substitution = <int, Value>{};
    final levelArgs = _parentPatternLevelArgs(state, subclass);
    var matched = true;
    for (var i = 0; i < goal.args.length && matched; i++) {
      final arg = _forceInstanceArg(state, goal.args[i]);
      matched = _matchInstancePattern(
        state,
        patterns[i],
        arg,
        substitution,
        levelArgs,
        span,
      );
    }
    if (!matched) continue;
    if (substitution.length != subclass.typeParams.length) continue;
    final subArgs = <Value>[
      for (var i = 0; i < subclass.typeParams.length; i++) substitution[i]!,
    ];
    final subGoal = VData(subclass.className, subArgs);
    final local = _localDictionaryIndex(state, subclass.className, subGoal);
    if (local != null) {
      providers.add((
        name: subclass.className,
        term: TProj(TBound(local), matchingParent.fieldName),
      ));
      continue;
    }
    try {
      final found = _searchInstance(
        state,
        subclass,
        subGoal,
        branchSearch,
        span,
      );
      if (found != null) {
        providers.add((
          name: subclass.className,
          term: TProj(found, matchingParent.fieldName),
        ));
      }
    } on InstanceSearchCycle catch (error) {
      firstCycle ??= error;
    } on NoInstanceFound catch (error) {
      firstError ??= error;
    }
  }
  if (providers.length > 1) {
    throw OverlappingInstances(
      info.className,
      _renderInstanceGoal(state, goal),
      [for (final provider in providers) provider.name],
      span,
    );
  }
  if (providers.length == 1) return providers.single.term;
  if (firstCycle != null) throw firstCycle;
  if (firstError != null) throw firstError;
  return null;
}

/// Level arguments for matching a subclass's parent argument patterns.
///
/// Parent patterns are elaborated in the subclass declaration's level scope.
/// Derived search has no level assignment for that declaration, and the
/// previous permutation rule did not constrain levels, so each class level
/// parameter maps to an undetermined sentinel that makes an explicit
/// class-level pattern level skip the level comparison rather than
/// introduce new level inference.
List<Level> _parentPatternLevelArgs(_ElabState state, ClassInfo subclass) {
  final count =
      state.topEnv.lookupData(subclass.className)?.levelParams.length ?? 0;
  if (count == 0) return const <Level>[];
  return [for (var i = 0; i < count; i++) LMeta(-1 - i)];
}

/// Resolve a solved meta at the head of an instance argument.
///
/// Argument checking may solve a class argument through conversion before
/// search runs, as it can for the goal itself; the goal's arguments are
/// forced for the same reason before they are matched and quoted.
Value _forceInstanceArg(_ElabState state, Value value) {
  final metas = state.ctx.metas;
  if (metas == null) return value;
  return forceMetaHead(value, metas, state.ctx.env.topBindings);
}

/// Resolve one constraint of a matching instance.
///
/// A dictionary bound in the local context wins, as it does at a call site:
/// inside `impl[A: Eqb] Eqb[List A]`, the constraint `Eqb A` is the
/// instance's own parameter. Otherwise the registered instances are
/// searched recursively. A failure names [className] and the inner
/// [goal], not the outer goal.
Term _findInstanceDictionary(
  _ElabState state,
  String className,
  Value goal,
  _InstanceSearchContext search,
  DoxaSpan span,
) {
  final local =
      goal is VData ? _localDictionaryIndex(state, className, goal) : null;
  if (local != null) return TBound(local);
  final info = state.topEnv.classRegistry[className];
  final found =
      info == null ? null : _searchInstance(state, info, goal, search, span);
  if (found == null) {
    throw NoInstanceFound(className, _renderInstanceGoal(state, goal), span);
  }
  return found;
}

/// Render an instance goal for diagnostics.
///
/// A single-parameter class renders its argument, preserving the
/// "Nat" and "List A" diagnostics. A multi-parameter class renders the
/// class application.
String _renderInstanceGoal(_ElabState state, Value goal) {
  if (goal is VData && goal.args.length == 1) {
    return _renderInstanceTarget(state, goal.args.single);
  }
  return _renderInstanceTarget(state, goal);
}

/// Render an instance target for [NoInstanceFound].
///
/// A local variable is named from the elaborator's scope stack; anything
/// else is quoted and pretty-printed with the enclosing binder names so an
/// abstract target renders as `List A` rather than with placeholders. The
/// fallback is "?" only when the value cannot be quoted at the current
/// depth.
String _renderInstanceTarget(_ElabState state, Value target) {
  if (target is VNeutral && target.neutral is NVar) {
    final level = (target.neutral as NVar).level;
    final index = state.ctx.level - level - 1;
    final names = _localScopeNames(state.names);
    if (index >= 0 && index < names.length) return names[index];
  }
  try {
    return prettyTerm(
      quote(state.ctx.level, target),
      outerDepth: state.ctx.level,
      outerNames: _localScopeNames(state.names).reversed.toList(),
    );
  } catch (_) {
    return _valueTypeName(target) ?? '?';
  }
}

/// Try to extract a type name from a [Value] for instance resolution.
/// Returns null if the value doesn't have a simple name.
String? _valueTypeName(Value v) => switch (v) {
  VNeutral(:final neutral) => switch (neutral) {
    NTop(:final name) => name,
    _ => null,
  },
  VData(:final name) => name,
  VConstr(:final dataName) => dataName,
  _ => null,
};

/// Compute the sort of a Pi-type from its domain-and-codomain sort
/// values, per the PTS rules in SPEC §8.2. Mirrors `_piSort` in
/// eval.dart, expressed directly over [Value] rather than the
/// private `_Sort` ADT so it's callable from the elaborator.
///
///   cod = Prop                 => Pi : Prop     (impredicative Prop)
///   cod = Type m, dom = Prop   => Pi : Type m
///   cod = Type m, dom = Type n => Pi : Type (imax n m)
///
/// Returns null when either side isn't a recognisable sort; the
/// caller records the sort as unknown.
Value? _computePiSort(Value domSort, Value codSort) {
  if (codSort is VProp) return const VProp();
  if (codSort is VSProp) return const VSProp();
  if (codSort is! VType) return null;
  final codLevel = codSort.level;
  final Level domLevel;
  if (domSort is VProp || domSort is VSProp) {
    domLevel = _l0;
  } else if (domSort is VType) {
    domLevel = domSort.level;
  } else {
    return null;
  }
  return VType(LMax(domLevel, codLevel));
}

/// Strip `bodyIsNormal` from a VPi and its nested codomain closures.
/// Needed when a VPi built at one env depth (e.g. during
/// `_buildFunType`) is later used at a different depth (e.g. in
/// `_shimState`).  The fast-eval path for `bodyIsNormal: true` bodies
/// requires the original depth; stripping the flag forces the standard
/// eval path which adapts to the current context.
Value _stripBodyIsNormal(Value v) => switch (v) {
  VPi(:final domain, :final codomain, :final name, :final icit) => VPi(
    domain,
    Closure(codomain.env, codomain.body, bodyIsNormal: false),
    name: name,
    icit: icit,
  ),
  _ => v,
};

/// Build an `_ElabState` approximating the current [topEnv] + [locals]
/// for the `_elabExpr` shim. Each local binder is pushed into [Ctx]
/// with the [VUnknown] marker as its type: the shim has names but no
/// binder types, and `_inferExpr` consults those types to pick between
/// check and infer mode and to insert implicit arguments. The marker
/// makes that ignorance explicit; the kernel never treats it as a
/// type.
///
/// Top bindings are stubbed as `VNeutral(NTop(name))` at the value
/// slot: `_inferExpr` may call `eval(argT, state.ctx.env)` on arg
/// terms that reference top bindings (e.g. a recursive `plus` inside
/// a mutual-block member's body), and evaluating a pre-binding's stub
/// term ([TUnknown]) would yield [VUnknown] where a real value is
/// expected. Stubbing every top-binding value as an NTop neutral
/// matches `checkDeclResult`'s co-recursive-group discipline and keeps
/// `eval` on elab-time terms stuck rather than reducing through a
/// binding whose body does not exist yet.
_ElabState _shimState(
  TopEnv topEnv,
  _LocalScope locals, {
  MetaContext? metas,
  String? currentClass,
  _InstanceMethodScope? instanceScope,
  Map<String, TopBindingEntry>? extraTopBindings,
  Set<String> recursiveBlockMembers = const <String>{},
  String? recursiveOwner,
}) {
  // Build a Ctx with real top-binding values where available, and
  // NTop neutral stubs for mutual-block pre-bindings (flagged
  // [TopBinding.isPreBinding] by `_elabFunBlock` pass 1).
  //
  // Check-mode elaboration inside `_buildFunBody` needs REAL values
  // for `type Foo = ...` bindings so that a body referencing `Foo` in
  // an identifier position can fold against its definition.
  // Unconditionally stubbing would break e.g. `church_bool.doxa`'s
  // `fun if_[A](b: Bool, ...)` where the body needs Bool's Pi chain to
  // drive application type-checking.
  //
  // The flag, not the term shape, decides. A binding's value term is
  // recoverable from the flag alone, so no legitimate `type X = Type`
  // alias can be mistaken for a pre-binding.
  final baseTopBindings = topEnv._evaluatedEntries();
  final topBindings =
      extraTopBindings == null || extraTopBindings.isEmpty
          ? baseTopBindings
          : <String, TopBindingEntry>{...baseTopBindings, ...extraTopBindings};
  var ctx =
      CNil.withRegistries(
            dataDecls: topEnv.dataDecls,
            topBindings: topBindings,
            metas: metas,
          )
          as Ctx;

  // Unwind locals into outermost-first order so we push them in that
  // order.
  final names = <String>[];
  var s = locals;
  while (s is _LocalCons) {
    names.add(s.name_);
    s = s.rest;
  }
  var scope = const _LocalNil() as _LocalScope;
  for (var i = names.length - 1; i >= 0; i--) {
    ctx = ctx.extend(const VUnknown());
    scope = scope.push(names[i]);
  }
  return _ElabState(
    topEnv,
    ctx,
    scope,
    currentClass: currentClass,
    instanceScope: instanceScope,
    recursiveBlockMembers: recursiveBlockMembers,
    recursiveOwner: recursiveOwner,
  );
}

Term _elabExpr(
  TopEnv topEnv,
  _LocalScope locals,
  SExpr expr, {
  MetaContext? metas,
}) {
  switch (expr.kind) {
    // Every SExprKind routes through `_inferExpr` with the Value
    // discarded. `_shimState` gives local binders the unknown marker,
    // so the Value returned is [VUnknown] for sub-expressions whose
    // type depends on them; the shim discards it, and unknown types
    // never convert with real ones.
    case SIdentKind():
    case SLevelAppKind():
    case SDotKind():
    case STypeKind():
    case SPropKind():
    case SSPropKind():
    case SAppKind():
    case SEqKind():
    case SAppendKind():
    case SPiKind():
    case SLetKind():
    case SLamKind():
    case SMatchKind():
    case SQuotKind():
    case SQuotMkKind():
    case SQuotLiftKind():
    case SQuotSoundKind():
    case SQuotIndKind():
    case SCalcHoleKind():
    case SCalcKind():
    case SIntersectionKind():
    case SByKind():
      final (term, _) = _inferExpr(
        _shimState(topEnv, locals, metas: metas),
        expr,
      );
      return term;
  }
}

/// Elaborate a `match` expression. An optional [expected] drives
/// per-arm check-mode with first-order index refinement.
///
/// Coverage and arity are fully checked here against the registry.
///
/// When [expected] is provided (check-mode entry), each ctor arm's
/// body is elaborated in check mode against a refined expected type
/// computed by first-order matching of scrutinee indices against
/// ctor resultIndices. For non-indexed data (or when the refinement
/// is trivial), this collapses to checking against [expected]
/// unchanged. Non-first-order cases where refinement would require
/// higher-order unification fall back to the minimal path
/// (check body against [expected] verbatim); closing that gap
/// requires meta-driven unification.
///
/// When [expected] is null (infer-mode entry), arm bodies are
/// elaborated in infer mode with the unknown marker as the binder
/// types: the scrutinee's type is too weak to recover the ctor's
/// argument telescope.
/// The resulting TMatch has `motive = null` when the user omitted
/// `returning`, and the kernel's post-elab check applies the
/// constant-motive-from-expected rule.

/// Substitute [scrutLevel] with [replacement] in all binder types within
/// [ctx]. Walks the immutable CCons chain and creates new nodes for
/// binders whose types changed; unchanged nodes are shared.
///
/// Each binder type is refined with `substNVarAt` at the arm context's
/// [armLevel] and [armEnv]. The refined type is used at the arm, where its
/// Pi binders open at the arm level and the constructor-argument neutrals
/// are in scope; refining at the binder's original prefix level would
/// close over an environment the refined body may no longer fit.
Ctx substNVarInCtx(
  Ctx ctx,
  int scrutLevel,
  Value replacement,
  int armLevel,
  Env armEnv,
) {
  switch (ctx) {
    case CNil():
      return ctx;
    case CCons(
      :final type,
      :final value,
      :final neutral,
      :final env,
      :final level,
      :final rest,
    ):
      final newType = substNVarAt(
        type,
        scrutLevel,
        replacement,
        armLevel,
        armEnv,
      );
      final newRest = substNVarInCtx(
        rest,
        scrutLevel,
        replacement,
        armLevel,
        armEnv,
      );
      if (identical(newType, type) && identical(newRest, rest)) {
        return ctx;
      }
      return CCons(newType, value, neutral, env, level, newRest);
  }
}

Term _elabMatch(_ElabState state, SExpr expr, {Value? expected}) {
  final match = expr.kind as SMatchKind;
  final (rawScrutineeT, rawScrutineeV) = _inferExpr(state, match.scrutinee);
  // Finish trailing implicit arguments (a class method projection's
  // dictionary, for example) the same way the check-mode fallback and
  // unannotated val inference do, before inspecting the scrutinee type.
  final (scrutineeT, scrutineeV) = _insertImplicits(
    state,
    rawScrutineeT,
    rawScrutineeV,
    match.scrutinee.span,
  );

  // A family motive is a `returning` lambda: `(k: T) => P k`. The
  // constant type and Pi forms keep the TMatch path. The family form is
  // lowered to the data type's recursor, so the arm bodies are checked
  // against `P` applied to the constructor value.
  final familyLam =
      match.motive?.kind is SLamKind ? match.motive!.kind as SLamKind : null;
  final familyMode = familyLam != null;
  // Determine the scrutinee's inductive type. When the scrutinee's
  // inferred type is a data value, its declaration is the match's data
  // type. Otherwise (a type parameter, an unknown, or an under-applied
  // type) fall back to the first non-wildcard arm's constructor, which
  // resolves through the registry. A match with neither source and no
  // explicit motive is `MatchIndeterminateType`.
  DataDecl? scrutineeData;
  if (scrutineeV is VData) {
    scrutineeData = state.topEnv.lookupData(scrutineeV.name);
  }
  if (scrutineeData == null) {
    for (final arm in match.cases) {
      if (arm is SMatchCase) {
        final ctor = _lookupCtorAnywhere(state.topEnv, arm.ctor);
        if (ctor == null) {
          throw UnknownCtorInMatch(arm.ctor, arm.span);
        }
        scrutineeData = state.topEnv.lookupData(ctor.dataName);
        break;
      }
    }
  }
  // If no ctor arm and no scrutinee type revealed the data type AND no
  // explicit motive present, we cannot elaborate (a wildcard-only match
  // without a motive needs an expected type to recover the scrutinee's
  // type).
  if (scrutineeData == null && match.motive == null) {
    throw MatchIndeterminateType(expr.span);
  }

  // Extract the scrutinee's data arguments: parameters followed by
  // indices. When the scrutinee's inferred type is the data value, its
  // arguments are those values. For a neutral scrutinee (e.g. a
  // function-parameter scrutinee in a mutual-fun block) recover the
  // arguments from the scrutinee's type in the context.
  List<Value>? scrutineeAllArgs;
  var scrutineeLevels = const <Level>[];
  if (scrutineeV is VData && scrutineeData != null) {
    scrutineeAllArgs = scrutineeV.args;
    scrutineeLevels = scrutineeV.levels;
  } else if (scrutineeV is VNeutral &&
      scrutineeV.neutral is NVar &&
      scrutineeData != null) {
    final scrutLevel = (scrutineeV.neutral as NVar).level;
    final scrutIdx = state.ctx.level - 1 - scrutLevel;
    if (scrutIdx >= 0) {
      final scrutType = state.ctx.lookupType(scrutIdx);
      if (scrutType is VData && scrutType.name == scrutineeData.name) {
        scrutineeAllArgs = scrutType.args;
        scrutineeLevels = scrutType.levels;
      }
    }
  }

  List<Value>? paramsV;
  if (scrutineeAllArgs != null && scrutineeData != null) {
    final paramCount = scrutineeData.params.length;
    if (scrutineeAllArgs.length >= paramCount) {
      paramsV = scrutineeAllArgs.sublist(0, paramCount);
    }
  }

  // If explicit motive present, elaborate it to a term. Null means
  // "user omitted `returning`; checker synthesizes the constant motive
  // from the expected type". We deliberately use null (a distinct
  // non-term value) rather than a sentinel term so the checker cannot
  // silently confuse "implicit motive" with "user literally wrote a
  // term that happens to look like our sentinel".
  //
  // The non-indexed case has a constant-function motive (explicit or
  // implicit), the arm bodies all have the same type. Indexed
  // families refine the motive per arm.
  //
  // The family form elaborates the lambda and, instead of emitting a
  // TMatch, builds `T.rec`/`T.ind` applied to the family and one method
  // per constructor. The family's codomain sort selects the recursor:
  // Prop uses `T.ind`, Type uses `T.rec`.
  final Term? motiveT;
  Term? familyT;
  Value? familyV;
  String? familyRecursor;
  if (familyMode) {
    motiveT = null;
    if (scrutineeData == null) {
      throw MatchIndeterminateType(expr.span);
    }
    // The lowering builds constructor values from the data parameters
    // and applies the family to the scrutinee's indices, so both
    // telescopes must be present.
    if (paramsV == null ||
        scrutineeAllArgs!.length <
            scrutineeData.params.length + scrutineeData.indices.length) {
      throw MatchFamilyScrutineeType(scrutineeData.name, expr.span);
    }
    final (ft, ftv) = _inferExpr(state, match.motive!);
    familyT = ft;
    if (ftv is! VPi) {
      throw MatchFamilyNotFunction(expr.span);
    }
    // The family abstracts the scrutinee's index telescope and then the
    // scrutinee itself: `(i_0: I_0) ... (i_k: I_k) => (a: T p i) => P`.
    // Each leading domain must convert with the data's index domain
    // under the parameter values and the preceding index binders. The
    // last binder must be the scrutinee type at those binders. A single
    // binder for an indexed scrutinee fails here, because its domain is
    // the scrutinee type rather than the first index domain.
    final level = state.ctx.level;
    final indexCount = scrutineeData.indices.length;
    Env indexEnv = ENil.withRegistries(
      dataDecls: state.ctx.env.dataDecls,
      topBindings: state.ctx.env.topBindings,
    );
    for (final p in paramsV) {
      indexEnv = indexEnv.extend(p);
    }
    Value curType = ftv;
    for (var t = 0; t < indexCount; t++) {
      if (curType is! VPi) {
        throw MatchFamilyDomainMismatch(
          scrutineeData.name,
          expr.span,
          indexCount: indexCount,
        );
      }
      final indexDomainV = eval(scrutineeData.indices[t].type, indexEnv);
      final indexConv = conv(
        level + t,
        curType.domain,
        indexDomainV,
        dataDecls: state.ctx.dataDecls,
        metas: state.ctx.metas,
        topBindings: state.ctx.env.topBindings,
      );
      if (indexConv is ConvMismatch) {
        throw MatchFamilyDomainMismatch(
          scrutineeData.name,
          expr.span,
          indexCount: indexCount,
        );
      }
      indexEnv = indexEnv.extend(VNeutral(NVar(level + t)));
      curType = eval(
        curType.codomain.body,
        curType.codomain.env.extend(VNeutral(NVar(level + t))),
      );
    }
    if (curType is! VPi) {
      throw MatchFamilyDomainMismatch(
        scrutineeData.name,
        expr.span,
        indexCount: indexCount,
      );
    }
    final scrutineeDomainV =
        indexCount == 0
            ? scrutineeV
            : VData(scrutineeData.name, [
              ...paramsV,
              for (var t = 0; t < indexCount; t++) VNeutral(NVar(level + t)),
            ], levels: scrutineeLevels);
    final domConv = conv(
      level + indexCount,
      curType.domain,
      scrutineeDomainV,
      dataDecls: state.ctx.dataDecls,
      metas: state.ctx.metas,
      topBindings: state.ctx.env.topBindings,
    );
    if (domConv is ConvMismatch) {
      throw MatchFamilyDomainMismatch(
        scrutineeData.name,
        expr.span,
        indexCount: indexCount,
      );
    }
    // The lambda's innermost codomain holds the body's sort. Open it at
    // a fresh neutral for the scrutinee binder; the sort does not
    // depend on the scrutinee value.
    final sortV = eval(
      curType.codomain.body,
      curType.codomain.env.extend(VNeutral(NVar(level + indexCount))),
    );
    if (sortV is VProp || sortV is VSProp) {
      familyRecursor = '${scrutineeData.name}.ind';
      // A Prop-sorted data type has no separate `.ind`; its `.rec`
      // already carries the Prop motive.
      if (state.topEnv.indexOfFromEnd(familyRecursor) < 0) {
        familyRecursor = '${scrutineeData.name}.rec';
      }
    } else if (sortV is VType) {
      if (scrutineeData.sort is TProp || scrutineeData.sort is TSProp) {
        throw MatchFamilySortUnsupported(scrutineeData.name, expr.span);
      }
      familyRecursor = '${scrutineeData.name}.rec';
    } else {
      throw MatchFamilySortUnsupported(scrutineeData.name, expr.span);
    }
    if (state.topEnv.indexOfFromEnd(familyRecursor) < 0) {
      throw MatchFamilyNoRecursor(
        scrutineeData.name,
        familyRecursor,
        expr.span,
      );
    }
    familyV = eval(familyT, state.ctx.env);
  } else {
    motiveT = match.motive == null ? null : _inferExpr(state, match.motive!).$1;
  }

  // Non-family arms are checked against the same per-arm refined type the
  // kernel re-checks: in check mode that is the expected type; for an
  // explicit constant/Pi `returning` clause in infer mode it is the
  // evaluated motive, matching the kernel's `_Infer(TMatch)` re-dispatch
  // as a check against the motive.
  final Value? armCheckExpected =
      familyMode
          ? null
          : (expected ??
              (motiveT == null ? null : eval(motiveT, state.ctx.env)));

  // Validate ctor arms: each ctor must belong to scrutineeData, arity
  // must match, no duplicates. Track the first span per ctor for
  // duplicate reporting.
  final caseTerms = <TMatchCase>[];
  final familyMethods = <String, Term>{};
  final seenCtors = <String, DoxaSpan>{};
  var hasWildcard = false;

  for (final arm in match.cases) {
    switch (arm) {
      case SMatchCase():
        // Resolve the arm against the scrutinee's own data type first, so
        // a name shared by several data types (for example a generated
        // product `mk`) selects the scrutinee's constructor. A non-data
        // scrutinee keeps the registry-wide lookup.
        final ctor =
            (scrutineeData != null
                ? state.topEnv.lookupCtor(scrutineeData.name, arm.ctor)
                : null) ??
            _lookupCtorAnywhere(state.topEnv, arm.ctor);
        if (ctor == null) {
          throw UnknownCtorInMatch(arm.ctor, arm.span);
        }
        if (scrutineeData != null && ctor.dataName != scrutineeData.name) {
          throw CtorMismatchInMatch(
            arm.ctor,
            ctor.dataName,
            scrutineeData.name,
            arm.span,
          );
        }
        // If we had no scrutineeData from a prior arm, set it now.
        scrutineeData ??= state.topEnv.lookupData(ctor.dataName);
        // A family arm binds the constructor arguments and, optionally,
        // one induction hypothesis per direct recursive argument after
        // them. `case vcons n a rest ih => ...` names the hypothesis;
        // `case vcons n a rest => ...` leaves it anonymous. A
        // non-family arm binds only the constructor arguments.
        final argCount = ctor.args.length;
        final ihPositions = <int>[
          if (familyMode)
            for (var j = 0; j < argCount; j++)
              if (_isRecursiveCtorArg(scrutineeData!.name, ctor.args[j].type))
                j,
        ];
        final namedIh =
            familyMode &&
            ihPositions.isNotEmpty &&
            arm.binders.length == argCount + ihPositions.length;
        if (arm.binders.length != argCount && !namedIh) {
          throw MatchArmArityMismatch(
            arm.ctor,
            arm.binders.length,
            argCount,
            arm.span,
            ihCount: familyMode ? ihPositions.length : 0,
          );
        }
        if (seenCtors.containsKey(arm.ctor)) {
          throw DuplicateMatchCase(arm.ctor, seenCtors[arm.ctor]!, arm.span);
        }
        seenCtors[arm.ctor] = arm.span;
        // Elaborate body under state extended with arm binders. Each
        // binder's name is the user's source name (or "_" for
        // wildcards). Push left-to-right so the innermost binder
        // (TBound(0)) corresponds to the LAST arm binder, matching
        // the eval-time env-extension discipline.
        //
        // In check-mode entry (expected != null, paramsV available),
        // push REAL ctor-arg types (evaluated under paramsV + prior
        // arg neutrals) so the arm body's local binders have their
        // proper types in Ctx; body is then checked against a per-arm
        // refined expected type.
        //
        // In infer-mode (expected == null or scrutinee not well-
        // typed enough to extract params), fall back to the unknown
        // marker and infer-mode body elaboration.
        var armState = state;
        // Family-lowering bookkeeping: the lambda domain terms and
        // names in push order (constructor arguments, then induction
        // hypotheses), and the neutral value of each constructor
        // argument. The method term wraps `bodyT` in these binders.
        final familyBinders = <(String?, Term)>[];
        final familyArgNeutrals = <Value>[];
        // The declared type of each constructor argument under the plain
        // telescope (parameters plus prior argument neutrals). The
        // induction-hypothesis indices are read from these types, not
        // from the enriched types that specialize a wildcard index.
        final ctorArgTypesV = <Value>[];
        // The telescope env built alongside the arm binders: params
        // (innermost-first) followed by one fresh neutral per ctor arg,
        // at the extending ctx levels. Mirrors `_checkMatchArmStep`'s
        // `teleEnv`, and is reused below to drive per-arm index
        // refinement. Null when paramsV is unavailable (infer-mode entry
        // or an under-applied scrutinee type).
        //
        // For ARG TYPE COMPUTATION we build a parallel enriched teleEnv
        // that replaces selected neutrals with actual scrutinee index
        // values.  A ctor arg gets the enriched value only when its
        // TBound reference appears as the function head of a TApp in a
        // subsequent arg type term (e.g. `R` in `R y x` inside `f`'s
        // type for `accIntro`).  Named data-constructor arguments
        // (`n` in `Lt n m`) keep their neutral so the pattern binder
        // retains its own de-Bruijn identity.
        //
        // The standard armTeleEnv (all neutrals) is preserved for the
        // index refinement in `refineMatchArmExpected`.
        Env? armTeleEnv;
        if (paramsV != null) {
          // Determine which ctor args need actual index values.
          final argToIndexValue = <int, Value>{};
          if (scrutineeAllArgs != null && scrutineeData != null) {
            final paramCount = scrutineeData.params.length;
            if (scrutineeAllArgs.length > paramCount) {
              final indexValues = scrutineeAllArgs.sublist(paramCount);
              final argCount = ctor.args.length;
              for (
                var pos = 0;
                pos < ctor.resultIndices.length && pos < indexValues.length;
                pos++
              ) {
                final idxTerm = ctor.resultIndices[pos];
                if (idxTerm is TBound) {
                  final argIdx = argCount - 1 - idxTerm.index;
                  if (argIdx >= 0 && argIdx < argCount) {
                    argToIndexValue[argIdx] = indexValues[pos];
                  }
                }
              }
            }
          }
          // WILDCARD binders (`_`) get the enriched scrutinee index
          // value (they have no pattern-identity to preserve, e.g.
          // `accIntro _ _ f`).  NAMED binders keep their neutral
          // (e.g. `y_` in `lt_trans y_ ...`), since substituting the
          // scrutinee's index value would alias the pattern binder
          // with a different variable at a different de-Bruijn level.
          final argNeedsEnrichment = <int>{};
          for (var j = 0; j < ctor.args.length; j++) {
            if (argToIndexValue.containsKey(j) && arm.binders[j] == '_') {
              argNeedsEnrichment.add(j);
            }
          }
          // Seed with the state's registries: the ctor's arg types and
          // result indices may reference top-level bindings (an index
          // expression like `plus n m`), which `eval` resolves through
          // `TTop`. A bare `ENil` aborts on those.
          Env teleEnv = ENil.withRegistries(
            dataDecls: state.ctx.env.dataDecls,
            topBindings: state.ctx.env.topBindings,
          );
          Env enrichedTeleEnv = teleEnv;
          for (var i = 0; i < paramsV.length; i++) {
            teleEnv = teleEnv.extend(paramsV[i]);
            enrichedTeleEnv = enrichedTeleEnv.extend(paramsV[i]);
          }
          for (var j = 0; j < ctor.args.length; j++) {
            // The declared argument type under the plain telescope. The
            // family method is generic over the constructor arguments,
            // so its binders carry this type.
            final plainArgTypeV = eval(ctor.args[j].type, teleEnv);
            ctorArgTypesV.add(plainArgTypeV);
            // For TMatch arms an argument type is computed under the
            // enriched env so that closure-bound index values β-reduce
            // properly. A wildcard index binder is replaced by the
            // scrutinee's actual index, which is right for a TMatch arm
            // but would make a family method depend on an outer index
            // the recursor does not bind.
            final argTypeV =
                familyMode
                    ? plainArgTypeV
                    : eval(ctor.args[j].type, enrichedTeleEnv);
            armState = armState.push(arm.binders[j], argTypeV);
            final neutral = VNeutral(NVar(armState.ctx.level - 1));
            if (familyMode) {
              familyBinders.add((
                arm.binders[j] == '_' ? null : arm.binders[j],
                quote(armState.ctx.level - 1, argTypeV),
              ));
              familyArgNeutrals.add(neutral);
            }
            teleEnv = teleEnv.extend(neutral);
            enrichedTeleEnv = enrichedTeleEnv.extend(
              argNeedsEnrichment.contains(j) ? argToIndexValue[j]! : neutral,
            );
          }
          armTeleEnv = teleEnv;
        } else {
          // Infer-mode entry: the scrutinee's type is too weak to
          // recover the ctor argument types, so the arm binders carry
          // the unknown marker rather than a fake `Type 0`.
          for (final b in arm.binders) {
            armState = armState.push(b, const VUnknown());
          }
        }

        // Family lowering: refine existing binder types that reference the
        // scrutinee variable. When the scrutinee is a neutral NVar,
        // substitute it with the parameterized constructor result value in
        // all binder types so that hypothesis types (e.g.
        // `h: Eq Bool (even n) true_`) are refined per arm (e.g. to
        // `Eq Bool (even (succ k)) true_` in the succ arm). Non-family
        // TMatch arms use the kernel's shared simultaneous refinement below.
        //
        // We eval scrutineeT (not scrutineeV from _inferExpr) because
        // _inferExpr returns the TYPE for local variables, not the
        // binder value. Evaluating the term in the state env gives us
        // the actual binder value (VNeutral(NVar(level))).
        if (familyMode && scrutineeData != null) {
          final scrutineeValue = eval(scrutineeT, state.ctx.env);
          if (scrutineeValue is VNeutral && scrutineeValue.neutral is NVar) {
            final scrutLevel = (scrutineeValue.neutral as NVar).level;
            final ctorArgs = <Value>[
              for (var k = 0; k < ctor.args.length; k++)
                VNeutral(NVar(armState.ctx.level - ctor.args.length + k)),
            ];
            final ctorResultV = VConstr(scrutineeData.name, ctor.name, [
              ...?paramsV,
              ...ctorArgs,
            ]);
            final substitutedCtx = substNVarInCtx(
              armState.ctx,
              scrutLevel,
              ctorResultV,
              armState.ctx.level,
              armState.ctx.env,
            );
            armState = _ElabState(
              armState.topEnv,
              substitutedCtx,
              armState.names,
              instanceScope: armState.instanceScope,
              recursiveBlockMembers: armState.recursiveBlockMembers,
              recursiveOwner: armState.recursiveOwner,
            );
          }
        }

        // Family motive: the arm is checked against `P` at the
        // constructor's result indices and the constructor value. Each
        // recursive argument supplies an induction-hypothesis binder,
        // which the source may name after the constructor arguments.
        Value? familyArmExpected;
        if (familyMode) {
          final paramCount = scrutineeData!.params.length;
          var motiveAtCtor = familyV!;
          for (final idxTerm in ctor.resultIndices) {
            motiveAtCtor = apply(motiveAtCtor, eval(idxTerm, armTeleEnv!));
          }
          final ctorValue = VConstr(scrutineeData.name, ctor.name, [
            ...?paramsV,
            ...familyArgNeutrals,
          ]);
          familyArmExpected = apply(motiveAtCtor, ctorValue);
          // `apply` leaves the β-redex delayed, and the family body
          // carries solved metavariables for its implicit arguments.
          // Force and inline them so the arm body enters check mode
          // against a canonical type and the named hypothesis matches
          // the goal structurally.
          Value normalizeFamily(Value v) {
            final term = quote(armState.ctx.level, v);
            final metas = state.ctx.metas;
            final inlined =
                metas == null
                    ? term
                    : inlineSolvedMetas(
                      term,
                      metas,
                      outerDepth: armState.ctx.level,
                    );
            return eval(inlined, armState.ctx.env);
          }

          familyArmExpected = normalizeFamily(familyArmExpected);
          final used = <String>{...arm.binders, ..._surfaceNames(arm.body)};
          final ihStart = ctor.args.length;
          var ihIdx = 0;
          for (var j = 0; j < ctor.args.length; j++) {
            final arg = ctor.args[j];
            if (!_isRecursiveCtorArg(scrutineeData.name, arg.type)) {
              continue;
            }
            // The hypothesis is the family at the recursive argument's
            // own indices and the argument itself. A direct recursive
            // argument evaluates to the data type applied to its
            // parameters and indices. A function-typed recursive
            // argument takes the Pi-chain hypothesis the kernel's
            // method type requires: the same Pi chain with codomain
            // `P (codomain indices) (f x1 ... xk)`.
            final argTypeV = ctorArgTypesV[j];
            final Value ihTypeV;
            final piIh =
                argTypeV is VPi
                    ? piChainIhType(
                      argTypeV,
                      motive: familyV,
                      arg: familyArgNeutrals[j],
                      dataName: scrutineeData.name,
                      paramCount: paramCount,
                      level: armState.ctx.level,
                      env: armState.ctx.env,
                    )
                    : null;
            if (piIh != null) {
              ihTypeV = normalizeFamily(piIh);
            } else {
              var directV = familyV;
              if (argTypeV is VData && argTypeV.name == scrutineeData.name) {
                for (final idx in argTypeV.args.sublist(paramCount)) {
                  directV = apply(directV, idx);
                }
              }
              ihTypeV = normalizeFamily(apply(directV, familyArgNeutrals[j]));
            }
            final String ihBinder;
            final String? ihLamName;
            if (namedIh) {
              ihBinder = arm.binders[ihStart + ihIdx];
              ihLamName = ihBinder == '_' ? null : ihBinder;
            } else {
              ihBinder = _freshSurfaceName('__match_ih', used);
              ihLamName = ihBinder;
            }
            used.add(ihBinder);
            familyBinders.add((ihLamName, quote(armState.ctx.level, ihTypeV)));
            armState = armState.push(ihBinder, ihTypeV);
            ihIdx++;
          }
        }

        // Non-family TMatch arms: refine the expected type and arm context
        // together with the kernel's shared simultaneous substitution. The
        // substitution maps outer scrutinee index variables to the
        // constructor's result indices, refines data parameter values and
        // arm binder types under that index map, and replaces the scrutinee
        // variable with the constructor value carrying the refined
        // parameters, for indexed and non-indexed data alike. This also
        // rebuilds outer binder types so local hypotheses that mention the
        // scrutinee or a refined index see the arm's types, and refines
        // Pi-returning expected types at the arm binder.
        //
        // When refinement isn't possible (no expected type, or paramsV
        // unavailable so no teleEnv was built) we fall back to infer-mode
        // elaboration and let the kernel do the check.
        Value? armExpected;
        var checkArmExpected = false;
        if (!familyMode) {
          if (scrutineeData != null &&
              paramsV != null &&
              armTeleEnv != null &&
              scrutineeAllArgs != null) {
            final paramCount = scrutineeData.params.length;
            final scrutineeIndicesV =
                scrutineeAllArgs.length > paramCount
                    ? scrutineeAllArgs.sublist(paramCount)
                    : const <Value>[];
            final scrutineeValue = eval(scrutineeT, state.ctx.env);
            final refineExpected = armCheckExpected != null;
            final refined = refineMatchArmExpected(
              ctx: state.ctx,
              armCtx: armState.ctx,
              expected: refineExpected ? armCheckExpected : null,
              dataName: scrutineeData.name,
              ctorName: ctor.name,
              nBinders: arm.binders.length,
              binderNames: arm.binders,
              paramsV: paramsV,
              scrutineeValue: scrutineeValue,
              scrutineeIndicesV: scrutineeIndicesV,
              ctorResultIndexTerms: ctor.resultIndices,
              teleEnv: armTeleEnv,
            );
            armState = _ElabState(
              armState.topEnv,
              refined.armCtx,
              armState.names,
              instanceScope: armState.instanceScope,
              recursiveBlockMembers: armState.recursiveBlockMembers,
              recursiveOwner: armState.recursiveOwner,
            );
            armExpected = refined.expected;
            checkArmExpected = refineExpected;
          } else if (armCheckExpected != null &&
              scrutineeData != null &&
              scrutineeData.indices.isEmpty) {
            armExpected = armCheckExpected;
            checkArmExpected = true;
          }
        }

        // Elaborate the arm body. When the match has an expected type we
        // elaborate the body in CHECK mode against the arm's result type,
        // propagating the expected type into leaf positions needed for bare
        // nullary constructors whose type parameter is implicit
        // (`case none => none`, or `case vnil => vnil` in an indexed
        // family).
        final Term bodyT;
        if (familyMode) {
          bodyT = _checkExpr(armState, arm.body, familyArmExpected!);
        } else if (checkArmExpected) {
          bodyT = _checkExpr(armState, arm.body, armExpected!);
        } else {
          bodyT = _inferExpr(armState, arm.body).$1;
        }

        caseTerms.add(
          TMatchCase(arm.ctor, arm.binders.length, bodyT, [
            for (final b in arm.binders) b == '_' ? null : b,
          ], span: arm.span),
        );
        if (familyMode) {
          var method = bodyT;
          for (final b in familyBinders.reversed) {
            method = TLam(b.$2, method, name: b.$1);
          }
          familyMethods[arm.ctor] = method;
        }

      case SWildcardCase():
        if (familyMode) {
          // A wildcard carries no constructor shape, so the first slice
          // cannot give it a recursor method.
          throw MatchFamilyWildcard(arm.span);
        }
        hasWildcard = true;
        // Same reasoning as ctor arms: elab-time infers, kernel-time
        // checks with refinement (wildcards unify with no ctor, so
        // there's no refinement, but `_checkMatchArmStep` still
        // routes wildcard arms through the check-mode path).
        final bodyT = _inferExpr(state, arm.body).$1;
        caseTerms.add(
          TMatchCase('', 0, bodyT, const <String?>[], span: arm.span),
        );
    }
  }

  // Coverage check. Two regimes:
  //
  //   * Non-indexed data (scrutineeData.indices is empty): elab-time
  //     syntactic coverage. Every ctor must appear in `seenCtors` OR
  //     a wildcard is present. Failure raises `NonExhaustiveMatch`
  //     eagerly. This is exhaustive because no ctor can be made
  //     unreachable without indices.
  //
  //   * Indexed data (scrutineeData.indices not empty): defer coverage
  //     to the checker. A ctor can be unreachable when its
  //     `resultIndices` clash with the scrutinee's actual indices
  //     (e.g. `vnil : Vec[A] zero` is unreachable when matching on
  //     `Vec[A] (succ n)` because `zero` ≠ `succ _`). Elab doesn't
  //     know the scrutinee's indices, only the checker does.
  //     `IndexedMatchNotExhaustive` fires there if any uncovered
  //     ctor is actually reachable.
  //
  // If scrutineeData is null (wildcard-only + explicit motive),
  // coverage is implicitly satisfied by the wildcard.
  final isIndexed = scrutineeData != null && scrutineeData.indices.isNotEmpty;
  if (scrutineeData != null && !hasWildcard && !isIndexed) {
    final missing = <String>[];
    for (final c in scrutineeData.ctors) {
      if (!seenCtors.containsKey(c.name)) missing.add(c.name);
    }
    if (missing.isNotEmpty) {
      throw NonExhaustiveMatch(scrutineeData.name, missing, expr.span);
    }
  }

  if (familyMode) {
    // Lower to the data type's recursor: `T.rec`/`T.ind` parameters, the
    // family, the scrutinee's indices, one method per constructor in
    // declaration order, then the scrutinee. The kernel's independent
    // check re-verifies the application; this construct is an ordinary
    // term, not a TMatch.
    Term app = TTop(familyRecursor!);
    for (final p in paramsV!) {
      app = TApp(app, quote(state.ctx.level, p));
    }
    app = TApp(app, familyT!);
    // `synthRecursorType` wraps the indices between the motive and the
    // methods, so an indexed recursor takes them there. A non-indexed
    // recursor has no such binders and the application is unchanged.
    final indexCount = scrutineeData!.indices.length;
    if (indexCount > 0) {
      final scrutineeIndicesV = scrutineeAllArgs!.sublist(
        scrutineeData.params.length,
      );
      for (final idx in scrutineeIndicesV) {
        app = TApp(app, quote(state.ctx.level, idx));
      }
    }
    for (final c in scrutineeData.ctors) {
      final method = familyMethods[c.name];
      if (method == null) {
        throw NonExhaustiveMatch(scrutineeData.name, [c.name], expr.span);
      }
      app = TApp(app, method);
    }
    app = TApp(app, scrutineeT);
    return app;
  }

  return TMatch(scrutineeT, motiveT, caseTerms);
}

/// True iff [type] is a direct recursive occurrence of [dataName],
/// mirroring the kernel's recursor-method IH test: peel Pi domains and
/// inspect the codomain head.
bool _isRecursiveCtorArg(String dataName, Term type) {
  var t = type;
  while (t is TPi) {
    t = t.codomain;
  }
  return t is TData && t.name == dataName;
}

/// Look up a ctor by name anywhere in [topEnv]'s registry.
///
/// Sum-form constructor names are globally unique, enforced at
/// `data`-decl time. A product-form record's generated `mk` is scoped to
/// its record and repeats across records, so this helper must not be used
/// to resolve a record constructor; a record's `mk` is reached through
/// its qualifier. For a name shared by generated record constructors the
/// first registry hit is returned.
CtorDecl? _lookupCtorAnywhere(TopEnv topEnv, String name) {
  for (final d in topEnv.dataDecls) {
    for (final c in d.ctors) {
      if (c.name == name) return c;
    }
  }
  return null;
}

/// If [expr] is a literal dotted-ident chain (e.g. `Nat.rec`,
/// `Map.Inner.foo`), return the flattened `"Nat.rec"` string.
/// Otherwise return null.
///
/// Used by dotted-name resolution in `_elabExpr`. Rejects dots on
/// non-ident qualifiers like `(f x).baz`, those would need UFCS /
/// method-call semantics, which are not supported.
String? _flattenDottedIdent(SExpr expr) {
  switch (expr.kind) {
    case SIdentKind(:final name):
      return name;
    case SDotKind(:final qualifier, :final name):
      final q = _flattenDottedIdent(qualifier);
      if (q == null) return null;
      return '$q.$name';
    case SAppKind(:final fn):
      // Type-applied qualifiers like `Acc[Nat].rec`: strip type args
      // and flatten to `Acc.rec` so the flat topBindings lookup works.
      return _flattenDottedIdent(fn);
    case SLevelAppKind(:final target):
      return _flattenDottedIdent(target);
    default:
      return null;
  }
}

/// The plain identifier at the head of an application or level application,
/// or null when the head is dotted or not a name.
String? _plainIdentName(SExpr expr) {
  switch (expr.kind) {
    case SIdentKind(:final name):
      return name;
    case SLevelAppKind(:final target):
      return _plainIdentName(target);
    default:
      return null;
  }
}

// ---------------------------------------------------------------------------
// Declaration elaboration
// ---------------------------------------------------------------------------

/// Inline solved metavariables into an inferred declaration type, and reject
/// a type that still mentions one.
///
/// An unannotated `val` or `type` has no declared type, so the type is
/// whatever [infer] returned. That term can mention metavariables the
/// elaborator allocated for inserted implicit arguments. The solved ones are
/// inlined here; the declaration's `MetaContext` is private to the
/// declaration, and a raw `TMeta(id)` stored in the environment would resolve
/// to a stuck neutral under the next declaration's fresh context.
///
/// A remaining metavariable is unsolved: no argument determined it, so the
/// declaration has no type the elaborator can determine. Report
/// [UnannotatedDeclIndeterminate] rather than store the id.
Term _inferredTypeTerm(
  Term type,
  MetaContext metas, {
  required String name,
  required DoxaSpan span,
}) {
  final inlined = inlineSolvedMetas(type, metas);
  final metaId = firstMetaIdIn(inlined);
  if (metaId != null) {
    final metaSpan = metas.lookup(metaId).span;
    final useSpan = metaSpan != null && !metaSpan.isSynthetic ? metaSpan : span;
    throw UnannotatedDeclIndeterminate(name, useSpan);
  }
  return inlined;
}

/// Elaborate a single declaration, producing a [TopBinding] to be added
/// to the running environment.
///
/// Raises [ReservedDeclarationName] when a top-level binding uses the
/// reserved name `mk`; raises [DuplicateDeclaration] if the name already
/// exists in [topEnv]; raises [UnresolvedName] on any free identifier in the
/// declaration's body that is neither locally bound nor a name defined
/// earlier in [topEnv].
DeclResult _elabDecl(
  TopEnv topEnv,
  SDecl decl, {
  List<ProofStateBlock>? proofStateSink,
  ForwardAttempt? forward,
}) {
  _checkReservedNames(decl);
  _checkDuplicate(topEnv, decl);
  final kind = decl.kind;
  // Per-declaration MetaContext, fresh per call: `insert'` and
  // downstream check-site insertion
  // allocate into this context; `checkDeclResult` installs it on
  // the check-time Ctx so the kernel's `_Infer(TMeta)` path
  // resolves solutions back to their solved terms.
  // Also enable semantic metadata collection.
  final metas =
      MetaContext()
        ..semInfos = <SemInfo>[]
        ..proofStateSink = proofStateSink;
  switch (kind) {
    case SValKind(:final name, :final type, :final body, :final levelParams):
      _validateLevelParams(metas, levelParams, decl.span);
      final Term bodyTerm;
      final Term typeTerm;
      if (type != null) {
        // Elaborate the declared type first, then elaborate the body in
        // CHECK mode against it. Threading the expected type into the
        // body lets the expected type reach leaf positions, e.g. a bare
        // nullary constructor whose type parameter is implicit
        // (`val xs: List[Nat] = nil`) solves its parameter from the
        // declared type.
        typeTerm = _elabExpr(topEnv, const _LocalNil(), type, metas: metas);
        final valState = _shimState(topEnv, const _LocalNil(), metas: metas);
        // Validate that the declared type is itself a well-formed type
        // (its own type is a sort) BEFORE checking the body against it.
        // This preserves the `NotAType` diagnostic for an ill-formed
        // declared type (e.g. `val bad: f -> Type = …` where `f` is not a
        // type): without this, the body's check would surface a less
        // precise `type mismatch` first.
        infer(valState.ctx, typeTerm);
        final expectedV = eval(typeTerm, valState.ctx.env);
        bodyTerm = _checkExpr(valState, body, expectedV);
      } else {
        // Infer-mode entry. The shim state carries the declaration's
        // MetaContext, so the metavariables the body allocates for its
        // inserted implicit arguments resolve at infer time.
        final valState = _shimState(topEnv, const _LocalNil(), metas: metas);
        var (inferredTerm, inferredType) = _inferExpr(valState, body);
        // An application can end on a trailing implicit binder, such as the
        // dictionary of `equals zero zero`. Infer mode does not consume it in
        // the application loop, so finish it here, exactly as
        // [elabExprWithType] does for an inferred expression. A bare
        // identifier keeps its full signature and a partial application keeps
        // the explicit Pi that remains.
        if (body.kind is SAppKind) {
          (inferredTerm, inferredType) = _insertImplicits(
            valState,
            inferredTerm,
            inferredType,
            body.span,
          );
        }
        bodyTerm = inferredTerm;
        final inferred = infer(valState.ctx, bodyTerm);
        typeTerm = _inferredTypeTerm(
          quote(topEnv.bindings.length, inferred),
          metas,
          name: name,
          span: decl.span,
        );
      }
      return (
        bindings: [
          TopBinding(
            name: name,
            type: typeTerm,
            term: bodyTerm,
            span: decl.span,
            isOpaque: kind.isOpaque,
            levelParams: levelParams,
          ),
        ],
        dataDecls: const <DataDecl>[],
        corecursiveGroup: null,
        metas: metas,
        prescopeBindings: false,
        classRegistry: const {},
        namespaceBindings: const {},
      );

    case STypeAliasKind(:final name, :final body, :final levelParams):
      _validateLevelParams(metas, levelParams, decl.span);
      final bodyTerm = _elabExpr(topEnv, const _LocalNil(), body, metas: metas);
      final inferred = infer(_ctxWithMetas(topEnv.toCtx(), metas), bodyTerm);
      final typeTerm = _inferredTypeTerm(
        quote(topEnv.bindings.length, inferred),
        metas,
        name: name,
        span: decl.span,
      );
      return (
        bindings: [
          TopBinding(
            name: name,
            type: typeTerm,
            term: bodyTerm,
            span: decl.span,
            levelParams: levelParams,
          ),
        ],
        dataDecls: const <DataDecl>[],
        corecursiveGroup: null,
        metas: metas,
        prescopeBindings: false,
        classRegistry: const {},
        namespaceBindings: const {},
      );

    case SFunKind():
      // A single `fun` is a 1-member mutual block. Delegate to
      // _elabFunBlock so the recursive / non-recursive split,
      // structural-recursion check, self-pre-registration, and
      // CorecursiveGroup emission all live in exactly one place.
      //
      // This is cheap: TTop(name) is position-independent, so
      // collapsing the single-fun path into
      // the block path costs nothing and removes the duplicated
      // synthetic pre-binding site.
      final blockResult = _elabFunBlock(topEnv, decl.span, [
        SFunBlockMember(kind, decl.span),
      ], metas: metas);
      return (
        bindings: blockResult.bindings,
        dataDecls: blockResult.dataDecls,
        corecursiveGroup:
            blockResult.group.members.isEmpty ? null : blockResult.group,
        metas: metas,
        prescopeBindings: blockResult.prescopeBindings,
        classRegistry: const {},
        namespaceBindings: const {},
      );

    case SDataKind(:final levelParams):
      // Elaborate the declaration into a DataDecl, and in the same
      // step produce the `T.rec` TopBinding (plus `T.rect` for Prop-
      // sorted singletons) so user code can reference the recursors
      // by name.
      _validateLevelParams(metas, levelParams, decl.span);
      // Data-declaration elaboration used to run without a MetaContext and
      // therefore emitted no semantic-info entries for type-level names.
      // Keep that behavior while supplying the context for level scopes and
      // level metavariables.
      final savedSemInfos = metas.semInfos;
      metas.semInfos = null;
      final DataDecl rawDataDecl;
      try {
        rawDataDecl = _elabData(topEnv, decl.span, kind, metas: metas);
      } finally {
        metas.semInfos = savedSemInfos;
      }
      // Constructor signatures can allocate level metavariables for
      // omitted level arguments. Solve them here and inline the solved
      // terms into the stored declaration before later declarations use
      // it. The same MetaContext is finalized again at the check
      // boundary; this call only settles what the data signature needs.
      _finalizeLevelMetas(metas, fallbackSpan: decl.span);
      final dataDecl = _inlineDataDecl(rawDataDecl, metas);
      final recBindings = _makeRecBindings(topEnv, dataDecl, decl.span);
      final nsNames = {
        for (final b in recBindings) b.name,
        for (final c in dataDecl.ctors) c.name,
      };
      return (
        bindings: recBindings,
        dataDecls: [dataDecl],
        corecursiveGroup: null,
        metas: metas,
        prescopeBindings: false,
        classRegistry: const {},
        namespaceBindings: {kind.name: nsNames},
      );

    case SDataBlockKind(:final members):
      // Mutual `data` block. Elaborate the
      // whole block in two passes; each member gets its own T.rec
      // binding (plus `T.rect` if applicable) spanned to the member
      // (not the whole block).
      final savedSemInfos = metas.semInfos;
      metas.semInfos = null;
      final List<DataDecl> rawDataDecls;
      try {
        rawDataDecls = _elabDataBlock(topEnv, decl.span, members, metas: metas);
      } finally {
        metas.semInfos = savedSemInfos;
      }
      _finalizeLevelMetas(metas, fallbackSpan: decl.span);
      final dataDecls = [
        for (final d in rawDataDecls) _inlineDataDecl(d, metas),
      ];
      final recBindings = [
        // Each recursor binding gets its parent data decl's span
        // (which is the member's span, not the block's) so
        // diagnostics on a recursor cite its own data.
        for (final d in dataDecls)
          ..._makeRecBindings(topEnv, d, d.span, block: dataDecls),
        // Combined block heads follow the per-member bindings. They
        // are emitted only for the first slice (two members, no
        // parameters, no indices); every other block keeps just the
        // per-member heads above.
        ..._makeBlockRecBindings(topEnv, dataDecls),
      ];
      return (
        bindings: recBindings,
        dataDecls: dataDecls,
        corecursiveGroup: null,
        metas: metas,
        prescopeBindings: false,
        classRegistry: const {},
        namespaceBindings: {
          for (final d in dataDecls)
            d.name: {
              for (final b in _makeRecBindings(
                topEnv,
                d,
                d.span,
                block: dataDecls,
              ))
                b.name,
              for (final c in d.ctors) c.name,
            },
        },
      );

    case SImportKind(:final path, :final importedNames, :final alias):
      return _processImport(
        topEnv,
        path,
        decl.span,
        importedNames: importedNames,
        alias: alias,
      );

    case SFunBlockKind(:final members):
      // Mutual `fun ... and ...` block. The block-level _elabFunBlock
      // handles duplicate detection, structural-recursion check,
      // two-pass elaboration, and produces the CorecursiveGroup
      // describing the atomic scoping unit. When the block is actually
      // non-recursive (members don't reference each other), the group
      // is empty and we emit null so the CLI falls back to per-binding
      // check.
      final blockResult = _elabFunBlock(
        topEnv,
        decl.span,
        members,
        metas: metas,
      );
      return (
        bindings: blockResult.bindings,
        dataDecls: blockResult.dataDecls,
        corecursiveGroup:
            blockResult.group.members.isEmpty ? null : blockResult.group,
        metas: metas,
        prescopeBindings: blockResult.prescopeBindings,
        classRegistry: const {},
        namespaceBindings: const {},
      );

    case STypeclassKind(
      :final name,
      :final typeParams,
      :final methods,
      :final superclasses,
      :final levelParams,
    ):
      _validateLevelParams(metas, levelParams, decl.span);
      return _elabTypeclass(
        topEnv,
        decl.span,
        name,
        typeParams,
        methods,
        superclasses,
        levelParams: levelParams,
        metas: metas,
        forward: forward,
      );

    case SImplKind(
      :final typeParams,
      :final typeclassRef,
      :final members,
      :final levelParams,
    ):
      _validateLevelParams(metas, levelParams, decl.span);
      return _elabImpl(
        topEnv,
        decl.span,
        typeParams,
        typeclassRef,
        members,
        levelParams: levelParams,
        metas: metas,
        forward: forward,
      );
  }
}

/// The field name of the first embedded superclass dictionary in a class's
/// constructor. Internal; no public projection is generated for it.
const _superclassField = '_super';

/// The dictionary field name for the direct superclass at [index]:
/// `_super` for the first and `_super2`, `_super3`, ... for later ones.
String _superclassFieldName(int index) =>
    index == 0 ? _superclassField : '$_superclassField${index + 1}';

/// Build the applied class type `C[P1, ..., Pn]` from identifier
/// references to the class's parameters.
SExpr _classApplication(
  String className,
  List<String> paramNames, {
  List<String> levelParams = const <String>[],
}) {
  const span = DoxaSpan.synthetic;
  SExpr result = SExpr(SIdentKind(className), span);
  if (levelParams.isNotEmpty) {
    result = SExpr(
      SLevelAppKind(result, [for (final name in levelParams) SLevelVar(name)]),
      span,
    );
  }
  for (final p in paramNames) {
    result = SExpr(SAppKind(result, SExpr(SIdentKind(p), span)), span);
  }
  return result;
}

/// Peel a method's surface Pi chain into an ordered binder list plus its
/// result type. Anonymous binders are named `_argN` so the generated
/// projection can refer to them.
(List<_FunBinder>, SExpr) _peelMethodType(SExpr type) {
  final binders = <_FunBinder>[];
  var cursor = type;
  while (cursor.kind is SPiKind) {
    final pi = cursor.kind as SPiKind;
    binders.add(
      _FunBinder(
        pi.param ?? '_arg${binders.length}',
        pi.domain,
        pi.icit,
        pi.paramSpan,
      ),
    );
    cursor = pi.codomain;
  }
  return (binders, cursor);
}

/// Render a class reference for diagnostics.
String _classRefName(SExpr ref) => switch (ref.kind) {
  SIdentKind(:final name) => name,
  SLevelAppKind(:final target) => _classRefName(target),
  SAppKind(:final fn) => _classRefName(fn),
  SDotKind(:final qualifier, :final name) =>
    '${_classRefName(qualifier)}.$name',
  _ => '<expression>',
};

/// Elaborate a `typeclass` declaration into a dictionary data type and one
/// projection per method.
///
/// `typeclass Eqb[A: Type] { fun equals(x: A, y: A): Bool }` produces
///
/// ```
/// data Eqb[A: Type] : Type {
///   mkEqb: (equals: (x: A) -> (y: A) -> Bool) -> Eqb A;
/// }
/// ```
///
/// plus a projection
/// `equals : {A: Type} -> (x: A) -> (y: A) -> {inst: Eqb A} -> Bool`
/// whose body applies the dictionary field. The projections are ordinary
/// top-level bindings, so imports and the checker treat them as such.
///
/// The dictionary type is an ordinary inductive: one constructor, one
/// field per method, no indices. `inst.method` therefore projects with the
/// existing record machinery, and no kernel term form is added.
DeclResult _elabTypeclass(
  TopEnv topEnv,
  DoxaSpan span,
  String name,
  List<(String, SExpr?)> typeParams,
  List<SClassMethod> methods,
  List<SExpr> superclasses, {
  List<String> levelParams = const <String>[],
  MetaContext? metas,
  ForwardAttempt? forward,
}) {
  _validateLevelParams(metas, levelParams, span);
  for (final method in methods) {
    if (method.levelParams.isNotEmpty) {
      throw UnexpectedLevelParams(
        '$name.${method.name}',
        method.type?.span ?? span,
      );
    }
  }
  final paramNames = [for (final tp in typeParams) tp.$1];
  final parameterSet = paramNames.toSet();
  final parentEntries = <SuperclassInfo>[];
  final seenParentClasses = <String>{};
  final parentBinders = <_FunBinder>[
    for (final tp in typeParams)
      _FunBinder(
        tp.$1,
        tp.$2 ?? const SExpr(STypeKind(null), DoxaSpan.synthetic),
        Icit.implicit,
      ),
  ];
  for (var parentIndex = 0; parentIndex < superclasses.length; parentIndex++) {
    final superclassRef = superclasses[parentIndex];
    final (parentName, parentArgs) = _typeclassRefSpine(superclassRef);
    final parentInfo = topEnv.classRegistry[parentName];
    if (parentInfo == null) {
      if (forward != null && forward.candidateClasses.contains(parentName)) {
        throw DeferredForwardDependency(parentName, superclassRef.span);
      }
      throw UnknownTypeclass(parentName, superclassRef.span);
    }
    if (parentArgs.length != parentInfo.typeParams.length) {
      throw TypeclassArityMismatch(
        parentName,
        parentInfo.typeParams.length,
        parentArgs.length,
        superclassRef.span,
      );
    }
    if (!seenParentClasses.add(parentName)) {
      throw TypeclassUnsupported(
        superclassRef.span,
        reason: 'superclass "$parentName" is named more than once',
      );
    }
    final (parentState, _) = _pushBinders(
      _shimState(topEnv, const _LocalNil(), metas: metas),
      parentBinders,
    );
    final terms = <Term>[];
    for (final arg in parentArgs) {
      final (term, sort) = _inferExpr(parentState, arg);
      if (sort is! VType && sort is! VProp && sort is! VSProp) {
        throw NotAType(sort);
      }
      terms.add(
        metas != null
            ? inlineSolvedMetas(term, metas, outerDepth: parentState.ctx.level)
            : term,
      );
    }
    final patterns = <InstanceTargetPattern>[];
    for (var i = 0; i < terms.length; i++) {
      patterns.add(
        _buildInstanceTargetPattern(
          terms[i],
          totalBinders: parentState.ctx.level,
          parameterCount: paramNames.length,
          reject:
              (reason) =>
                  TypeclassUnsupported(superclassRef.span, reason: reason),
          targetLabel: 'the superclass "$parentName" argument ${i + 1}',
          parameterLabel: 'a class type parameter',
          parametersLabel: 'the class type parameters',
        ),
      );
    }
    final usedParameters = <int>{};
    for (final pattern in patterns) {
      _collectInstancePatternParameters(pattern, usedParameters);
    }
    for (var i = 0; i < paramNames.length; i++) {
      if (!usedParameters.contains(i)) {
        throw TypeclassUnsupported(
          superclassRef.span,
          reason:
              'the class parameter "${paramNames[i]}" does not appear in the '
              'superclass "$parentName"; search could not derive it',
        );
      }
    }
    final legacyParameters = <String>[];
    final seenLegacy = <String>{};
    var legacyPermutation = true;
    for (final arg in parentArgs) {
      final argName =
          arg.kind is SIdentKind ? (arg.kind as SIdentKind).name : null;
      if (argName == null ||
          !parameterSet.contains(argName) ||
          !seenLegacy.add(argName)) {
        legacyPermutation = false;
        break;
      }
      legacyParameters.add(argName);
    }
    parentEntries.add(
      SuperclassInfo(
        className: parentName,
        fieldName: _superclassFieldName(parentIndex),
        parameters:
            legacyPermutation && legacyParameters.length == paramNames.length
                ? legacyParameters
                : const <String>[],
        argumentTerms: terms,
        argumentPatterns: patterns,
        argumentExprs: parentArgs,
      ),
    );
  }
  final seenMethods = <String, DoxaSpan>{};
  for (final method in methods) {
    // The method signature carries a source span; fall back to the class
    // span only for a method without a type (a default-body form, which
    // is rejected below).
    final methodSpan = method.type?.span ?? span;
    if (seenMethods.containsKey(method.name)) {
      throw DuplicateDeclaration(
        method.name,
        seenMethods[method.name]!,
        methodSpan,
      );
    }
    seenMethods[method.name] = methodSpan;
    // Projections are class-qualified, so another class may declare the
    // same field name. Only the qualified name must be free.
    final qualifiedName = '$name.${method.name}';
    final existing = topEnv.spanOf(qualifiedName);
    if (existing != null) {
      throw DuplicateDeclaration(
        qualifiedName,
        existing,
        span,
        previousSource: _previousSource(topEnv, qualifiedName),
      );
    }
    if (method.type == null) {
      throw TypeclassUnsupported(
        span,
        reason: 'method "$name.${method.name}" has no type',
      );
    }
  }

  // Elaborate each default once, over the class type parameters, the direct
  // superclasses' methods in parent order, and the methods declared before
  // it. An instance applies the resulting closed function to its target
  // arguments, the parent method values in parent order, and the earlier
  // method values, so no self-referential dictionary is needed.
  final defaults = <String, Term>{};
  final hasDefault = methods.any((method) => method.defaultBody != null);
  if (hasDefault && parentEntries.isNotEmpty) {
    _validateDefaultParentMethods(topEnv, name, parentEntries, span);
  }
  final superclassMethodNames = <String>[];
  for (final entry in parentEntries) {
    final parentInfo = topEnv.classRegistry[entry.className];
    for (final parentMethod
        in parentInfo?.methods ?? const <(String, SExpr)>[]) {
      if (!superclassMethodNames.contains(parentMethod.$1)) {
        superclassMethodNames.add(parentMethod.$1);
      }
    }
  }
  for (var i = 0; i < methods.length; i++) {
    final method = methods[i];
    final body = method.defaultBody;
    if (body == null) continue;
    _rejectForwardDefaultReferences(
      body,
      methods,
      i,
      classTypeParams: paramNames,
      superclassMethods: superclassMethodNames,
    );
    final elaborated = _elaborateClassDefault(
      topEnv,
      typeParams,
      methods.sublist(0, i),
      method,
      superclasses: parentEntries,
      metas: metas,
    );
    // A default body may contain a `by` block, whose tactics allocate
    // metavariables. The class declaration's MetaContext is per
    // declaration; an instance later reuses this term under its own
    // context, so inline the solutions now.
    defaults[method.name] =
        metas == null ? elaborated : inlineSolvedMetas(elaborated, metas);
  }

  final fieldBinderNames = <String>[
    for (var i = 0; i < methods.length; i++)
      _dictionaryFieldBinder(methods[i].name, paramNames, methods),
  ];
  final renamedFields =
      <int>{
        for (var i = 0; i < methods.length; i++)
          if (fieldBinderNames[i] != methods[i].name) i,
      }.isNotEmpty;
  final resultType = _classApplication(
    name,
    paramNames,
    levelParams: levelParams,
  );
  var ctorType = resultType;
  for (var i = methods.length - 1; i >= 0; i--) {
    ctorType = SExpr(
      SPiKind(fieldBinderNames[i], methods[i].type!, ctorType),
      DoxaSpan.synthetic,
    );
  }
  for (var i = parentEntries.length - 1; i >= 0; i--) {
    ctorType = SExpr(
      SPiKind(parentEntries[i].fieldName, superclasses[i], ctorType),
      DoxaSpan.synthetic,
    );
  }
  final ctorDecl = SCtorDecl('mk$name', ctorType, DoxaSpan.synthetic);
  // A monomorphic class dictionary stays at Type 0. A class with level
  // parameters sorts at the maximum of those parameters, which is the
  // universe of its parameter types and of method fields built from them.
  SExpr classSort() {
    if (levelParams.isEmpty) {
      return const SExpr(STypeKind(null), DoxaSpan.synthetic);
    }
    SLevel level = SLevelVar(levelParams.first);
    for (var i = 1; i < levelParams.length; i++) {
      level = SLevelMax(level, SLevelVar(levelParams[i]));
    }
    return SExpr(STypeKind(null, levelExpr: level), DoxaSpan.synthetic);
  }

  final sDataKind = SDataKind(name, typeParams, classSort(), [
    ctorDecl,
  ], levelParams: levelParams);

  var dataDecl = _elabData(topEnv, span, sDataKind, metas: metas);
  if (renamedFields) {
    dataDecl = _renameDictionaryFields(
      dataDecl,
      methods,
      parentCount: parentEntries.length,
    );
  }

  // The projections mention the new dictionary type, so they elaborate
  // against an environment that already contains it.
  final scratch = TopEnv(
    topEnv.bindings,
    [...topEnv.dataDecls, dataDecl],
    topEnv.classRegistry,
    topEnv.namespaceBindings,
    topEnv.importState,
  );

  final methodInfos = <(String, SExpr)>[
    for (final method in methods) (method.name, method.type!),
  ];
  final classInfo = ClassInfo(
    className: name,
    typeParams: paramNames,
    methods: methodInfos,
    defaults: defaults,
    superclasses: parentEntries,
  );

  final projections = <TopBinding>[];
  // The class being declared is not registered yet, so install its
  // ClassInfo in the projection environment. A law projection whose
  // dictionary is a subclass needs it to derive the parent field.
  var projectionEnv = TopEnv(
    scratch.bindings,
    scratch.dataDecls,
    {...scratch.classRegistry, name: classInfo},
    scratch.namespaceBindings,
    scratch.importState,
  );
  for (final method in methods) {
    final (methodBinders, returnType) = _peelMethodType(method.type!);
    final usedNames = <String>{
      ...paramNames,
      for (final binder in methodBinders) binder.name,
    };
    var dictName = 'inst';
    for (var n = 1; usedNames.contains(dictName); n++) {
      dictName = 'inst$n';
    }
    final binders = <_FunBinder>[
      for (final tp in typeParams)
        _FunBinder(
          tp.$1,
          tp.$2 ?? const SExpr(STypeKind(null), DoxaSpan.synthetic),
          Icit.implicit,
        ),
      ...methodBinders,
      _FunBinder(
        dictName,
        _classApplication(name, paramNames, levelParams: levelParams),
        Icit.implicit,
      ),
    ];
    SExpr body = SExpr(
      SDotKind(SExpr(SIdentKind(dictName), DoxaSpan.synthetic), method.name),
      DoxaSpan.synthetic,
    );
    for (final binder in methodBinders) {
      body = SExpr(
        SAppKind(body, SExpr(SIdentKind(binder.name), DoxaSpan.synthetic)),
        DoxaSpan.synthetic,
      );
    }
    final projection = TopBinding(
      name: '$name.${method.name}',
      type: _buildFunType(
        projectionEnv,
        binders,
        returnType,
        metas: metas,
        currentClass: name,
      ),
      term: _buildFunBody(
        projectionEnv,
        binders,
        body,
        returnType,
        metas: metas,
        currentClass: name,
      ),
      span: span,
      levelParams: levelParams,
    );
    projections.add(projection);
    // A law's type may name an operation declared earlier in the class.
    // Make each finished projection visible to the later ones; a later
    // operation is not in this environment, so a forward reference fails.
    projectionEnv = TopEnv(
      [...projectionEnv.bindings, projection],
      projectionEnv.dataDecls,
      projectionEnv.classRegistry,
      projectionEnv.namespaceBindings,
      projectionEnv.importState,
    );
  }

  // Class field signatures can allocate level metavariables for omitted
  // level arguments (notably `Eq` over a class parameter). Finalize them
  // here and inline the solved levels into the stored dictionary
  // declaration, before the recursors are synthesized from it and before
  // later declarations reuse it under a fresh MetaContext.
  if (metas != null) {
    _finalizeLevelMetas(metas, fallbackSpan: span);
    dataDecl = _inlineDataDecl(dataDecl, metas);
  }
  final recEnv = TopEnv(
    scratch.bindings,
    [...topEnv.dataDecls, dataDecl],
    scratch.classRegistry,
    scratch.namespaceBindings,
    scratch.importState,
  );
  final recBindings = _makeRecBindings(recEnv, dataDecl, span);

  return (
    bindings: [...recBindings, ...projections],
    dataDecls: [dataDecl],
    corecursiveGroup: null,
    metas: metas,
    prescopeBindings: true,
    classRegistry: {name: classInfo},
    namespaceBindings: {
      name: {
        for (final binding in recBindings) binding.name,
        for (final ctor in dataDecl.ctors) ctor.name,
        for (final method in methods) method.name,
      },
    },
  );
}

/// Elaborate a class method's default body into a closed function.
///
/// The body is checked over the class type parameters, the direct
/// superclasses' methods in parent order, the methods declared before
/// [method], and [method]'s own parameters. The result is
/// `(A: Type) -> (parent methods in parent order) -> (earlier methods) ->
/// (method parameters) -> body`, so an instance can apply it to its target
/// arguments, the parent method values, and the earlier method values.
/// Nothing in the term refers to the dictionary being defined.
Term _elaborateClassDefault(
  TopEnv topEnv,
  List<(String, SExpr?)> typeParams,
  List<SClassMethod> earlierMethods,
  SClassMethod method, {
  List<SuperclassInfo> superclasses = const [],
  MetaContext? metas,
}) {
  var state = _shimState(topEnv, const _LocalNil(), metas: metas);
  final binders = <_FunBinder>[];
  final domains = <Term>[];

  final classBinders = <_FunBinder>[
    for (final tp in typeParams)
      _FunBinder(
        tp.$1,
        tp.$2 ?? const SExpr(STypeKind(null), DoxaSpan.synthetic),
        Icit.implicit,
      ),
  ];
  final (afterClass, classDomains) = _pushBinders(state, classBinders);
  state = afterClass;
  binders.addAll(classBinders);
  domains.addAll(classDomains);

  // Each direct parent dictionary embeds one field per parent method. Bind
  // each field as an explicit parameter, so a bare parent method name in
  // the default resolves to that parameter instead of a projection that
  // would need a parent dictionary in scope. The parent method types are
  // written in the parent's type parameter names; substitute the child's
  // parent argument expressions for those names before elaboration.
  for (final entry in superclasses) {
    final parentInfo = topEnv.classRegistry[entry.className];
    if (parentInfo == null) continue;
    final replacements = <String, SExpr>{
      for (var i = 0; i < parentInfo.typeParams.length; i++)
        parentInfo.typeParams[i]: entry.argumentExprs[i],
    };
    final parentBinders = <_FunBinder>[
      for (final parentMethod in parentInfo.methods)
        _FunBinder(
          parentMethod.$1,
          _substituteParentTypeParams(parentMethod.$2, replacements),
          Icit.explicit,
        ),
    ];
    final (afterParent, parentDomains) = _pushBinders(state, parentBinders);
    state = afterParent;
    binders.addAll(parentBinders);
    domains.addAll(parentDomains);
  }

  final earlierBinders = <_FunBinder>[
    for (final earlier in earlierMethods)
      _FunBinder(earlier.name, earlier.type!, Icit.explicit),
  ];
  final (afterEarlier, earlierDomains) = _pushBinders(state, earlierBinders);
  state = afterEarlier;
  binders.addAll(earlierBinders);
  domains.addAll(earlierDomains);

  final (params, returnType) = _peelMethodType(method.type!);
  final (afterParams, paramDomains) = _pushBinders(state, params);
  state = afterParams;
  binders.addAll(params);
  domains.addAll(paramDomains);

  final (returnT, _) = _inferExpr(state, returnType);
  final returnV = eval(returnT, state.ctx.env);
  final body = _checkExpr(state, method.defaultBody!, returnV);
  return _wrapLambdas(domains, binders, body);
}

/// Substitute the superclass type parameters in a parent method type.
///
/// [replacements] maps each parent type parameter name to the child class's
/// parent argument expression. Free occurrences of a parameter name are
/// replaced. A binder introduced by a Pi, lambda, let, match arm, or tactic
/// step shadows a same-named parameter from its scope on. A binder whose
/// name occurs free in an active replacement is renamed to a fresh name so
/// substitution does not capture it.
SExpr _substituteParentTypeParams(SExpr expr, Map<String, SExpr> replacements) {
  if (replacements.isEmpty) return expr;
  final replacementFree = <String, Set<String>>{
    for (final entry in replacements.entries)
      entry.key: _surfaceFreeNames(entry.value),
  };
  final used = <String>{};
  _collectAllSurfaceNames(expr, used);
  for (final replacement in replacements.values) {
    _collectAllSurfaceNames(replacement, used);
  }
  final state = _ParentSubstState(
    replacements: replacements,
    active: replacements.keys.toSet(),
    replacementFree: replacementFree,
    renames: const <String, String>{},
    used: used,
  );
  return state.walk(expr);
}

/// Free identifier names of a surface expression.
Set<String> _surfaceFreeNames(SExpr expr) {
  final names = <String>{};
  _forEachSurfaceIdent(expr, (name, _) => names.add(name));
  return names;
}

/// Every identifier or binder name appearing in a surface expression.
void _collectAllSurfaceNames(SExpr expr, Set<String> out) {
  switch (expr.kind) {
    case SIdentKind(:final name):
      out.add(name);
    case STypeKind() || SPropKind() || SSPropKind() || SCalcHoleKind():
      break;
    case SLevelAppKind(:final target):
      _collectAllSurfaceNames(target, out);
    case SDotKind(:final qualifier):
      _collectAllSurfaceNames(qualifier, out);
    case SAppKind(:final fn, :final arg):
      _collectAllSurfaceNames(fn, out);
      _collectAllSurfaceNames(arg, out);
    case SEqKind(:final lhs, :final rhs) || SAppendKind(:final lhs, :final rhs):
      _collectAllSurfaceNames(lhs, out);
      _collectAllSurfaceNames(rhs, out);
    case SLamKind(:final param, :final domain, :final body):
      out.add(param);
      if (domain != null) _collectAllSurfaceNames(domain, out);
      _collectAllSurfaceNames(body, out);
    case SPiKind(:final param, :final domain, :final codomain):
      if (param != null) out.add(param);
      _collectAllSurfaceNames(domain, out);
      _collectAllSurfaceNames(codomain, out);
    case SLetKind(:final param, :final domain, :final bound, :final body):
      out.add(param);
      if (domain != null) _collectAllSurfaceNames(domain, out);
      _collectAllSurfaceNames(bound, out);
      _collectAllSurfaceNames(body, out);
    case SMatchKind(:final scrutinee, :final motive, :final cases):
      _collectAllSurfaceNames(scrutinee, out);
      if (motive != null) _collectAllSurfaceNames(motive, out);
      for (final arm in cases) {
        if (arm is SMatchCase) out.addAll(arm.binders);
        _collectAllSurfaceNames(arm.body, out);
      }
    case SQuotKind(:final carrier, :final relation):
      _collectAllSurfaceNames(carrier, out);
      _collectAllSurfaceNames(relation, out);
    case SQuotMkKind(:final arg):
      _collectAllSurfaceNames(arg, out);
    case SQuotLiftKind(:final fn, :final proof):
      _collectAllSurfaceNames(fn, out);
      _collectAllSurfaceNames(proof, out);
    case SQuotSoundKind(:final proof):
      _collectAllSurfaceNames(proof, out);
    case SQuotIndKind(:final proof):
      _collectAllSurfaceNames(proof, out);
    case SCalcKind(:final steps):
      for (final step in steps) {
        _collectAllSurfaceNames(step.lhs, out);
        _collectAllSurfaceNames(step.rhs, out);
        _collectAllSurfaceNames(step.proof, out);
      }
    case SIntersectionKind(:final constraints):
      for (final constraint in constraints) {
        _collectAllSurfaceNames(constraint, out);
      }
    case SByKind(:final steps):
      for (final alternative in steps) {
        for (final step in alternative) {
          switch (step) {
            case STacticExact(:final expr) ||
                STacticApply(:final expr) ||
                STacticRewrite(:final expr):
              _collectAllSurfaceNames(expr, out);
            case STacticSimp(:final lemmas):
              for (final lemma in lemmas) {
                _collectAllSurfaceNames(lemma, out);
              }
            case STacticHave(:final name, :final type, :final proof):
              out.add(name);
              _collectAllSurfaceNames(type, out);
              if (proof != null) _collectAllSurfaceNames(proof, out);
            case STacticIntro(:final name):
              if (name != null) out.add(name);
            case STacticCases(:final name) ||
                STacticInduction(:final name) ||
                STacticRevert(:final name):
              out.add(name);
            case STacticRefl() ||
                STacticTrivial() ||
                STacticConstructor() ||
                STacticAuto() ||
                STacticOmega():
              break;
          }
        }
      }
  }
}

/// Substitution state for [_substituteParentTypeParams].
final class _ParentSubstState {
  final Map<String, SExpr> replacements;
  final Set<String> active;
  final Map<String, Set<String>> replacementFree;
  final Map<String, String> renames;
  final Set<String> used;

  const _ParentSubstState({
    required this.replacements,
    required this.active,
    required this.replacementFree,
    required this.renames,
    required this.used,
  });

  String _freshName(String base) {
    var index = 1;
    var candidate = '${base}_$index';
    while (used.contains(candidate)) {
      index++;
      candidate = '${base}_$index';
    }
    used.add(candidate);
    return candidate;
  }

  (String, _ParentSubstState) _enterBinder(String name) {
    final nextActive = Set<String>.of(active)..remove(name);
    final nextRenames = Map<String, String>.of(renames)..remove(name);
    var binderName = name;
    if (name != '_' &&
        nextActive.any(
          (String key) => replacementFree[key]?.contains(name) ?? false,
        )) {
      binderName = _freshName(name);
      nextRenames[name] = binderName;
    }
    return (
      binderName,
      _ParentSubstState(
        replacements: replacements,
        active: nextActive,
        replacementFree: replacementFree,
        renames: nextRenames,
        used: used,
      ),
    );
  }

  _ParentSubstState _shadowName(String name) {
    final nextActive = Set<String>.of(active)..remove(name);
    final nextRenames = Map<String, String>.of(renames)..remove(name);
    return _ParentSubstState(
      replacements: replacements,
      active: nextActive,
      replacementFree: replacementFree,
      renames: nextRenames,
      used: used,
    );
  }

  String _referencedName(String name) => renames[name] ?? name;

  SExpr walk(SExpr expr) {
    switch (expr.kind) {
      case SIdentKind(:final name):
        final renamed = renames[name];
        if (renamed != null) return SExpr(SIdentKind(renamed), expr.span);
        if (active.contains(name)) return replacements[name]!;
        return expr;
      case STypeKind() || SPropKind() || SSPropKind() || SCalcHoleKind():
        return expr;
      case SLevelAppKind(:final target, :final levels):
        return SExpr(SLevelAppKind(walk(target), levels), expr.span);
      case SDotKind(:final qualifier, :final name):
        return SExpr(SDotKind(walk(qualifier), name), expr.span);
      case SAppKind(:final fn, :final arg):
        return SExpr(SAppKind(walk(fn), walk(arg)), expr.span);
      case SEqKind(:final lhs, :final rhs):
        return SExpr(SEqKind(walk(lhs), walk(rhs)), expr.span);
      case SAppendKind(:final lhs, :final rhs):
        return SExpr(SAppendKind(walk(lhs), walk(rhs)), expr.span);
      case SLamKind(
        :final param,
        :final domain,
        :final body,
        :final icit,
        :final paramSpan,
      ):
        final newDomain = domain == null ? null : walk(domain);
        final (binder, bodyState) = _enterBinder(param);
        return SExpr(
          SLamKind(
            binder,
            newDomain,
            bodyState.walk(body),
            icit: icit,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SPiKind(
        :final param,
        :final domain,
        :final codomain,
        :final icit,
        :final paramSpan,
      ):
        final newDomain = walk(domain);
        if (param == null) {
          return SExpr(
            SPiKind(
              null,
              newDomain,
              walk(codomain),
              icit: icit,
              paramSpan: paramSpan,
            ),
            expr.span,
          );
        }
        final (binder, bodyState) = _enterBinder(param);
        return SExpr(
          SPiKind(
            binder,
            newDomain,
            bodyState.walk(codomain),
            icit: icit,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SLetKind(
        :final param,
        :final domain,
        :final bound,
        :final body,
        :final isRec,
        :final paramSpan,
      ):
        final newDomain = domain == null ? null : walk(domain);
        final (binder, bodyState) = _enterBinder(param);
        final newBound = isRec ? bodyState.walk(bound) : walk(bound);
        return SExpr(
          SLetKind(
            binder,
            newDomain,
            newBound,
            bodyState.walk(body),
            isRec: isRec,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        final newScrutinee = walk(scrutinee);
        final newMotive = motive == null ? null : walk(motive);
        final newCases = <SMatchCaseArm>[];
        for (final arm in cases) {
          switch (arm) {
            case SMatchCase(
              :final ctor,
              :final binders,
              :final body,
              :final span,
            ):
              var armState = this;
              final newBinders = <String>[];
              for (final binder in binders) {
                final (newBinder, next) = armState._enterBinder(binder);
                newBinders.add(newBinder);
                armState = next;
              }
              newCases.add(
                SMatchCase(ctor, newBinders, armState.walk(body), span),
              );
            case SWildcardCase(:final body, :final span):
              newCases.add(SWildcardCase(walk(body), span));
          }
        }
        return SExpr(SMatchKind(newScrutinee, newMotive, newCases), expr.span);
      case SQuotKind(:final carrier, :final relation):
        return SExpr(SQuotKind(walk(carrier), walk(relation)), expr.span);
      case SQuotMkKind(:final arg):
        return SExpr(SQuotMkKind(walk(arg)), expr.span);
      case SQuotLiftKind(:final fn, :final proof):
        return SExpr(SQuotLiftKind(walk(fn), walk(proof)), expr.span);
      case SQuotSoundKind(:final proof):
        return SExpr(SQuotSoundKind(walk(proof)), expr.span);
      case SQuotIndKind(:final proof):
        return SExpr(SQuotIndKind(walk(proof)), expr.span);
      case SCalcKind(:final steps):
        return SExpr(
          SCalcKind([
            for (final step in steps)
              SCalcStep(
                walk(step.lhs),
                walk(step.rhs),
                walk(step.proof),
                step.span,
              ),
          ]),
          expr.span,
        );
      case SIntersectionKind(:final constraints):
        return SExpr(
          SIntersectionKind([
            for (final constraint in constraints) walk(constraint),
          ]),
          expr.span,
        );
      case SByKind(:final steps):
        return SExpr(SByKind(_walkTactics(steps)), expr.span);
    }
  }

  List<List<STacticStep>> _walkTactics(List<List<STacticStep>> alternatives) {
    final result = <List<STacticStep>>[];
    for (final steps in alternatives) {
      var stepState = this;
      final newSteps = <STacticStep>[];
      for (final step in steps) {
        switch (step) {
          case STacticExact(:final expr):
            newSteps.add(STacticExact(stepState.walk(expr)));
          case STacticApply(:final expr):
            newSteps.add(STacticApply(stepState.walk(expr)));
          case STacticRewrite(:final expr):
            newSteps.add(STacticRewrite(stepState.walk(expr)));
          case STacticSimp(:final lemmas):
            newSteps.add(
              STacticSimp([for (final lemma in lemmas) stepState.walk(lemma)]),
            );
          case STacticHave(:final name, :final type, :final proof):
            final newType = stepState.walk(type);
            final newProof = proof == null ? null : stepState.walk(proof);
            final (binder, next) = stepState._enterBinder(name);
            newSteps.add(STacticHave(binder, newType, newProof));
            stepState = next;
          case STacticIntro(:final name):
            if (name == null) {
              newSteps.add(step);
            } else {
              final (binder, next) = stepState._enterBinder(name);
              newSteps.add(STacticIntro(binder));
              stepState = next;
            }
          case STacticCases(:final name):
            newSteps.add(STacticCases(stepState._referencedName(name)));
            stepState = stepState._shadowName(name);
          case STacticInduction(:final name):
            newSteps.add(STacticInduction(stepState._referencedName(name)));
            stepState = stepState._shadowName(name);
          case STacticRevert(:final name):
            newSteps.add(STacticRevert(stepState._referencedName(name)));
          case STacticRefl() ||
              STacticTrivial() ||
              STacticConstructor() ||
              STacticAuto() ||
              STacticOmega():
            newSteps.add(step);
        }
      }
      result.add(newSteps);
    }
    return result;
  }
}

/// Reject a default body that references the method itself or a later
/// method of its own class.
///
/// The encoding binds only the methods declared earlier, in order. A
/// forward reference would otherwise capture a same-named top-level
/// binding or be reported as an unrelated unresolved name; rejecting it
/// here names the restriction and the method. A parent method is also
/// bound, so a parent name is not a forward reference even when a later
/// own method shares it.
void _rejectForwardDefaultReferences(
  SExpr body,
  List<SClassMethod> methods,
  int currentIndex, {
  List<String> classTypeParams = const [],
  List<String> superclassMethods = const [],
}) {
  final indices = <String, int>{
    for (var i = 0; i < methods.length; i++) methods[i].name: i,
  };
  final (params, _) = _peelMethodType(methods[currentIndex].type!);
  _forEachSurfaceIdent(
    body,
    (name, span) {
      final index = indices[name];
      if (index != null && index >= currentIndex) {
        throw TypeclassUnsupported(
          span,
          reason:
              'the default body for "${methods[currentIndex].name}" may '
              'reference only methods declared earlier in the class; '
              '"$name" is declared at or after it',
        );
      }
    },
    bound: {
      // A class type parameter may share a name with a later method. The
      // parameter is the nearer binder, so it is not a forward reference.
      ...classTypeParams,
      // A parent method is an explicit parameter of the default, so it is
      // in scope even when a later own method shares its name.
      ...superclassMethods,
      for (final param in params) param.name,
    },
  );
}

/// Visit every free identifier in [expr], skipping names bound by a
/// lambda, Pi, let, match arm, or `by` tactic inside it.
void _forEachSurfaceIdent(
  SExpr expr,
  void Function(String name, DoxaSpan span) visit, {
  Set<String> bound = const {},
  void Function(SExpr expr, Set<String> bound)? visitExpr,
}) {
  visitExpr?.call(expr, bound);
  switch (expr.kind) {
    case SIdentKind(:final name):
      if (!bound.contains(name)) visit(name, expr.span);
    case SLevelAppKind(:final target):
      _forEachSurfaceIdent(target, visit, bound: bound, visitExpr: visitExpr);
    case SDotKind(:final qualifier):
      _forEachSurfaceIdent(
        qualifier,
        visit,
        bound: bound,
        visitExpr: visitExpr,
      );
    case SAppKind(:final fn, :final arg):
      _forEachSurfaceIdent(fn, visit, bound: bound, visitExpr: visitExpr);
      _forEachSurfaceIdent(arg, visit, bound: bound, visitExpr: visitExpr);
    case SEqKind(:final lhs, :final rhs) || SAppendKind(:final lhs, :final rhs):
      _forEachSurfaceIdent(lhs, visit, bound: bound, visitExpr: visitExpr);
      _forEachSurfaceIdent(rhs, visit, bound: bound, visitExpr: visitExpr);
    case SLamKind(:final param, :final domain, :final body):
      if (domain != null) {
        _forEachSurfaceIdent(domain, visit, bound: bound, visitExpr: visitExpr);
      }
      _forEachSurfaceIdent(
        body,
        visit,
        bound: {...bound, param},
        visitExpr: visitExpr,
      );
    case SPiKind(:final param, :final domain, :final codomain):
      _forEachSurfaceIdent(domain, visit, bound: bound, visitExpr: visitExpr);
      _forEachSurfaceIdent(
        codomain,
        visit,
        bound: param == null ? bound : {...bound, param},
        visitExpr: visitExpr,
      );
    case SLetKind(
      :final param,
      :final domain,
      bound: final boundExpr,
      :final body,
    ):
      if (domain != null) {
        _forEachSurfaceIdent(domain, visit, bound: bound, visitExpr: visitExpr);
      }
      _forEachSurfaceIdent(
        boundExpr,
        visit,
        bound: bound,
        visitExpr: visitExpr,
      );
      _forEachSurfaceIdent(
        body,
        visit,
        bound: {...bound, param},
        visitExpr: visitExpr,
      );
    case SMatchKind(:final scrutinee, :final motive, :final cases):
      _forEachSurfaceIdent(
        scrutinee,
        visit,
        bound: bound,
        visitExpr: visitExpr,
      );
      if (motive != null) {
        _forEachSurfaceIdent(motive, visit, bound: bound, visitExpr: visitExpr);
      }
      for (final arm in cases) {
        final binders = arm is SMatchCase ? arm.binders : const <String>[];
        _forEachSurfaceIdent(
          arm.body,
          visit,
          bound: {...bound, ...binders},
          visitExpr: visitExpr,
        );
      }
    case SQuotKind(:final carrier, :final relation):
      _forEachSurfaceIdent(carrier, visit, bound: bound, visitExpr: visitExpr);
      _forEachSurfaceIdent(relation, visit, bound: bound, visitExpr: visitExpr);
    case SQuotMkKind(:final arg):
      _forEachSurfaceIdent(arg, visit, bound: bound, visitExpr: visitExpr);
    case SQuotLiftKind(:final fn, :final proof):
      _forEachSurfaceIdent(fn, visit, bound: bound, visitExpr: visitExpr);
      _forEachSurfaceIdent(proof, visit, bound: bound, visitExpr: visitExpr);
    case SQuotSoundKind(:final proof):
      _forEachSurfaceIdent(proof, visit, bound: bound, visitExpr: visitExpr);
    case SQuotIndKind(:final proof):
      _forEachSurfaceIdent(proof, visit, bound: bound, visitExpr: visitExpr);
    case SIntersectionKind(:final constraints):
      for (final constraint in constraints) {
        _forEachSurfaceIdent(
          constraint,
          visit,
          bound: bound,
          visitExpr: visitExpr,
        );
      }
    case SCalcHoleKind():
      break;
    case SCalcKind(:final steps):
      for (final step in steps) {
        _forEachSurfaceIdent(
          step.lhs,
          visit,
          bound: bound,
          visitExpr: visitExpr,
        );
        _forEachSurfaceIdent(
          step.rhs,
          visit,
          bound: bound,
          visitExpr: visitExpr,
        );
        _forEachSurfaceIdent(
          step.proof,
          visit,
          bound: bound,
          visitExpr: visitExpr,
        );
      }
    case SByKind(:final steps):
      // A `by` block carries expressions inside its tactic steps. A step's
      // binder (`intro`, `have`, `cases`, `induction`) is in scope for the
      // later steps in the same alternative, so thread the scope exactly as
      // the recursion scan does.
      _visitTacticExpressions(
        steps,
        shadowed: bound,
        onExpr:
            (expr, scope) => _forEachSurfaceIdent(
              expr,
              visit,
              bound: scope,
              visitExpr: visitExpr,
            ),
      );
    case STypeKind() || SPropKind() || SSPropKind():
      break;
  }
}

/// The internal Pi binder name for one dictionary field.
///
/// The dictionary constructor's field binders sit inside the data's parameter
/// telescope. A field whose name matches a class type parameter would shadow
/// that parameter in the later field types and in the result type, so a
/// colliding field uses a fresh internal binder. The elaborated
/// [CtorDecl.args] are renamed back to the method name afterwards.
String _dictionaryFieldBinder(
  String methodName,
  List<String> paramNames,
  List<SClassMethod> methods,
) {
  if (!paramNames.contains(methodName)) return methodName;
  final taken = <String>{
    ...paramNames,
    for (final method in methods) method.name,
  };
  var candidate = '_field_$methodName';
  var suffix = 1;
  while (taken.contains(candidate)) {
    candidate = '_field_${methodName}_$suffix';
    suffix++;
  }
  return candidate;
}

/// Rename the dictionary constructor's field binders back to the method names.
DataDecl _renameDictionaryFields(
  DataDecl dataDecl,
  List<SClassMethod> methods, {
  required int parentCount,
}) {
  final ctor = dataDecl.ctors.single;
  final offset = parentCount;
  if (ctor.args.length != methods.length + offset) {
    throw StateError(
      'dictionary "${dataDecl.name}" has ${ctor.args.length} fields, '
      'expected ${methods.length + offset}',
    );
  }
  return DataDecl(
    name: dataDecl.name,
    params: dataDecl.params,
    indices: dataDecl.indices,
    sort: dataDecl.sort,
    ctors: [
      CtorDecl(
        dataName: ctor.dataName,
        name: ctor.name,
        args: [
          for (var i = 0; i < ctor.args.length; i++)
            TelescopeEntry(
              i < offset ? ctor.args[i].name : methods[i - offset].name,
              ctor.args[i].type,
              ctor.args[i].span,
            ),
        ],
        resultIndices: ctor.resultIndices,
        resultParams: ctor.resultParams,
        type: ctor.type,
        source: ctor.source,
        span: ctor.span,
      ),
    ],
    paramsCovariant: dataDecl.paramsCovariant,
    source: dataDecl.source,
    span: dataDecl.span,
    levelParams: dataDecl.levelParams,
  );
}

/// Split an applied class reference into its class name and the argument
/// expressions, outermost application last.
(String, List<SExpr>) _typeclassRefSpine(SExpr ref) {
  final args = <SExpr>[];
  var cursor = ref;
  while (cursor.kind is SAppKind) {
    final app = cursor.kind as SAppKind;
    args.add(app.arg);
    cursor = app.fn;
  }
  return (_classRefName(cursor), args.reversed.toList());
}

/// Split a surface application into its head and arguments, outermost
/// application last.
(SExpr, List<SExpr>) _surfaceAppSpine(SExpr expr) {
  final args = <SExpr>[];
  var cursor = expr;
  while (cursor.kind is SAppKind) {
    final app = cursor.kind as SAppKind;
    args.add(app.arg);
    cursor = app.fn;
  }
  return (cursor, args.reversed.toList());
}

/// The binders an instance declaration introduces: one explicit binder per
/// type parameter, then one explicit dictionary binder per constraint.
///
/// All binders are explicit because search matches the target's arguments
/// and applies the instance binding positionally; there is no implicit
/// insertion between the two.
List<_FunBinder> _implBinders(List<SFunTypeParam> typeParams) => [
  for (final tp in typeParams)
    _FunBinder(
      tp.name,
      tp.kind ?? const SExpr(STypeKind(null), DoxaSpan.synthetic),
      Icit.explicit,
      tp.span,
    ),
  for (final tp in typeParams)
    for (final c in tp.constraints)
      _FunBinder(
        'inst_${tp.name}_${c.hashCode}',
        _constraintApp(c, tp.name),
        Icit.explicit,
      ),
];

/// The head name of a closed target term for diagnostics and legacy metadata.
String? _closedTargetHead(Term term) => switch (term) {
  TData(:final name) => name,
  TTop(:final name) => name,
  TConstr(:final ctorName) => ctorName,
  _ => null,
};

/// The arity of a closed target term for legacy metadata.
int _closedTargetArity(Term term) => switch (term) {
  TData(:final args) => args.length,
  TConstr(:final args) => args.length,
  _ => 0,
};

/// Scan [term] for references to the impl telescope's binders.
///
/// Binder positions are counted from the outermost impl binder. Positions
/// below [parameterCount] are instance type parameters; later positions are
/// constraint dictionary binders, which a target may not refer to.
({Set<int> parameters, bool otherBinder}) _scanInstanceTargetTerm(
  Term term, {
  required int totalBinders,
  required int parameterCount,
}) {
  final parameters = <int>{};
  var other = false;
  void walk(Term t, int depth) {
    switch (t) {
      case TType() ||
          TProp() ||
          TSProp() ||
          TUnknown() ||
          TFree() ||
          TMeta() ||
          TTop():
        break;
      case TBound(:final index):
        if (index < depth) return;
        final outerIndex = index - depth;
        final position = totalBinders - 1 - outerIndex;
        if (position >= 0 && position < parameterCount) {
          parameters.add(position);
        } else {
          other = true;
        }
      case TApp(:final fn, :final arg):
        walk(fn, depth);
        walk(arg, depth);
      case TProj(:final expr):
        walk(expr, depth);
      case TLam(:final domain, :final body):
        walk(domain, depth);
        walk(body, depth + 1);
      case TLet(:final domain, :final bound, :final body, :final isRec):
        walk(domain, depth);
        walk(bound, isRec ? depth + 1 : depth);
        walk(body, depth + 1);
      case TData(:final args):
        for (final arg in args) {
          walk(arg, depth);
        }
      case TConstr(:final args):
        for (final arg in args) {
          walk(arg, depth);
        }
      case TPi(:final domain, :final codomain):
        walk(domain, depth);
        walk(codomain, depth + 1);
      case TRec(:final motiveSort):
        if (motiveSort != null) walk(motiveSort, depth);
      case TMutualRec(:final motiveSorts):
        for (final sort in motiveSorts) {
          if (sort != null) walk(sort, depth);
        }
      case TMatch(:final scrutinee, :final motive, :final cases):
        walk(scrutinee, depth);
        if (motive != null) walk(motive, depth);
        for (final c in cases) {
          walk(c.body, depth + c.nBinders);
        }
      case TQuot(:final carrier, :final relation, :final sort):
        walk(carrier, depth);
        walk(relation, depth);
        walk(sort, depth);
      case TQuotMk(:final arg, :final sort):
        walk(arg, depth);
        walk(sort, depth);
      case TQuotLift(:final fn, :final proof):
        walk(fn, depth);
        walk(proof, depth);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        walk(lhs, depth);
        walk(rhs, depth);
        walk(proof, depth);
      case TQuotInd(:final motive, :final proof):
        walk(motive, depth);
        walk(proof, depth);
    }
  }

  walk(term, 0);
  return (parameters: parameters, otherBinder: other);
}

/// Build a matchable target pattern from an elaborated class argument.
///
/// [targetLabel], [parameterLabel], and [parametersLabel] shape the
/// rejection reasons for instance targets and parent argument patterns.
InstanceTargetPattern _buildInstanceTargetPattern(
  Term term, {
  required int totalBinders,
  required int parameterCount,
  required ElabError Function(String reason) reject,
  String targetLabel = 'the instance target',
  String parameterLabel = 'an instance parameter',
  String parametersLabel = 'the instance parameters',
}) {
  final scan = _scanInstanceTargetTerm(
    term,
    totalBinders: totalBinders,
    parameterCount: parameterCount,
  );
  if (scan.otherBinder) {
    throw reject('$targetLabel refers to a binder that is not $parameterLabel');
  }
  InstanceTargetPattern buildChild(Term child) => _buildInstanceTargetPattern(
    child,
    totalBinders: totalBinders,
    parameterCount: parameterCount,
    reject: reject,
    targetLabel: targetLabel,
    parameterLabel: parameterLabel,
    parametersLabel: parametersLabel,
  );
  switch (term) {
    case TData(:final name, :final args, :final levels):
      return InstancePatternData(term, name, [
        for (final arg in args) buildChild(arg),
      ], levels);
    case TConstr(:final dataName, :final ctorName, :final args, :final levels):
      return InstancePatternConstructor(term, dataName, ctorName, [
        for (final arg in args) buildChild(arg),
      ], levels);
    case TApp(:final fn, :final arg):
      return InstancePatternApplication(term, buildChild(fn), buildChild(arg));
    case TBound(:final index):
      final position = totalBinders - 1 - index;
      if (position >= 0 && position < parameterCount) {
        return InstancePatternVariable(position, term);
      }
      throw reject(
        '$targetLabel refers to a binder that is not $parameterLabel',
      );
    default:
      if (scan.parameters.isNotEmpty) {
        throw reject(
          '$targetLabel is not a supported target pattern over '
          '$parametersLabel',
        );
      }
      return InstancePatternTerm(term);
  }
}

/// Reify a closed target subterm to its normal form for duplicate and name
/// comparison.
Term _normalizeInstanceClosedTerm(Term term, _ElabState state) =>
    quote(0, eval(term, state.ctx.env));

/// A canonical printable key for a level expression.
String _instanceLevelKey(Level level) {
  final normalized = normalizeLevel(level);
  return switch (normalized) {
    LLevel(:final level) => 'L$level',
    LVar(:final index) => 'v$index',
    LMeta(:final id) => '?$id',
    LSucc(:final of) => 's(${_instanceLevelKey(of)})',
    LMax(:final lhs, :final rhs) =>
      'm(${_instanceLevelKey(lhs)},${_instanceLevelKey(rhs)})',
    LImax(:final lhs, :final rhs) =>
      'i(${_instanceLevelKey(lhs)},${_instanceLevelKey(rhs)})',
  };
}

String _instanceLevelsKey(List<Level> levels) =>
    levels.isEmpty ? '' : '[${levels.map(_instanceLevelKey).join(',')}]';

/// A canonical structural key for a kernel term, ignoring binder names and
/// diagnostic spans.
String _instanceTermKey(Term term) => switch (term) {
  TType(:final level) => 'ty(${_instanceLevelKey(level)})',
  TProp() => 'prop',
  TSProp() => 'sprop',
  TUnknown() => 'unknown',
  TFree(:final name) => 'free($name)',
  TBound(:final index) => 'b$index',
  TMeta(:final id) => 'meta$id',
  TTop(:final name, :final levels) =>
    'top($name,${_instanceLevelsKey(levels)})',
  TApp(:final fn, :final arg) =>
    'app(${_instanceTermKey(fn)},${_instanceTermKey(arg)})',
  TProj(:final expr, :final fieldName) =>
    'proj(${_instanceTermKey(expr)},$fieldName)',
  TLam(:final domain, :final body, :final icit) =>
    'lam(${icit == Icit.implicit ? 'i' : 'e'},'
        '${_instanceTermKey(domain)},${_instanceTermKey(body)})',
  TPi(:final domain, :final codomain, :final icit) =>
    'pi(${icit == Icit.implicit ? 'i' : 'e'},'
        '${_instanceTermKey(domain)},${_instanceTermKey(codomain)})',
  TLet(
    :final domain,
    :final bound,
    :final body,
    :final isRec,
    :final recDecreasingArg,
    :final recArity,
  ) =>
    'let(${_instanceTermKey(domain)},${_instanceTermKey(bound)},'
        '${_instanceTermKey(body)},$isRec,$recDecreasingArg,$recArity)',
  TData(:final name, :final args, :final levels) =>
    'data($name,${_instanceLevelsKey(levels)},'
        '[${args.map(_instanceTermKey).join(',')}])',
  TConstr(:final dataName, :final ctorName, :final args, :final levels) =>
    'ctor($dataName.$ctorName,${_instanceLevelsKey(levels)},'
        '[${args.map(_instanceTermKey).join(',')}])',
  TRec(:final dataName, :final motiveSort, :final levels) =>
    'rec($dataName,'
        '${motiveSort == null ? '' : _instanceTermKey(motiveSort)},'
        '${_instanceLevelsKey(levels)})',
  TMutualRec(
    :final members,
    :final member,
    :final motiveSorts,
    :final branches,
    :final levels,
  ) =>
    'mrec(${members.join(',')},$member,'
        '[${motiveSorts.map((s) => s == null ? '' : _instanceTermKey(s)).join(',')}],'
        '${branches.join(',')},${_instanceLevelsKey(levels)})',
  TMatch(:final scrutinee, :final motive, :final cases) =>
    'match(${_instanceTermKey(scrutinee)},'
        '${motive == null ? '' : _instanceTermKey(motive)},'
        '[${cases.map((c) => '${c.ctorName}/${c.nBinders}:'
        '${_instanceTermKey(c.body)}').join(',')}])',
  TQuot(:final carrier, :final relation, :final sort) =>
    'quot(${_instanceTermKey(carrier)},${_instanceTermKey(relation)},'
        '${_instanceTermKey(sort)})',
  TQuotMk(:final arg, :final sort) =>
    'quotMk(${_instanceTermKey(arg)},${_instanceTermKey(sort)})',
  TQuotLift(:final fn, :final proof) =>
    'quotLift(${_instanceTermKey(fn)},${_instanceTermKey(proof)})',
  TQuotSound(:final lhs, :final rhs, :final proof) =>
    'quotSound(${_instanceTermKey(lhs)},${_instanceTermKey(rhs)},'
        '${_instanceTermKey(proof)})',
  TQuotInd(:final motive, :final proof) =>
    'quotInd(${_instanceTermKey(motive)},${_instanceTermKey(proof)})',
};

/// The canonical key for one pattern under a shared parameter renaming.
///
/// Raw parameter indices are renamed to canonical indices in first-occurrence
/// order across the full ordered target list.
String _canonicalInstancePatternKey(
  InstanceTargetPattern pattern,
  _ElabState state,
  Map<int, int> canonical,
) {
  if (!pattern.hasParameter) {
    final normalized = _normalizeInstanceClosedTerm(pattern.term, state);
    return 'c${_instanceTermKey(normalized)}';
  }
  String child(InstanceTargetPattern arg) =>
      _canonicalInstancePatternKey(arg, state, canonical);
  switch (pattern) {
    case InstancePatternVariable(:final index):
      final canonicalIndex = canonical.putIfAbsent(
        index,
        () => canonical.length,
      );
      return 'v$canonicalIndex';
    case InstancePatternData(:final name, :final args, :final levels):
      return 'd:$name:${_instanceLevelsKey(levels)}'
          '(${args.map(child).join(',')})';
    case InstancePatternConstructor(
      :final dataName,
      :final ctorName,
      :final args,
      :final levels,
    ):
      return 'k:$dataName.$ctorName:${_instanceLevelsKey(levels)}'
          '(${args.map(child).join(',')})';
    case InstancePatternApplication(:final fn, :final arg):
      return 'a(${child(fn)},${child(arg)})';
    case InstancePatternTerm():
      final normalized = _normalizeInstanceClosedTerm(pattern.term, state);
      return 'c${_instanceTermKey(normalized)}';
  }
}

/// The canonical alpha-normalized key for the ordered target pattern list.
///
/// Parameter indices are canonicalized by first occurrence across the whole
/// list, so renaming or reordering the impl's parameter declarations keeps
/// alpha-equivalent targets equal.
String _instancePatternListKey(
  List<InstanceTargetPattern> patterns,
  _ElabState state,
) {
  final canonical = <int, int>{};
  return '(${patterns.map((pattern) => _canonicalInstancePatternKey(pattern, state, canonical)).join('|')})';
}

/// Collect the instance parameter indices mentioned by [pattern].
void _collectInstancePatternParameters(
  InstanceTargetPattern pattern,
  Set<int> out,
) {
  switch (pattern) {
    case InstancePatternVariable(:final index):
      out.add(index);
    case InstancePatternData(:final args):
      for (final arg in args) {
        _collectInstancePatternParameters(arg, out);
      }
    case InstancePatternConstructor(:final args):
      for (final arg in args) {
        _collectInstancePatternParameters(arg, out);
      }
    case InstancePatternApplication(:final fn, :final arg):
      _collectInstancePatternParameters(fn, out);
      _collectInstancePatternParameters(arg, out);
    case InstancePatternTerm():
      break;
  }
}

/// Collect parameter indices mentioned by a pattern in left-to-right order.
List<int> _instancePatternParameterOrder(InstanceTargetPattern pattern) {
  final result = <int>[];
  void walk(InstanceTargetPattern current) {
    switch (current) {
      case InstancePatternVariable(:final index):
        result.add(index);
      case InstancePatternData(:final args):
        for (final arg in args) {
          walk(arg);
        }
      case InstancePatternConstructor(:final args):
        for (final arg in args) {
          walk(arg);
        }
      case InstancePatternApplication(:final fn, :final arg):
        walk(fn);
        walk(arg);
      case InstancePatternTerm():
        break;
    }
  }

  walk(pattern);
  return result;
}

/// Encode a canonical pattern key as an identifier-safe deterministic suffix.
String _instancePatternNameSuffix(String key) {
  final buffer = StringBuffer();
  for (final unit in key.codeUnits) {
    buffer.write(unit.toRadixString(16).padLeft(4, '0'));
  }
  return buffer.toString();
}

/// Elaborate an `impl` declaration into a dictionary value.
///
/// `impl Eqb[Nat] { fun equals(x: Nat, y: Nat): Bool = ... }` becomes a
/// binding `_impl_Eqb_Nat : Eqb Nat` whose value is the `mkEqb`
/// constructor applied to the class argument and the method lambdas, plus
/// an [InstanceInfo] in the class's registry.
///
/// `impl[A: Eqb] Eqb[List A] { ... }` becomes
/// `_impl_Eqb_List : (A: Type) -> (inst: Eqb A) -> Eqb (List A)` with all
/// binders explicit. The method bodies elaborate with `A` and the
/// dictionary in scope, so a call on the element type resolves to that
/// dictionary.
///
/// The constructor application is kernel-checked against the dictionary
/// type like any other term, so each method lambda is checked against the
/// field type the class instantiated at the target type.
DeclResult _elabImpl(
  TopEnv topEnv,
  DoxaSpan span,
  List<SFunTypeParam> typeParams,
  SExpr typeclassRef,
  List<SFunKind> members, {
  List<String> levelParams = const <String>[],
  MetaContext? metas,
  ForwardAttempt? forward,
}) {
  _validateLevelParams(metas, levelParams, span);
  for (final member in members) {
    if (member.levelParams.isNotEmpty) {
      throw UnexpectedLevelParams(member.name, span);
    }
  }
  final (className, argExprs) = _typeclassRefSpine(typeclassRef);
  final classInfo = topEnv.classRegistry[className];
  if (classInfo == null) {
    if (forward != null && forward.candidateClasses.contains(className)) {
      throw DeferredForwardDependency(className, typeclassRef.span);
    }
    throw UnknownTypeclass(className, typeclassRef.span);
  }
  if (argExprs.length != classInfo.typeParams.length) {
    throw TypeclassArityMismatch(
      className,
      classInfo.typeParams.length,
      argExprs.length,
      typeclassRef.span,
    );
  }
  final classMethodNames = [for (final m in classInfo.methods) m.$1];
  final provided = <String, SFunKind>{};
  for (final member in members) {
    if (!classMethodNames.contains(member.name)) {
      throw UnknownInstanceMethod(className, member.name, span);
    }
    if (provided.containsKey(member.name)) {
      throw DuplicateDeclaration(member.name, span, span);
    }
    if (member.typeParams.isNotEmpty) {
      throw TypeclassUnsupported(
        span,
        reason:
            'instance method "$className.${member.name}" cannot declare its own type parameters',
      );
    }
    provided[member.name] = member;
  }
  for (final methodName in classMethodNames) {
    if (!provided.containsKey(methodName) &&
        !classInfo.defaults.containsKey(methodName)) {
      throw MissingInstanceMethod(className, methodName, span);
    }
  }

  final paramNames = [for (final tp in typeParams) tp.name];
  final seenParams = <String>{};
  for (final name in paramNames) {
    if (!seenParams.add(name)) {
      throw TypeclassUnsupported(
        span,
        reason: 'instance parameter "$name" is declared twice',
      );
    }
  }

  // The instance's own binders and the class arguments, elaborated with
  // the parameters and their dictionaries in scope.
  final implBinders = _implBinders(typeParams);
  final (implState, implDomains) = _pushBinders(
    _shimState(topEnv, const _LocalNil(), metas: metas),
    implBinders,
  );
  // Every class argument is a data parameter of the dictionary and one
  // position in the coherence tuple.
  final argTerms = <Term>[];
  final argValues = <Value>[];
  for (final arg in argExprs) {
    final (term, sort) = _inferExpr(implState, arg);
    if (sort is! VType && sort is! VProp && sort is! VSProp) {
      throw NotAType(sort);
    }
    argTerms.add(term);
    argValues.add(eval(term, implState.ctx.env));
  }
  final targetType =
      argValues.length == 1
          ? _renderInstanceTarget(implState, argValues.single)
          : _renderInstanceTarget(implState, VData(className, argValues));

  UnsupportedInstanceTarget reject(String reason) =>
      UnsupportedInstanceTarget(className, targetType, span, reason: reason);

  final patternTerms = [
    for (final term in argTerms)
      metas != null
          ? inlineSolvedMetas(term, metas, outerDepth: implState.ctx.level)
          : term,
  ];
  final targetPatterns = <InstanceTargetPattern>[
    for (final term in patternTerms)
      _buildInstanceTargetPattern(
        term,
        totalBinders: implState.ctx.level,
        parameterCount: paramNames.length,
        reject: reject,
      ),
  ];
  final usedParameters = <int>{};
  for (final pattern in targetPatterns) {
    _collectInstancePatternParameters(pattern, usedParameters);
  }
  for (var i = 0; i < paramNames.length; i++) {
    if (!usedParameters.contains(i)) {
      throw reject(
        'the instance parameter "${paramNames[i]}" does not occur in the '
        'target; its value cannot be determined',
      );
    }
  }
  final targetPatternKey = _instancePatternListKey(targetPatterns, implState);

  final targetHeads = <String>[];
  final targetArities = <int>[];
  final targetWildcards = <String?>[];
  final targetParameters = <String>[];
  var legacyShape = true;
  final legacySeen = <int>{};
  if (classInfo.typeParams.length == 1 &&
      targetPatterns.length == 1 &&
      targetPatterns.single is InstancePatternVariable) {
    legacyShape = false;
  }
  for (final pattern in targetPatterns) {
    switch (pattern) {
      case InstancePatternVariable(:final index):
        targetHeads.add('*');
        targetArities.add(0);
        targetWildcards.add(paramNames[index]);
        if (!legacySeen.add(index)) legacyShape = false;
      case InstancePatternData(:final name, :final args):
        targetHeads.add(name);
        targetArities.add(args.length);
        targetWildcards.add(null);
        var allVariables = true;
        final indices = <int>[];
        for (final arg in args) {
          if (arg is InstancePatternVariable) {
            indices.add(arg.index);
            targetParameters.add(paramNames[arg.index]);
          } else {
            allVariables = false;
          }
        }
        if (!allVariables ||
            indices.toSet().length != indices.length ||
            indices.any(legacySeen.contains)) {
          legacyShape = false;
        }
        legacySeen.addAll(indices);
      case InstancePatternConstructor(:final ctorName, :final args):
        targetHeads.add(ctorName);
        targetArities.add(args.length);
        targetWildcards.add(null);
        for (final index in _instancePatternParameterOrder(pattern)) {
          targetParameters.add(paramNames[index]);
        }
        legacyShape = false;
      case InstancePatternApplication():
        targetHeads.add('*');
        targetArities.add(0);
        targetWildcards.add(null);
        for (final index in _instancePatternParameterOrder(pattern)) {
          targetParameters.add(paramNames[index]);
        }
        legacyShape = false;
      case InstancePatternTerm():
        targetHeads.add(_closedTargetHead(pattern.term) ?? '*');
        targetArities.add(_closedTargetArity(pattern.term));
        targetWildcards.add(null);
        legacyShape = false;
    }
  }

  final baseName =
      targetHeads.isEmpty
          ? '_impl_$className'
          : '_impl_${className}_${[for (final head in targetHeads) head == '*' ? 'any' : head].join('_')}';
  final instanceName =
      legacyShape
          ? baseName
          : '${baseName}_${_instancePatternNameSuffix(targetPatternKey)}';
  final overlap =
      classInfo.instances
          .where((instance) => instance.targetPatternKey == targetPatternKey)
          .firstOrNull;
  if (overlap != null) {
    throw OverlappingInstances(className, targetType, [
      overlap.bindingName,
      instanceName,
    ], span);
  }
  final existingSpan = topEnv.spanOf(instanceName);
  if (existingSpan != null) {
    throw DuplicateDeclaration(
      instanceName,
      existingSpan,
      span,
      previousSource: _previousSource(topEnv, instanceName),
    );
  }

  final classDeclForLevels = implState.topEnv.lookupData(className);
  final classLevels = <Level>[
    for (final classLevelName
        in classDeclForLevels?.levelParams ?? const <String>[])
      () {
        final idx = levelParams.indexOf(classLevelName);
        if (idx >= 0) return LVar(idx);
        final fresh = metas?.freshLevelMeta(span: span);
        return fresh == null ? lZero : LMeta(fresh);
      }(),
  ];
  final instanceInfo = InstanceInfo(
    targetType,
    targetHeads,
    instanceName,
    targetArities: targetArities,
    targetWildcards: targetWildcards,
    targetParameters: targetParameters,
    parameters: paramNames,
    targetPatterns: targetPatterns,
    targetPatternKey: targetPatternKey,
    constraints: [
      for (final tp in typeParams)
        for (final c in tp.constraints)
          InstanceConstraint(_classRefName(c), tp.name),
    ],
    levelParameters: levelParams,
    classLevels: classLevels,
  );

  // Every subclass instance embeds one parent dictionary per direct
  // superclass in declaration order. Each is resolved at registration, so
  // a missing parent fails where the instance is declared and names the
  // first failing parent class and its target.
  final superclassEntries = classInfo.superclasses;
  final superclassDictionaries = <Term>[];
  final superclassInfos = <ClassInfo>[];
  if (superclassEntries.isNotEmpty) {
    Env parentEnv = ENil.withRegistries(
      dataDecls: implState.topEnv.dataDecls,
      topBindings: implState.ctx.env.topBindings,
      metas: implState.ctx.metas,
    );
    for (final value in argValues) {
      parentEnv = parentEnv.extend(value);
    }
    for (final entry in superclassEntries) {
      final parentArgs = <Value>[
        for (final term in entry.argumentTerms) eval(term, parentEnv),
      ];
      try {
        superclassDictionaries.add(
          _findInstanceDictionary(
            implState,
            entry.className,
            VData(entry.className, parentArgs),
            _InstanceSearchContext.fresh(
              implState.topEnv.importState.instanceSearchBackstop,
            ),
            typeclassRef.span,
          ),
        );
      } on ElabError catch (e) {
        final className = switch (e) {
          NoInstanceFound(:final className) => className,
          OverlappingInstances(:final className) => className,
          InstanceSearchCycle(:final className) => className,
          InstanceSearchDepthExceeded(:final className) => className,
          _ => null,
        };
        if (className != null &&
            forward != null &&
            forward.deferParentInstances) {
          throw DeferredForwardDependency(
            className,
            e.span,
            isParentInstance: true,
          );
        }
        rethrow;
      }
      superclassInfos.add(implState.topEnv.classRegistry[entry.className]!);
    }
  }

  // The binding's type is the class application under the instance's
  // binders: `(A: Type) -> (inst: Eqb A) -> Eqb (List A)`.
  final (classHead, classArgs) = _surfaceAppSpine(typeclassRef);
  SExpr implClassRef = typeclassRef;
  if (classHead.kind is SIdentKind &&
      (classHead.kind as SIdentKind).name == className &&
      classLevels.isNotEmpty &&
      classLevels.every((l) => l is LVar)) {
    SExpr head = SExpr(
      SLevelAppKind(classHead, [
        for (final l in classLevels) SLevelVar(levelParams[(l as LVar).index]),
      ]),
      classHead.span,
    );
    for (final arg in classArgs) {
      head = SExpr(SAppKind(head, arg), typeclassRef.span);
    }
    implClassRef = head;
  }
  final bindingType = _buildFunType(
    topEnv,
    implBinders,
    implClassRef,
    metas: metas,
  );

  // Method bodies are checked against the dictionary's field type at the
  // instance's target, with the earlier fields substituted by the terms
  // built so far. A law therefore sees the instance's own operations, not
  // the top-level projections, which would need the instance being
  // defined. The field type comes from the class declaration, so no
  // self-referential dictionary is introduced.
  final classDecl = implState.topEnv.lookupData(className);
  if (classDecl == null || classDecl.ctors.isEmpty) {
    throw StateError('typeclass "$className" has no dictionary declaration');
  }
  final ctor = classDecl.ctors.first;
  final fieldValues = <String, Value>{};
  for (var i = 0; i < superclassEntries.length; i++) {
    fieldValues[superclassEntries[i].fieldName] = eval(
      superclassDictionaries[i],
      implState.ctx.env,
    );
  }
  final methodTerms = <Term>[];
  final methodFieldTypes = <String, Value>{};
  final methodFieldTerms = <String, Term>{};
  final helperBindings = <TopBinding>[];
  final helperEntries = <String, TopBindingEntry>{};
  final helperSourceKinds = <String, SFunKind>{};
  final implBinderCount = implBinders.length;
  final helperLevels = <Level>[
    for (var i = 0; i < levelParams.length; i++) LVar(i),
  ];
  final classMethodIndex = <String, int>{
    for (var i = 0; i < classMethodNames.length; i++) classMethodNames[i]: i,
  };
  final parentMethodNames = _parentMethodNames(
    implState.topEnv.classRegistry,
    className,
  );
  final usedHelperNames = <String>{
    for (final b in topEnv.bindings) b.name,
    for (final d in topEnv.dataDecls) d.name,
    for (final d in topEnv.dataDecls)
      for (final c in d.ctors) c.name,
    instanceName,
  };
  final helperNames = <String, String>{};
  for (final methodName in classMethodNames) {
    if (provided[methodName] == null) continue;
    final base = '${instanceName}__$methodName';
    var candidate = base;
    var suffix = 2;
    while (!usedHelperNames.add(candidate)) {
      candidate = '${base}_$suffix';
      suffix++;
    }
    helperNames[methodName] = candidate;
  }
  for (
    var methodIndex = 0;
    methodIndex < classMethodNames.length;
    methodIndex++
  ) {
    final methodName = classMethodNames[methodIndex];
    final method = provided[methodName];
    final fieldIndex = ctor.args.indexWhere((arg) => arg.name == methodName);
    if (fieldIndex < 0) {
      throw StateError('typeclass "$className" has no field "$methodName"');
    }
    Env fieldEnv = ENil.withRegistries(
      dataDecls: implState.topEnv.dataDecls,
      topBindings:
          helperEntries.isEmpty
              ? implState.ctx.env.topBindings
              : <String, TopBindingEntry>{
                ...implState.ctx.env.topBindings,
                ...helperEntries,
              },
    );
    for (var i = 0; i < classInfo.typeParams.length; i++) {
      fieldEnv = fieldEnv.extend(argValues[i]);
    }
    for (var i = 0; i < fieldIndex; i++) {
      final previousName = ctor.args[i].name;
      final previousValue =
          previousName == null ? null : fieldValues[previousName];
      if (previousValue == null) {
        throw StateError(
          'typeclass "$className" field "$previousName" has no value',
        );
      }
      fieldEnv = fieldEnv.extend(previousValue);
    }
    final fieldType = eval(
      substituteLevelParams(ctor.args[fieldIndex].type, classLevels),
      fieldEnv,
    );
    final Term term;
    if (method != null) {
      final methodBinders = _funBinders(method);
      final helperName = helperNames[methodName]!;
      var helperType = quoteWithDataDecls(
        implState.ctx.level,
        fieldType,
        implState.topEnv.dataDecls,
        metas: metas,
      );
      for (var i = implBinderCount - 1; i >= 0; i--) {
        helperType = TPi(
          implDomains[i],
          helperType,
          name: implBinders[i].name,
          icit: implBinders[i].icit,
        );
      }
      final helperTypeValue = eval(
        helperType,
        ENil.withRegistries(
          dataDecls: topEnv.dataDecls,
          topBindings:
              helperEntries.isEmpty
                  ? topEnv._evaluatedEntries()
                  : <String, TopBindingEntry>{
                    ...topEnv._evaluatedEntries(),
                    ...helperEntries,
                  },
          metas: metas,
        ),
      );
      helperEntries[helperName] = TopBindingEntry(
        helperTypeValue,
        VNeutral(NTop(helperName, levels: helperLevels)),
        isOpaque: true,
        levelParamCount: levelParams.length,
        declaredType: helperType,
        declaredTerm: const TUnknown(),
      );
      final scope = _InstanceMethodScope(
        className: className,
        currentMethod: methodName,
        currentIndex: methodIndex,
        methodNames: classMethodNames,
        methodIndex: classMethodIndex,
        argValues: argValues,
        parentMethodNames: parentMethodNames,
        implBinderCount: implBinderCount,
        earlierFieldTerms: Map<String, Term>.of(methodFieldTerms),
        earlierFieldTypes: Map<String, Value>.of(methodFieldTypes),
        currentFieldType: fieldType,
        helperName: helperName,
        helperLevels: helperLevels,
      );
      Term built;
      try {
        final elaborated = _buildFunBodyFromFieldType(
          topEnv,
          fieldType,
          methodBinders,
          method.body,
          returnType: method.returnType,
          metas: metas,
          contextBinders: implBinders,
          method: method,
          instanceScope: scope,
          extraTopBindings: helperEntries,
          recursiveBlockMembers: {helperName, '$className.$methodName'},
          recursiveOwner: methodName,
        );
        built = elaborated.$1;
      } on ElabError {
        if (scope.unappliedSelfSpans.isNotEmpty) {
          _checkInstanceMethodTermination(
            method,
            span,
            selfSpans: scope.selfSpans,
            className: className,
            dataDecls: implState.topEnv.dataDecls,
          );
        }
        rethrow;
      } on DoxaCheckError {
        if (scope.unappliedSelfSpans.isNotEmpty) {
          _checkInstanceMethodTermination(
            method,
            span,
            selfSpans: scope.selfSpans,
            className: className,
            dataDecls: implState.topEnv.dataDecls,
          );
        }
        rethrow;
      }
      final encoded = _checkInstanceMethodTermination(
        method,
        span,
        selfSpans: scope.selfSpans,
        className: className,
        dataDecls: implState.topEnv.dataDecls,
        topEnv: topEnv,
        contextBinders: implBinders,
        instanceScope: scope,
        extraTopBindings: helperEntries,
        helperName: helperName,
      );
      if (encoded != null) {
        try {
          built = _buildFunBody(
            topEnv,
            methodBinders,
            encoded.kind.body,
            encoded.kind.returnType,
            metas: metas,
            contextBinders: implBinders,
            instanceScope: scope,
            extraTopBindings: helperEntries,
            recursiveBlockMembers: {helperName, '$className.$methodName'},
            recursiveOwner: methodName,
          );
        } on TacticFailed catch (e) {
          final obligation = _obligationForSpan(encoded.obligations, e.span);
          if (obligation != null) {
            throw DecreasesProofFailed(
              methodName,
              obligation.obligation,
              obligation.binders,
              e.span,
            );
          }
          rethrow;
        } on TacticIncomplete catch (e) {
          final obligation = _obligationForSpan(encoded.obligations, e.span);
          if (obligation != null) {
            throw DecreasesProofFailed(
              methodName,
              obligation.obligation,
              obligation.binders,
              e.span,
            );
          }
          rethrow;
        }
      }
      if (scope.usedCurrentInstance) {
        final helperTerm = _wrapLambdas(implDomains, implBinders, built);
        int? recDecreasingArg;
        int? recArity;
        if (scope.selfSpans.isNotEmpty && encoded == null) {
          final designatedName =
              method.structAnn ??
              (method.decreases != null
                  ? _plainMeasureNames(method.decreases!)?.first
                  : null) ??
              (method.params.isNotEmpty ? method.params.first.$1 : null);
          var binderIndex = methodBinders.indexWhere(
            (binder) => binder.name == designatedName,
          );
          if (binderIndex < 0) binderIndex = 0;
          recDecreasingArg = implBinderCount + binderIndex;
          recArity = implBinderCount + _lambdaChainLength(built);
        }
        helperBindings.add(
          TopBinding(
            name: helperName,
            type: helperType,
            term: helperTerm,
            span: span,
            recDecreasingArg: recDecreasingArg,
            recArity: recArity,
            levelParams: levelParams,
            terminationEncoding: encoded?.encoding,
            nestedMeasuredMatch: encoded?.nestedMeasuredMatch ?? false,
            instanceHelperMethod: methodName,
          ),
        );
        final helperEntryBindings = <String, TopBindingEntry>{
          ...topEnv._evaluatedEntries(),
          ...helperEntries,
        };
        final helperEvalEnv = ENil.withRegistries(
          dataDecls: topEnv.dataDecls,
          topBindings: helperEntryBindings,
          metas: metas,
        );
        final helperValue = eval(helperTerm, helperEvalEnv);
        final actualTypeValue = eval(helperType, helperEvalEnv);
        final actualEntry = TopBindingEntry(
          actualTypeValue,
          helperValue,
          recDecreasingArg: recDecreasingArg,
          recArity: recArity,
          isOpaque: false,
          levelParamCount: levelParams.length,
          declaredType: helperType,
          declaredTerm: helperTerm,
        );
        helperEntryBindings[helperName] = actualEntry;
        helperEntries[helperName] = actualEntry;
        helperSourceKinds[helperName] = method;
        term = _helperApplicationTerm(
          helperName,
          implBinderCount,
          implBinderCount,
          levels: helperLevels,
        );
      } else {
        helperEntries.remove(helperName);
        term = built;
      }
    } else {
      // The class default is a closed function over the class type
      // parameters, the parent methods, the earlier methods, and the
      // method parameters. Apply the first three groups; the method
      // parameters stay lambda-bound. A parent method value is the
      // parent dictionary's field, embedded as the first constructor
      // argument.
      Term applied = classInfo.defaults[methodName]!;
      for (final arg in argTerms) {
        applied = TApp(applied, arg);
      }
      for (var p = 0; p < superclassEntries.length; p++) {
        final parentInfo = superclassInfos[p];
        final parentDictionary = superclassDictionaries[p];
        for (final parentMethod in parentInfo.methods) {
          applied = TApp(applied, TProj(parentDictionary, parentMethod.$1));
        }
      }
      for (final earlier in methodTerms) {
        applied = TApp(applied, earlier);
      }
      term = applied;
    }
    methodTerms.add(term);
    methodFieldTerms[methodName] = term;
    methodFieldTypes[methodName] = fieldType;
    if (helperEntries.isEmpty) {
      fieldValues[methodName] = eval(term, implState.ctx.env);
    } else {
      fieldValues[methodName] = eval(
        term,
        implState.ctx.env.withTopBindings(helperEntries),
      );
    }
  }

  // `TConstr` carries the full spine: the data parameters, then the
  // constructor arguments (the superclass dictionary when present, then
  // one per method, in class order). The whole term is at the binder
  // depth, so the lambdas close over it.
  final implTerm = _wrapLambdas(
    implDomains,
    implBinders,
    TConstr(className, 'mk$className', [
      ...argTerms,
      ...superclassDictionaries,
      ...methodTerms,
    ], levels: classLevels),
  );

  final recursiveMembers = <CorecursiveMember>[];
  final recursiveParts = <CorecursiveGroup>[];
  for (var i = 0; i < helperBindings.length; i++) {
    final helper = helperBindings[i];
    if (helper.recDecreasingArg == null) continue;
    final member = CorecursiveMember(1 + i, helperSourceKinds[helper.name]!);
    recursiveMembers.add(member);
    recursiveParts.add(CorecursiveGroup([member]));
  }
  final corecursiveGroup =
      recursiveMembers.isEmpty
          ? null
          : CorecursiveGroup(
            recursiveMembers,
            parts: recursiveParts.length > 1 ? recursiveParts : null,
          );

  return (
    bindings: [
      TopBinding(
        name: instanceName,
        type: bindingType,
        term: implTerm,
        span: span,
        levelParams: levelParams,
      ),
      ...helperBindings,
    ],
    dataDecls: const <DataDecl>[],
    corecursiveGroup: corecursiveGroup,
    metas: metas,
    prescopeBindings: false,
    classRegistry: {className: classInfo.withInstance(instanceInfo)},
    namespaceBindings: const {},
  );
}

/// Process an `import "path"` declaration, optionally filtering to
/// only the named bindings when [importedNames] is non-empty.
///
/// Loads the imported file, recursively elaborates and type-checks its
/// declarations, and returns the merged bindings and data decls.
/// Detects cycles via [ImportState.importStack] and rejects duplicates
/// against the calling [topEnv].
DeclResult _processImport(
  TopEnv topEnv,
  String path,
  DoxaSpan span, {
  List<String> importedNames = const [],
  String? alias,
}) {
  final importState = topEnv.importState;

  if (importState.currentImportPath == null) {
    throw StateError(
      'currentImportPath is not set; cannot resolve import "$path"',
    );
  }
  final resolvedPath = importState.resolvePath(path, span: span);

  // Idempotent import: if this file was already imported (by a prior
  // import at the current level), silently return no new bindings.
  if (importState.importedPaths.contains(resolvedPath)) {
    return (
      bindings: const <TopBinding>[],
      dataDecls: const <DataDecl>[],
      corecursiveGroup: null,
      metas: MetaContext()..semInfos = <SemInfo>[],
      prescopeBindings: false,
      classRegistry: const {},
      namespaceBindings: const {},
    );
  }

  if (importState.importStack.contains(resolvedPath)) {
    throw CyclicImport(resolvedPath, span);
  }

  final file = File(resolvedPath);
  if (!file.existsSync()) {
    throw ImportFileNotFound(resolvedPath, span);
  }
  final source = file.readAsStringSync();
  final parseResult = parseProgram(source);
  final prog = switch (parseResult) {
    Success<ParseError, SProgram>(:final value) => value,
    Partial<ParseError, SProgram>(:final value) => value,
    Failure<ParseError, SProgram>() =>
      throw StateError('Failed to parse import: $resolvedPath'),
  };

  // Record the source file so error-reporting code can look up the
  // correct SourceFile for spans that originate in this imported file.
  importState.sourceFiles[resolvedPath] = SourceFile(
    filename: resolvedPath,
    text: source,
  );

  importState.push(resolvedPath);

  try {
    var localBindings = const <TopBinding>[];
    var localDataDecls = const <DataDecl>[];
    var localNamespace = <String, Set<String>>{};
    var localClassRegistry = <String, ClassInfo>{};

    final driver = DeclarationDriver<bool>(
      decls: prog.decls,
      baseEnv: topEnv,
      attempt: ({
        required index,
        required decl,
        required env,
        required committedEnv,
        required forward,
      }) {
        try {
          final produced = elabDeclWithForward(env, decl, forward: forward);
          // Use the running environment as the check env, extended with
          // the declaration's own produced bindings.
          final finalized = checkDeclResult(
            TopEnv(
              [...committedEnv.bindings, ...produced.bindings],
              [...committedEnv.dataDecls, ...produced.dataDecls],
              committedEnv.classRegistry,
              committedEnv.namespaceBindings,
              importState,
            ),
            produced,
          );
          return DeclAttemptSuccess<bool>(
            true,
            DeclEnvDelta(
              bindings: finalized,
              dataDecls: produced.dataDecls,
              classRegistry: produced.classRegistry,
              namespaceBindings: produced.namespaceBindings,
            ),
          );
        } on DoxaCheckError catch (e) {
          return DeclAttemptFailure<bool>(e);
        } on ElabError catch (e) {
          return DeclAttemptFailure<bool>(e);
        }
      },
    );
    final result = driver.run();
    final firstError = result.firstErrorSlot;
    if (firstError != null) throw firstError.error!;
    for (final slot in result.slots) {
      if (!slot.committed) continue;
      localBindings = [...localBindings, ...slot.delta.bindings];
      localDataDecls = [...localDataDecls, ...slot.delta.dataDecls];
      localClassRegistry = mergeClassRegistry(
        localClassRegistry,
        slot.delta.classRegistry,
      );
      localNamespace = mergeNamespace(
        localNamespace,
        slot.delta.namespaceBindings,
      );
    }

    // Selective import: filter to only the named bindings.
    if (importedNames.isNotEmpty) {
      localBindings =
          localBindings.where((b) => importedNames.contains(b.name)).toList();
      localDataDecls =
          localDataDecls.where((d) => importedNames.contains(d.name)).toList();
    }

    // Check for duplicates against the calling topEnv.
    final seen = <String>{};
    for (final b in localBindings) {
      if (!seen.add(b.name)) {
        throw DuplicateDeclaration(b.name, span, span);
      }
      final existing = topEnv.spanOf(b.name);
      if (existing != null) {
        throw DuplicateDeclaration(
          b.name,
          existing,
          span,
          previousSource: _previousSource(topEnv, b.name),
        );
      }
    }
    for (final d in localDataDecls) {
      if (!seen.add(d.name)) {
        throw DuplicateDeclaration(d.name, span, span);
      }
      final existing = topEnv.spanOf(d.name);
      if (existing != null) {
        throw DuplicateDeclaration(
          d.name,
          existing,
          span,
          previousSource: _previousSource(topEnv, d.name),
        );
      }
    }

    importState.importedPaths.add(resolvedPath);

    for (final b in localBindings) {
      importState.definitionFiles[b.name] = resolvedPath;
      importState.definitionSpans[b.name] = b.span;
    }
    for (final d in localDataDecls) {
      importState.definitionFiles[d.name] = resolvedPath;
      importState.definitionSpans[d.name] = d.span;
      for (final c in d.ctors) {
        importState.definitionFiles[c.name] = resolvedPath;
        importState.definitionSpans[c.name] = c.span;
      }
    }

    // Build namespace-qualified entries.
    final modPrefix = alias ?? _modulePrefix(path);
    final nsMap = <String, Set<String>>{};
    if (modPrefix.isNotEmpty) {
      final names = <String>{
        for (final b in localBindings) b.name,
        for (final d in localDataDecls) d.name,
        for (final d in localDataDecls)
          for (final c in d.ctors) c.name,
      };
      if (names.isNotEmpty) {
        nsMap[modPrefix] = names;
      }
    }

    return (
      bindings: localBindings,
      dataDecls: localDataDecls,
      corecursiveGroup: null,
      metas: MetaContext()..semInfos = <SemInfo>[],
      prescopeBindings: false,
      classRegistry: localClassRegistry,
      namespaceBindings: nsMap,
    );
  } finally {
    importState.pop();
  }
}

/// Elaborate a single `fun` into a [TopBinding].
/// Build implicit [SExpr] for a constraint applied to a type param:
/// `App(constraintExpr, Ident(paramName))`.
SExpr _constraintApp(SExpr constraint, String paramName) => SExpr(
  SAppKind(constraint, SExpr(SIdentKind(paramName), DoxaSpan.synthetic)),
  DoxaSpan.synthetic,
);

/// Build constraint binders for a type parameter with constraints.
/// Each constraint becomes an implicit binder: `(inst: Eq[A])`.
List<_FunBinder> _constraintBinders(SFunTypeParam tp) => [
  for (final c in tp.constraints)
    _FunBinder(
      'inst_${tp.name}_${c.hashCode}',
      _constraintApp(c, tp.name),
      Icit.implicit,
    ),
];

/// The binder order for a `fun`: type parameters in declaration order,
/// the explicit value parameters, then one implicit dictionary per
/// constraint in type-parameter order.
///
/// A constrained type parameter keeps the icity of its group: `[A: Eqb]`
/// is explicit, and constraints are accepted only on explicit groups. The
/// dictionary follows the explicit parameters so the class parameter is
/// solved from them before instance search runs, matching the projection's
/// order.
List<_FunBinder> _funBinders(SFunKind kind) => [
  for (final tp in kind.typeParams)
    _FunBinder(
      tp.name,
      tp.kind ?? const SExpr(STypeKind(null), DoxaSpan.synthetic),
      tp.isImplicit ? Icit.implicit : Icit.explicit,
      tp.span,
    ),
  for (var i = 0; i < kind.params.length; i++)
    _FunBinder(
      kind.params[i].$1,
      kind.params[i].$2,
      Icit.explicit,
      i < kind.paramSpans.length ? kind.paramSpans[i] : DoxaSpan.synthetic,
    ),
  for (final tp in kind.typeParams) ..._constraintBinders(tp),
];

TopBinding _elabFun(
  TopEnv topEnv,
  DoxaSpan span,
  SFunKind kind, {
  MetaContext? metas,
  Set<String> recursiveBlockMembers = const <String>{},
  String? recursiveOwner,
}) {
  _validateLevelParams(metas, kind.levelParams, span);
  final allBinders = _funBinders(kind);
  final funBodyTerm = _buildFunBody(
    topEnv,
    allBinders,
    kind.body,
    kind.returnType,
    metas: metas,
    recursiveBlockMembers: recursiveBlockMembers,
    recursiveOwner: recursiveOwner,
  );
  final funTypeTerm = _buildFunType(
    topEnv,
    allBinders,
    kind.returnType,
    metas: metas,
  );
  return TopBinding(
    name: kind.name,
    type: funTypeTerm,
    term: funBodyTerm,
    span: span,
    isOpaque: kind.isOpaque,
    levelParams: kind.levelParams,
  );
}

/// Elaborate a `fun ... and ...` block.
///
/// Discipline (matches Coq `Fixpoint ... with`, Lean `mutual def`,
/// Agda `mutual`):
///
///   1. Check duplicates within the block and against the enclosing
///      [topEnv].
///   2. Route an all-measured block to the shared measured encoder before
///      the structural walker. An unmeasured block runs the structural
///      walker on every member ([checkStructuralRecursion]). A mixed block
///      is rejected before either path produces terms.
///   3. Pass 1: elaborate each member's *signature* (type only)
///      against the outer [topEnv]. Signatures cannot reference
///      sibling members (the "header independence" limitation;
///      lifting it would require metavariables). Pre-build
///      [TopBinding]s whose [TopBinding.term] is [TUnknown] and whose
///      [TopBinding.isPreBinding] flag is set.
///   4. Pass 2: build a scratch [TopEnv] with all pre-bindings
///      registered, then elaborate each body against it. Sibling
///      and self references now resolve to the pre-registered
///      positions; TBound indices point at the right slots.
///   5. Returns both the fully-elaborated bindings and a
///      [CorecursiveGroup] describing the block. The CLI and test
///      harnesses use the group to pre-scope all members in Ctx
///      before type-checking any body (see bin/doxa.dart).
({
  List<TopBinding> bindings,
  List<DataDecl> dataDecls,
  CorecursiveGroup group,
  bool prescopeBindings,
})
_elabFunBlock(
  TopEnv topEnv,
  DoxaSpan blockSpan,
  List<SFunBlockMember> members, {
  MetaContext? metas,
}) {
  // Check duplicates within the block + against the outer env.
  final seen = <String, DoxaSpan>{};
  for (final m in members) {
    final f = m.fun;
    final prev = seen[f.name];
    if (prev != null) {
      throw DuplicateDeclaration(f.name, prev, m.span);
    }
    final existing = topEnv.spanOf(f.name);
    if (existing != null) {
      throw DuplicateDeclaration(
        f.name,
        existing,
        m.span,
        previousSource: _previousSource(topEnv, f.name),
      );
    }
    seen[f.name] = m.span;
  }

  // Measured mutual blocks are selected by their annotations, never by a
  // surface recursion scan. A block with no measured member keeps the
  // structural path unchanged. A mixed block is rejected before either
  // path can accept it.
  final measuredMembers = [
    for (final m in members)
      if (m.fun.decreases != null) m,
  ];
  if (members.length > 1 && measuredMembers.isNotEmpty) {
    for (final m in measuredMembers) {
      if (m.fun.structAnn != null) {
        throw DecreasesWithStruct(m.fun.name, m.span);
      }
    }
    if (measuredMembers.length != members.length) {
      final m = measuredMembers.first;
      throw DecreasesInMutualBlock(m.fun.name, m.span);
    }
  }
  final measuredMutual =
      members.length > 1 && measuredMembers.length == members.length;
  final memberNames = {for (final m in members) m.fun.name};
  // Reject a direct reference to the enclosing recursive function or a
  // block member inside a decreasing_by proof block before encoding or
  // running the block. The scan follows the tactic shadowing rules and
  // only examines explicit tactic expressions; T3 owns the generated-term
  // scan for auto and omega.
  for (final m in members) {
    _checkDecreasingBySelfReference(m.fun, memberNames);
  }
  final typedMeasures = <String, TypedMeasure>{};
  for (final m in members) {
    final fun = m.fun;
    _checkMeasureClausePreconditions(
      fun,
      m.span,
      checkRecursive: !measuredMutual,
    );
    final tby = fun.decreases;
    if (tby == null) continue;
    // Typed validation runs for every measure; unsupported end-to-end
    // shapes are rejected below instead of reaching an old encoder that
    // ignores or crashes on them.
    typedMeasures[fun.name] = checkTypedMeasure(
      topEnv,
      fun,
      blockMembers: memberNames,
      declarationSpan: m.span,
    );
  }

  if (measuredMutual) {
    return _elabMeasuredMutualBlock(
      topEnv,
      blockSpan,
      members,
      typedMeasures,
      metas: metas,
    );
  }

  // Single-parameter measures with match-bound recursion are elaborated
  // into the sound Acc.rect encoding. A call shape the encoder cannot
  // express (a recursor step binder) tries the general typed encoder;
  // the encoder never emits the parameter-free Acc.rect shape.
  final automated = <String, _EncodedFun>{};
  for (final m in members) {
    final tby = m.fun.decreases;
    if (tby == null) continue;
    final typed = typedMeasures[m.fun.name]!;
    if (tby.length >= 2) {
      // Keep the existing in-order two-parameter shape on the original
      // lexicographic-tuple encoder. Every other plain k-ary Nat tuple,
      // including reordered, later-parameter, and subset shapes, keeps the
      // T2.1 general Nat lexicographic encoder and `well-founded` encoding.
      // Shapes the general Nat encoder does not express use the typed
      // well-founded encoder, which also covers explicit relations,
      // dependent motives, and multi-component proof blocks.
      var encoded = false;
      if (tby.length == 2 &&
          m.fun.usingPairs == null &&
          m.fun.decreasingBy == null) {
        try {
          automated[m.fun.name] = _encodeLexFun(topEnv, m.fun);
          encoded = true;
        } on _MeasureEncodingUnsupported {
          // Try the general encoders below.
        }
      }
      if (!encoded && m.fun.usingPairs == null && m.fun.decreasingBy == null) {
        try {
          automated[m.fun.name] = _encodeGeneralLexFun(topEnv, m.fun);
          encoded = true;
        } on _MeasureEncodingUnsupported {
          // Try the general typed encoder below.
        }
      }
      if (!encoded) {
        try {
          automated[m.fun.name] = _encodeGeneralWfFun(topEnv, m.fun, typed);
          encoded = true;
        } on _MeasureEncodingUnsupported catch (e) {
          throw DecreasesUnsupportedMeasure(m.fun.name, e.reason, m.span);
        }
      }
      continue;
    }
    if (tby.length != 1) continue;
    if (m.fun.usingPairs != null) {
      try {
        automated[m.fun.name] = _encodeGeneralWfFun(topEnv, m.fun, typed);
      } on _MeasureEncodingUnsupported catch (e) {
        throw DecreasesUnsupportedMeasure(m.fun.name, e.reason, m.span);
      }
      continue;
    }
    try {
      automated[m.fun.name] = _encodeMeasuredFun(topEnv, m.fun, tby.first);
    } on _MeasureEncodingUnsupported catch (oldError) {
      try {
        automated[m.fun.name] = _encodeGeneralWfFun(topEnv, m.fun, typed);
      } on _MeasureEncodingUnsupported catch (_) {
        throw DecreasesUnsupportedMeasure(m.fun.name, oldError.reason, m.span);
      }
    } on DecreasesBadParams catch (oldError) {
      // The old single-measure encoder validates a narrow operation
      // vocabulary. A T1-valid library or compound expression routes to the
      // general typed encoder instead.
      try {
        automated[m.fun.name] = _encodeGeneralWfFun(topEnv, m.fun, typed);
      } on _MeasureEncodingUnsupported catch (_) {
        throw oldError;
      }
    } on DecreasesUnsupportedMeasure catch (oldError) {
      // A compound Nat measure the old encoder cannot express routes to the
      // general typed encoder, which either discharges it or names its
      // obligation. Shapes the general encoder cannot express keep the old
      // diagnostic.
      try {
        automated[m.fun.name] = _encodeGeneralWfFun(topEnv, m.fun, typed);
      } on _MeasureEncodingUnsupported catch (_) {
        throw oldError;
      }
    }
  }
  // Recursion check. Runs on every member BEFORE we elaborate any
  // body, so an unsound program fails early with a clean surface-level
  // error and no incomplete state.
  final memberDeclIdxs = <String, int>{
    for (final m in members) m.fun.name: _designatedArgIndex(m.fun) ?? 0,
  };
  final memberTypeParamCounts = <String, int>{
    for (final m in members) m.fun.name: _explicitTypeParamCount(m.fun),
  };
  final memberValueParamCounts = <String, int>{
    for (final m in members) m.fun.name: m.fun.params.length,
  };
  // Every member is pre-bound in the scratch environment. The generated-term
  // scan checks actual proof terms, including auto-only references.
  final blockIsRecursive = members.any(
    (m) =>
        !automated.containsKey(m.fun.name) &&
        (_hasRecursiveReference(m.fun.body, memberNames) ||
            _hasRecursiveReference(m.fun.returnType, memberNames)),
  );
  final unguardedCrossCalls = <_CrossCall>[];
  for (final m in members) {
    final tby = m.fun.decreases;
    if (tby != null) {
      if (!automated.containsKey(m.fun.name)) {
        throw DecreasesUnsupportedMeasure(
          m.fun.name,
          'the measured definition did not produce an encoded term',
          m.span,
        );
      }
    } else {
      _checkStructuralRecursion(
        m.fun,
        memberNames,
        memberDeclIdxs,
        memberTypeParamCounts: memberTypeParamCounts,
        memberValueParamCounts: memberValueParamCounts,
        callerName: m.fun.name,
        unguardedCrossCalls: unguardedCrossCalls,
        dataDecls: topEnv.dataDecls,
      );
    }
    // Validate {struct name} annotation even for non-recursive members.
    if (m.fun.structAnn != null &&
        _findParamIndex(m.fun, m.fun.structAnn!) < 0) {
      throw StructAnnotationNotFound(m.fun.name, m.fun.structAnn!, m.span);
    }
  }
  _analyzeCrossCallCycles(unguardedCrossCalls, memberNames);

  // Pass 1: elaborate each member's signature against the outer
  // topEnv. Sibling references in signatures would fail with
  // UnresolvedName here, the "header independence" limitation
  // (lifting it would require metavariables).
  final preBindings = <TopBinding>[];
  for (final m in members) {
    _validateLevelParams(metas, m.fun.levelParams, m.span);
    final retType = m.fun.returnType;
    final typeTerm = _buildFunType(
      topEnv,
      _funBinders(m.fun),
      retType,
      metas: metas,
    );
    preBindings.add(
      TopBinding(
        name: m.fun.name,
        type: typeTerm,
        // Pass 2 fills in the elaborated body; until then the value is
        // unknown, not a fake `Type 0`.
        term: const TUnknown(),
        span: m.span,
        isOpaque: true, // stays stuck as NTop during elaboration
        isPreBinding: true,
        levelParams: m.fun.levelParams,
      ),
    );
  }

  // Pass 2: elaborate each body against a scratch env with all
  // siblings pre-registered. Sibling refs within bodies emit
  // `TTop(sibling.name)`, NOT
  // position-indexed TBound, so the scratch env's bindings list
  // order doesn't matter. All that matters is that
  // `indexOfFromEnd(name)` succeeds at elab time. Because TTop is
  // name-indexed, a block mixing non-recursive and recursive members
  // cannot suffer index drift.
  final scratchEnv = TopEnv(
    [...topEnv.bindings, ...preBindings],
    topEnv.dataDecls,
    topEnv.classRegistry,
    topEnv.namespaceBindings,
    topEnv.importState,
  );
  final elaborated = <TopBinding>[];
  for (final m in members) {
    _validateLevelParams(metas, m.fun.levelParams, m.span);
    final encoded = automated[m.fun.name];
    final kind = encoded?.kind ?? m.fun;
    try {
      final built = _elabFun(
        scratchEnv,
        m.span,
        kind,
        metas: metas,
        recursiveBlockMembers: memberNames,
        recursiveOwner: m.fun.name,
      );
      elaborated.add(
        encoded == null
            ? built
            : TopBinding(
              name: built.name,
              type: built.type,
              term: built.term,
              span: built.span,
              recDecreasingArg: built.recDecreasingArg,
              recArity: built.recArity,
              isOpaque: built.isOpaque,
              levelParams: built.levelParams,
              terminationEncoding: encoded.encoding,
              nestedMeasuredMatch: encoded.nestedMeasuredMatch,
            ),
      );
    } on TacticFailed catch (e) {
      final obligation =
          encoded == null
              ? null
              : _obligationForSpan(encoded.obligations, e.span);
      if (obligation != null) {
        throw DecreasesProofFailed(
          m.fun.name,
          obligation.obligation,
          obligation.binders,
          e.span,
        );
      }
      rethrow;
    } on TacticIncomplete catch (e) {
      final obligation =
          encoded == null
              ? null
              : _obligationForSpan(encoded.obligations, e.span);
      if (obligation != null) {
        throw DecreasesProofFailed(
          m.fun.name,
          obligation.obligation,
          obligation.binders,
          e.span,
        );
      }
      rethrow;
    }
  }

  // Decide whether the block contains any actual recursion. If
  // not, we DON'T emit a CorecursiveGroup, the bindings are
  // independent of each other and the plain per-binding check-
  // time discipline is correct. CorecursiveGroup is only for
  // members that need self/sibling stubs during their own check
  // (i.e. for bodies that would otherwise evaluate a yet-unknown
  // value during type-checking).
  //
  // A measured member is recursive in the same sense as a structural
  // one: its own body calls it, so it needs the same VFun guard and
  // CorecursiveGroup stub during check time.
  final isRecursive = blockIsRecursive;

  if (!isRecursive) {
    return (
      bindings: elaborated,
      dataDecls: const <DataDecl>[],
      group: const CorecursiveGroup(<CorecursiveMember>[]),
      prescopeBindings: false,
    );
  }

  // Recursive: build the CorecursiveGroup. Each member paired with
  // its source SFunKind (provenance for later passes / diagnostics).
  final group = CorecursiveGroup([
    for (var i = 0; i < members.length; i++)
      CorecursiveMember(i, members[i].fun),
  ]);
  // Stamp guarded-reduction metadata onto each recursive member's
  // binding. The designated decreasing argument is the first explicit
  // value param (SPEC, Structural recursion), or the `{struct name}`
  // annotation if present. The metadata describes the ELABORATED lambda
  // telescope, which includes implicit type parameters and inserted
  // typeclass dictionaries. The dictionary binders follow the value
  // parameters, so the source value position is the same as the
  // elaborated position, but the metadata is derived from the elaborated
  // chain rather than assumed. A member with no value params has no
  // decreasing argument and is left unguarded (it can't recurse
  // structurally anyway).
  final guarded = <TopBinding>[];
  for (final b in elaborated) {
    final fun = members.firstWhere((m) => m.fun.name == b.name).fun;
    if (fun.params.isEmpty) {
      guarded.add(b);
      continue;
    }
    final int decreasing;
    final String designatedName;
    if (fun.structAnn != null) {
      decreasing = _findParamIndex(fun, fun.structAnn!);
      designatedName = fun.structAnn!;
      if (decreasing < 0) {
        throw StructAnnotationNotFound(
          fun.name,
          fun.structAnn!,
          members.firstWhere((m) => m.fun.name == b.name).span,
        );
      }
    } else if (fun.decreases != null) {
      throw DecreasesUnsupportedMeasure(
        fun.name,
        'a measured member must be encoded before guarded metadata is built',
        members.firstWhere((m) => m.fun.name == b.name).span,
      );
    } else {
      decreasing = fun.typeParams.length;
      designatedName = fun.params.first.$1;
    }
    final arity = _lambdaChainLength(b.term);
    final elaboratedDecreasing =
        _elaboratedBinderIndex(b.term, designatedName) ?? decreasing;
    guarded.add(
      TopBinding(
        name: b.name,
        type: b.type,
        term: b.term,
        span: b.span,
        recDecreasingArg: elaboratedDecreasing,
        recArity: arity,
        isOpaque: b.isOpaque,
        levelParams: b.levelParams,
        terminationEncoding: b.terminationEncoding,
        nestedMeasuredMatch: b.nestedMeasuredMatch,
      ),
    );
  }
  return (
    bindings: guarded,
    dataDecls: const <DataDecl>[],
    group: group,
    prescopeBindings: false,
  );
}

_WfComponent _mutualComponentAt(TypedMeasure typed, int index) {
  final component = typed.components[index];
  final carrier = component.carrierExpr;
  if (carrier == null) {
    throw DecreasesUnsupportedMeasure(
      typed.funName,
      'the carrier type cannot be encoded: '
      '${component.carrierError ?? 'unsupported carrier type form'}',
      component.measureExpr.span,
    );
  }
  final relation =
      component.natDefault
          ? _encId(component.relationName ?? 'ltRel')
          : component.relationExpr!;
  final proof =
      component.natDefault
          ? _encId(component.proofName ?? 'natWf')
          : component.proofExpr!;
  return _WfComponent(
    index: index,
    measureExpr: component.measureExpr,
    carrier: carrier,
    relation: relation,
    proof: proof,
    natDefault: component.natDefault,
    autoNat:
        component.natDefault ||
        (_isLtRelIdent(relation) && _isNatCarrierSurface(carrier)),
  );
}

_ElabState _mutualMeasureScopeState(TopEnv topEnv, MeasureScope scope) {
  final metas = MetaContext()..levelParams = scope.levelParams;
  var state = _shimState(topEnv, const _LocalNil(), metas: metas);
  for (final binder in scope.binders) {
    state = state.push(binder.name, binder.type, binder.span);
  }
  return state;
}

bool _mutualTermsConvert(
  TopEnv topEnv,
  MeasureScope leftScope,
  Term? left,
  MeasureScope rightScope,
  Term? right,
) {
  if (left == null || right == null) return left == right;
  final leftState = _mutualMeasureScopeState(topEnv, leftScope);
  final rightState = _mutualMeasureScopeState(topEnv, rightScope);
  final leftValue = eval(left, leftState.ctx.env);
  final rightValue = eval(right, rightState.ctx.env);
  final level =
      leftState.ctx.level > rightState.ctx.level
          ? leftState.ctx.level
          : rightState.ctx.level;
  return conv(
    level,
    leftValue,
    rightValue,
    dataDecls: topEnv.dataDecls,
    topBindings: topEnv._evaluatedEntries(),
  ).isOk;
}

bool _mutualTermHasOuterBinder(Term term, MeasureScope scope) {
  final indices = {
    for (var i = 0; i < scope.binders.length; i++) scope.binders.length - 1 - i,
  };
  return _termHasBoundIndex(term, indices);
}

final class _MutualTypeEnvironment {
  final List<SFunTypeParam> blockParams;
  final List<String> blockParamNames;
  final Map<String, SFunKind> renamedKinds;
  final Map<String, List<SExpr>> wrapperArgs;
  final Map<String, List<SExpr>> currentArgs;
  final Map<String, Map<String, SExpr>> replacements;
  final Map<String, SExpr> sharedReplacements;

  const _MutualTypeEnvironment({
    required this.blockParams,
    required this.blockParamNames,
    required this.renamedKinds,
    required this.wrapperArgs,
    required this.currentArgs,
    required this.replacements,
    required this.sharedReplacements,
  });

  SExpr rename(String memberName, SExpr expr) =>
      _substituteParentTypeParams(expr, replacements[memberName]!);

  SExpr renameShared(SExpr expr) =>
      _substituteParentTypeParams(expr, sharedReplacements);
}

_MutualTypeEnvironment _mutualTypeEnvironment(
  List<SFunBlockMember> members,
  List<String> blockParamNames,
) {
  final maxParams = members.fold<int>(
    0,
    (max, m) => m.fun.typeParams.length > max ? m.fun.typeParams.length : max,
  );
  if (blockParamNames.length != maxParams) {
    throw StateError('wrong mutual type-parameter count');
  }
  final blockParams = <SFunTypeParam>[];
  for (var i = 0; i < maxParams; i++) {
    SExpr? kind;
    for (final m in members) {
      if (i >= m.fun.typeParams.length) continue;
      final candidate = m.fun.typeParams[i].kind;
      if (candidate == null) continue;
      if (kind == null) {
        kind = candidate;
      } else if (!_sameSurface(kind, candidate)) {
        throw DecreasesUnsupportedMeasure(
          m.fun.name,
          'measured mutual members have incompatible type-parameter kinds '
          'at position ${i + 1}',
          m.span,
        );
      }
    }
    blockParams.add(SFunTypeParam(blockParamNames[i], kind, isImplicit: false));
  }

  final renamedKinds = <String, SFunKind>{};
  final wrapperArgs = <String, List<SExpr>>{};
  final currentArgs = <String, List<SExpr>>{};
  final replacements = <String, Map<String, SExpr>>{};
  final sharedReplacements = <String, SExpr>{
    for (var i = 0; i < members.first.fun.typeParams.length; i++)
      members.first.fun.typeParams[i].name: _encId(blockParamNames[i]),
  };
  for (final m in members) {
    final kind = m.fun;
    final rename = <String, SExpr>{
      for (var i = 0; i < kind.typeParams.length; i++)
        kind.typeParams[i].name: _encId(blockParamNames[i]),
    };
    replacements[kind.name] = rename;
    SExpr renameExpr(SExpr expr) => _substituteParentTypeParams(expr, rename);
    renamedKinds[kind.name] = SFunKind(
      kind.name,
      [
        for (var i = 0; i < kind.typeParams.length; i++)
          SFunTypeParam(
            blockParamNames[i],
            kind.typeParams[i].kind == null
                ? null
                : renameExpr(kind.typeParams[i].kind!),
            isImplicit: kind.typeParams[i].isImplicit,
            constraints: [
              for (final c in kind.typeParams[i].constraints) renameExpr(c),
            ],
            span: kind.typeParams[i].span,
          ),
      ],
      [for (final p in kind.params) (p.$1, renameExpr(p.$2))],
      renameExpr(kind.returnType),
      renameExpr(kind.body),
      isOpaque: kind.isOpaque,
      structAnn: kind.structAnn,
      decreases:
          kind.decreases == null
              ? null
              : [for (final e in kind.decreases!) renameExpr(e)],
      usingPairs:
          kind.usingPairs == null
              ? null
              : [
                for (final pair in kind.usingPairs!)
                  SUsingPair(
                    renameExpr(pair.relation),
                    renameExpr(pair.proof),
                    pair.span,
                  ),
              ],
      usingSpan: kind.usingSpan,
      decreasingBy:
          kind.decreasingBy == null ? null : renameExpr(kind.decreasingBy!),
      paramSpans: kind.paramSpans,
      levelParams: kind.levelParams,
    );
    wrapperArgs[kind.name] = [
      for (var i = 0; i < maxParams; i++)
        i < kind.typeParams.length
            ? _encId(kind.typeParams[i].name)
            : _encId('Nat'),
    ];
    currentArgs[kind.name] = [
      for (var i = 0; i < maxParams; i++)
        i < kind.typeParams.length ? _encId(blockParamNames[i]) : _encId('Nat'),
    ];
  }
  return _MutualTypeEnvironment(
    blockParams: blockParams,
    blockParamNames: blockParamNames,
    renamedKinds: renamedKinds,
    wrapperArgs: wrapperArgs,
    currentArgs: currentArgs,
    replacements: replacements,
    sharedReplacements: sharedReplacements,
  );
}

List<_WfComponent> _sharedMutualComponents(
  TopEnv topEnv,
  List<SFunBlockMember> members,
  Map<String, TypedMeasure> typedMeasures,
) {
  final firstMember = members.first;
  final firstTyped = typedMeasures[firstMember.fun.name]!;
  final arity = firstTyped.components.length;
  if (arity == 0) {
    throw DecreasesUnsupportedMeasure(
      firstMember.fun.name,
      'measured mutual blocks need at least one measure component',
      firstMember.span,
    );
  }
  for (final member in members.skip(1)) {
    final count = typedMeasures[member.fun.name]!.components.length;
    if (count != arity) {
      throw DecreasesUnsupportedMeasure(
        member.fun.name,
        'measured mutual members must have the same number of measure '
        'components: expected $arity but found $count',
        member.span,
      );
    }
  }
  final shared = [
    for (var i = 0; i < arity; i++) _mutualComponentAt(firstTyped, i),
  ];
  if (arity > 1) {
    for (final member in members) {
      final typed = typedMeasures[member.fun.name]!;
      for (var i = 0; i < arity; i++) {
        _mutualComponentAt(typed, i);
      }
    }
  }
  for (final member in members.skip(1)) {
    final typed = typedMeasures[member.fun.name]!;
    for (var i = 0; i < arity; i++) {
      final first = firstTyped.components[i];
      final other = typed.components[i];
      final agrees =
          _mutualTermsConvert(
            topEnv,
            firstTyped.declarationScope,
            first.carrierTerm,
            typed.declarationScope,
            other.carrierTerm,
          ) &&
          _mutualTermsConvert(
            topEnv,
            firstTyped.relationScope,
            first.relationTerm,
            typed.relationScope,
            other.relationTerm,
          ) &&
          _mutualTermsConvert(
            topEnv,
            firstTyped.relationScope,
            first.proofTerm,
            typed.relationScope,
            other.proofTerm,
          );
      if (!agrees) {
        throw DecreasesUnsupportedMeasure(
          member.fun.name,
          'the shared measure carrier, relation, and well-foundedness proof '
          'must agree by definitional equality'
          '${arity > 1 ? ' at component ${i + 1}' : ''}',
          member.span,
        );
      }
    }
  }
  for (final member in members) {
    if (member.fun.levelParams.isNotEmpty) {
      throw DecreasesUnsupportedMeasure(
        member.fun.name,
        'measured mutual members with level parameters are not supported '
        'by the shared Type 0 encoding',
        member.span,
      );
    }
  }
  final hasSharedTypeParams = members.any((m) => m.fun.typeParams.isNotEmpty);
  if (!hasSharedTypeParams) {
    for (var i = 0; i < arity; i++) {
      final first = firstTyped.components[i];
      final firstRelation = first.relationTerm;
      final firstProof = first.proofTerm;
      final hasOuterBinder =
          _mutualTermHasOuterBinder(
            first.carrierTerm,
            firstTyped.declarationScope,
          ) ||
          (firstRelation != null &&
              _mutualTermHasOuterBinder(
                firstRelation,
                firstTyped.relationScope,
              )) ||
          (firstProof != null &&
              _mutualTermHasOuterBinder(firstProof, firstTyped.relationScope));
      if (hasOuterBinder) {
        throw DecreasesUnsupportedMeasure(
          firstMember.fun.name,
          'the shared carrier, relation, and well-foundedness proof must be '
          'closed over member binders'
          '${arity > 1 ? ' at component ${i + 1}' : ''}',
          firstMember.span,
        );
      }
    }
  }
  return shared;
}

_WfComponent _normalizedMutualComponent(
  _WfComponent shared,
  TypedMeasure typed, {
  SExpr? measureExpr,
  SExpr? carrier,
  SExpr? relation,
  SExpr? proof,
  int? componentIndex,
}) {
  final index = componentIndex ?? 0;
  return _WfComponent(
    index: index,
    measureExpr: measureExpr ?? typed.components[index].measureExpr,
    carrier: carrier ?? shared.carrier,
    relation: relation ?? shared.relation,
    proof: proof ?? shared.proof,
    natDefault: shared.natDefault,
    autoNat: shared.autoNat,
  );
}

List<_FunBinder> _mutualBinders(SFunKind kind, int sharedTypeParamCount) {
  final binders = _funBinders(kind);
  if (sharedTypeParamCount == 0) return binders;
  return binders.skip(kind.typeParams.length).toList();
}

SExpr _mutualDomainBranch(
  SFunKind kind,
  _WfComponent shared,
  SExpr measureIndex, {
  int sharedTypeParamCount = 0,
}) {
  var result = _encArrow(
    _encEqSurface(shared.carrier, kind.decreases!.single, measureIndex),
    kind.returnType,
  );
  for (final binder in _mutualBinders(kind, sharedTypeParamCount).reversed) {
    result = SExpr(
      SPiKind(
        binder.name,
        binder.type,
        result,
        icit: binder.icit,
        paramSpan: binder.span,
      ),
      DoxaSpan.synthetic,
    );
  }
  return result;
}

void _collectMutualMemberNames(SFunKind kind, Set<String> out) {
  _collectAllSurfaceNames(kind.body, out);
  _collectAllSurfaceNames(kind.returnType, out);
  for (final p in kind.params) {
    out.add(p.$1);
    _collectAllSurfaceNames(p.$2, out);
  }
  for (final tp in kind.typeParams) {
    out.add(tp.name);
    if (tp.kind != null) _collectAllSurfaceNames(tp.kind!, out);
    for (final c in tp.constraints) {
      _collectAllSurfaceNames(c, out);
      out.add('inst_${tp.name}_${c.hashCode}');
    }
  }
  for (final e in kind.decreases ?? const <SExpr>[]) {
    _collectAllSurfaceNames(e, out);
  }
  for (final pair in kind.usingPairs ?? const <SUsingPair>[]) {
    _collectAllSurfaceNames(pair.relation, out);
    _collectAllSurfaceNames(pair.proof, out);
  }
  if (kind.decreasingBy != null) {
    _collectAllSurfaceNames(kind.decreasingBy!, out);
  }
  if (kind.structAnn != null) out.add(kind.structAnn!);
  out.addAll(kind.levelParams);
}

({
  List<TopBinding> bindings,
  List<DataDecl> dataDecls,
  CorecursiveGroup group,
  bool prescopeBindings,
})
_elabMeasuredMutualBlock(
  TopEnv topEnv,
  DoxaSpan blockSpan,
  List<SFunBlockMember> members,
  Map<String, TypedMeasure> typedMeasures, {
  MetaContext? metas,
}) {
  final meta = metas ?? MetaContext();
  final memberNames = {for (final m in members) m.fun.name};
  for (final member in members) {
    final hit = _findFreeSurfaceReference(member.fun.returnType, memberNames);
    if (hit != null) {
      throw NonStructuralRecursion(hit.name, hit.span);
    }
  }
  final sharedComponents = _sharedMutualComponents(
    topEnv,
    members,
    typedMeasures,
  );
  if (sharedComponents.length > 1) {
    return _elabMeasuredMutualTupleBlock(
      topEnv,
      blockSpan,
      members,
      typedMeasures,
      sharedComponents,
      metas: meta,
    );
  }
  final shared = sharedComponents.single;

  final usedNames = <String>{
    for (final b in topEnv.bindings) b.name,
    for (final d in topEnv.dataDecls) d.name,
    for (final d in topEnv.dataDecls)
      for (final c in d.ctors) c.name,
    ...memberNames,
  };
  for (final m in members) {
    _collectMutualMemberNames(m.fun, usedNames);
  }
  final baseName = '_mutual_${members.map((m) => m.fun.name).join('_')}';
  String freshDeclaration(String suffix) {
    final base = '$baseName$suffix';
    var candidate = base;
    var suffixNumber = 2;
    while (!usedNames.add(candidate)) {
      candidate = '${base}_$suffixNumber';
      suffixNumber++;
    }
    return candidate;
  }

  final tagName = freshDeclaration('__tag');
  final domainName = freshDeclaration('__domain');
  final blockName = freshDeclaration('__block');
  final tagNames = <String, String>{
    for (final m in members)
      m.fun.name: freshDeclaration('__tag_${m.fun.name}'),
  };
  final maxTypeParams = members.fold<int>(
    0,
    (max, m) => m.fun.typeParams.length > max ? m.fun.typeParams.length : max,
  );
  final blockParamNames = [
    for (var i = 0; i < maxTypeParams; i++) freshDeclaration('__type_$i'),
  ];
  final typeEnvironment = _mutualTypeEnvironment(members, blockParamNames);
  for (final kind in typeEnvironment.renamedKinds.values) {
    _collectMutualMemberNames(kind, usedNames);
  }
  final blockTypeArgs = [for (final name in blockParamNames) _encId(name)];
  _WfComponent normalizedComponent(String name) {
    final typed = typedMeasures[name]!;
    return _normalizedMutualComponent(
      shared,
      typed,
      measureExpr: typeEnvironment.rename(
        name,
        typed.components.single.measureExpr,
      ),
      carrier: typeEnvironment.renameShared(shared.carrier),
      relation: typeEnvironment.renameShared(shared.relation),
      proof: typeEnvironment.renameShared(shared.proof),
    );
  }

  final blockShared = normalizedComponent(members.first.fun.name);
  final localFresh = _WfFresh(usedNames);
  final qName = localFresh.fresh('__wf_q');
  final xName = localFresh.fresh('__wf_x');
  final accName = localFresh.fresh('__wf_acc');
  final ihName = localFresh.fresh('__wf_ih');
  final yName = localFresh.fresh('__wf_y');
  final stepTagName = localFresh.fresh('__wf_tag');
  final stepMotiveTagName = localFresh.fresh('__wf_step_motive_tag');
  final ihTagName = localFresh.fresh('__wf_ih_tag');
  final motiveAccName = localFresh.fresh('__wf_motive_acc');
  final motiveTagName = localFresh.fresh('__wf_motive_tag');
  final blockTagName = localFresh.fresh('__wf_block_tag');
  final proofFnName = localFresh.fresh('__wf_proof_fn');
  final proofXName = localFresh.fresh('__wf_proof_x');
  const typeSort = SExpr(STypeKind(null), DoxaSpan.synthetic);
  final tagType = _encId(tagName);
  SExpr domainType(SExpr index, SExpr tag) =>
      _encApply(_encId(domainName), [...blockTypeArgs, index, tag]);

  final tagKind = SDataKind(tagName, const <(String, SExpr?)>[], typeSort, [
    for (final m in members)
      SCtorDecl(
        tagNames[m.fun.name]!,
        _encApply(tagType, const <SExpr>[]),
        m.span,
      ),
  ]);
  final tagData = _elabData(topEnv, blockSpan, tagKind, metas: meta);
  final tagEnv = TopEnv(
    topEnv.bindings,
    [...topEnv.dataDecls, tagData],
    topEnv.classRegistry,
    topEnv.namespaceBindings,
    topEnv.importState,
  );
  final recBindings = _makeRecBindings(tagEnv, tagData, blockSpan);
  var scratch = TopEnv(
    [...topEnv.bindings, ...recBindings],
    [...topEnv.dataDecls, tagData],
    topEnv.classRegistry,
    {
      ...topEnv.namespaceBindings,
      tagName: {
        ...{for (final b in recBindings) b.name},
        ...tagNames.values,
      },
    },
    topEnv.importState,
  );
  final bindings = <TopBinding>[...recBindings];
  final dataDecls = <DataDecl>[tagData];

  final domainBody = SExpr(
    SMatchKind(_encId(stepTagName), null, [
      for (final m in members)
        SMatchCase(
          tagNames[m.fun.name]!,
          const <String>[],
          _mutualDomainBranch(
            typeEnvironment.renamedKinds[m.fun.name]!,
            normalizedComponent(m.fun.name),
            _encId(qName),
            sharedTypeParamCount: typeEnvironment.blockParams.length,
          ),
          m.span,
        ),
    ]),
    blockSpan,
  );
  final domainKind = SFunKind(
    domainName,
    typeEnvironment.blockParams,
    [(qName, blockShared.carrier), (stepTagName, tagType)],
    typeSort,
    domainBody,
  );
  final domainBinding = _elabFun(scratch, blockSpan, domainKind, metas: meta);
  bindings.add(domainBinding);
  scratch = TopEnv(
    [...scratch.bindings, domainBinding],
    scratch.dataDecls,
    scratch.classRegistry,
    scratch.namespaceBindings,
    scratch.importState,
  );

  final mutualMembers = <String, _MutualMemberEncoding>{
    for (final m in members)
      m.fun.name: _MutualMemberEncoding(
        kind: typeEnvironment.renamedKinds[m.fun.name]!,
        typed: typedMeasures[m.fun.name]!,
        component: normalizedComponent(m.fun.name),
        components: [normalizedComponent(m.fun.name)],
        tag: tagNames[m.fun.name]!,
      ),
  };
  final rewrittenBodies = <String, SExpr>{};
  final rewriters = <String, _GeneralWfEncodingRewriter>{};
  for (final m in members) {
    final kind = typeEnvironment.renamedKinds[m.fun.name]!;
    final component = normalizedComponent(kind.name);
    final proofBlock = kind.decreasingBy;
    final proofByKind =
        proofBlock != null && proofBlock.kind is SByKind
            ? proofBlock.kind as SByKind
            : null;
    if (proofByKind != null && proofByKind.hasArmLabels) {
      _validateDecreasingByLabelsBasic(kind.name, proofByKind, proofBlock!);
    }
    final eqName = localFresh.fresh('__wf_eq');
    final rewriter = _GeneralWfEncodingRewriter(
      topEnv: scratch,
      kind: kind,
      components: [component],
      paramNames: [for (final p in kind.params) p.$1],
      paramTypes: [for (final p in kind.params) p.$2],
      ihNames: [ihName],
      eqNames: [eqName],
      xNames: [xName],
      proofBlock: proofBlock,
      proofByKind: proofByKind,
      fresh: localFresh,
      mutualMembers: mutualMembers,
      mutualTypeParams: typeEnvironment.blockParams,
      mutualCurrentTypeArgs: typeEnvironment.currentArgs[kind.name]!,
    );
    try {
      rewrittenBodies[kind.name] = rewriter.rewriteWithEqInMatchArms(kind.body);
      if (proofByKind != null && proofByKind.hasArmLabels) {
        _validateDecreasingByLabelsAgainstCount(
          kind.name,
          proofByKind,
          proofBlock!,
          rewriter.callSites,
        );
      } else if (proofBlock != null && rewriter.callSites != 1) {
        throw _MeasureEncodingUnsupported(
          'the decreasing_by block supports one recursive call site; '
          '${rewriter.callSites} found',
        );
      }
      rewriters[kind.name] = rewriter;
    } on _MeasureEncodingUnsupported catch (e) {
      throw DecreasesUnsupportedMeasure(kind.name, e.reason, m.span);
    }
  }
  if (shared.natDefault) {
    for (final name in const ['ltRel', 'natWf']) {
      if (topEnv.spanOf(name) == null) {
        throw DecreasesLibraryMissing(
          members.first.fun.name,
          name,
          members.first.fun.decreases!.single.span,
        );
      }
    }
  }
  for (final rewriter in rewriters.values) {
    for (final lemma in rewriter.usedNatLemmas) {
      if (topEnv.spanOf(lemma) == null) {
        throw DecreasesLibraryMissing(
          rewriter.kind.name,
          lemma,
          rewriter.components.first.measureExpr.span,
        );
      }
    }
  }

  final stepArms = <SMatchCaseArm>[
    for (final m in members)
      () {
        final kind = typeEnvironment.renamedKinds[m.fun.name]!;
        final component = normalizedComponent(kind.name);
        final eqName = rewriters[kind.name]!.eqNames.single;
        var armBody = rewrittenBodies[kind.name]!;
        if (!rewriters[kind.name]!.eqBindersInMatchArms) {
          armBody = _encLam(
            eqName,
            _encEqSurface(
              component.carrier,
              component.measureExpr,
              _encId(xName),
            ),
            armBody,
          );
        }
        for (final binder
            in _mutualBinders(
              kind,
              typeEnvironment.blockParams.length,
            ).reversed) {
          armBody = SExpr(
            SLamKind(
              binder.name,
              binder.type,
              armBody,
              icit: binder.icit,
              paramSpan: binder.span,
            ),
            DoxaSpan.synthetic,
          );
        }
        return SMatchCase(
          tagNames[kind.name]!,
          const <String>[],
          armBody,
          m.span,
        );
      }(),
  ];
  var stepBody = SExpr(
    SMatchKind(
      _encId(stepTagName),
      _encLam(
        stepMotiveTagName,
        tagType,
        domainType(_encId(xName), _encId(stepMotiveTagName)),
      ),
      stepArms,
    ),
    blockSpan,
  );
  stepBody = _encLam(stepTagName, tagType, stepBody);
  final ihType = _encPi(
    yName,
    blockShared.carrier,
    _encArrow(
      _wfRelApply(blockShared, _encId(yName), _encId(xName)),
      _encPi(ihTagName, tagType, domainType(_encId(yName), _encId(ihTagName))),
    ),
  );
  stepBody = _encLam(ihName, ihType, stepBody);
  final accessorType = _encPi(
    yName,
    blockShared.carrier,
    _encArrow(
      _wfRelApply(blockShared, _encId(yName), _encId(xName)),
      _encApply(_encId('Acc'), [
        blockShared.carrier,
        blockShared.relation,
        _encId(yName),
      ]),
    ),
  );
  stepBody = _encLam(accName, accessorType, stepBody);
  stepBody = _encLam(xName, blockShared.carrier, stepBody);

  final motive = _encLam(
    qName,
    blockShared.carrier,
    _encLam(
      motiveAccName,
      _encApply(_encId('Acc'), [
        blockShared.carrier,
        blockShared.relation,
        _encId(qName),
      ]),
      _encPi(
        motiveTagName,
        tagType,
        domainType(_encId(qName), _encId(motiveTagName)),
      ),
    ),
  );
  final proofType = _encPi(
    proofXName,
    blockShared.carrier,
    _encApply(_encId('Acc'), [
      blockShared.carrier,
      blockShared.relation,
      _encId(proofXName),
    ]),
  );
  final wfArg = _encApply(
    _encLam(
      proofFnName,
      proofType,
      _encApply(_encId(proofFnName), [_encId(qName)]),
    ),
    [blockShared.proof],
  );
  final blockBody = _encApply(_encDot('Acc', 'rect'), [
    blockShared.carrier,
    blockShared.relation,
    motive,
    _encId(qName),
    stepBody,
    wfArg,
  ]);
  final blockKind = SFunKind(
    blockName,
    typeEnvironment.blockParams,
    [(qName, blockShared.carrier)],
    _encPi(
      blockTagName,
      tagType,
      domainType(_encId(qName), _encId(blockTagName)),
    ),
    blockBody,
  );
  DecreasesProofFailed? proofFailure(DoxaSpan span) {
    for (final rewriter in rewriters.values) {
      final obligation = _obligationForSpan(rewriter.callObligations, span);
      if (obligation != null) {
        return DecreasesProofFailed(
          rewriter.kind.name,
          obligation.obligation,
          obligation.binders,
          span,
        );
      }
    }
    return null;
  }

  final TopBinding blockBinding;
  try {
    blockBinding = _elabFun(
      scratch,
      blockSpan,
      blockKind,
      metas: meta,
      recursiveBlockMembers: memberNames,
      recursiveOwner: members.first.fun.name,
    );
  } on TacticFailed catch (e) {
    final failure = proofFailure(e.span);
    if (failure != null) throw failure;
    rethrow;
  } on TacticIncomplete catch (e) {
    final failure = proofFailure(e.span);
    if (failure != null) throw failure;
    rethrow;
  }
  bindings.add(blockBinding);
  scratch = TopEnv(
    [...scratch.bindings, blockBinding],
    scratch.dataDecls,
    scratch.classRegistry,
    scratch.namespaceBindings,
    scratch.importState,
  );

  for (final m in members) {
    final kind = m.fun;
    var body = _encApply(_encId(blockName), [
      ...typeEnvironment.wrapperArgs[kind.name]!,
      kind.decreases!.single,
      _encId(tagNames[kind.name]!),
    ]);
    body = _encApply(body, [
      for (final p in kind.params) _encId(p.$1),
      _encId('refl'),
    ]);
    final wrapperKind = SFunKind(
      kind.name,
      kind.typeParams,
      kind.params,
      kind.returnType,
      body,
      isOpaque: kind.isOpaque,
      decreases: kind.decreases,
      usingPairs: kind.usingPairs,
      usingSpan: kind.usingSpan,
      decreasingBy: kind.decreasingBy,
      paramSpans: kind.paramSpans,
      levelParams: kind.levelParams,
    );
    final built = _elabFun(scratch, m.span, wrapperKind, metas: meta);
    bindings.add(
      TopBinding(
        name: built.name,
        type: built.type,
        term: built.term,
        span: built.span,
        isOpaque: built.isOpaque,
        levelParams: built.levelParams,
        terminationEncoding: 'mutual-wf',
      ),
    );
    final wrapper = bindings.last;
    scratch = TopEnv(
      [...scratch.bindings, wrapper],
      scratch.dataDecls,
      scratch.classRegistry,
      scratch.namespaceBindings,
      scratch.importState,
    );
  }

  return (
    bindings: bindings,
    dataDecls: dataDecls,
    group: const CorecursiveGroup(<CorecursiveMember>[]),
    prescopeBindings: true,
  );
}

/// Elaborates a measured mutual block with a shared measure tuple.
///
/// Each `Acc.rect` level handles one component. The tag-indexed domain carries
/// all component indices and equality arguments. At a call decreasing level
/// `d`, later indices are instantiated with the callee measures, so their
/// equality arguments are reflexive and later components remain unrestricted.
({
  List<TopBinding> bindings,
  List<DataDecl> dataDecls,
  CorecursiveGroup group,
  bool prescopeBindings,
})
_elabMeasuredMutualTupleBlock(
  TopEnv topEnv,
  DoxaSpan blockSpan,
  List<SFunBlockMember> members,
  Map<String, TypedMeasure> typedMeasures,
  List<_WfComponent> sharedComponents, {
  MetaContext? metas,
}) {
  final meta = metas ?? MetaContext();
  final memberNames = {for (final m in members) m.fun.name};
  for (final member in members) {
    final hit = _findFreeSurfaceReference(member.fun.returnType, memberNames);
    if (hit != null) {
      throw NonStructuralRecursion(hit.name, hit.span);
    }
  }

  final usedNames = <String>{
    for (final b in topEnv.bindings) b.name,
    for (final d in topEnv.dataDecls) d.name,
    for (final d in topEnv.dataDecls)
      for (final c in d.ctors) c.name,
    ...memberNames,
  };
  for (final m in members) {
    _collectMutualMemberNames(m.fun, usedNames);
  }
  final baseName = '_mutual_${members.map((m) => m.fun.name).join('_')}';
  String freshDeclaration(String suffix) {
    final base = '$baseName$suffix';
    var candidate = base;
    var suffixNumber = 2;
    while (!usedNames.add(candidate)) {
      candidate = '${base}_$suffixNumber';
      suffixNumber++;
    }
    return candidate;
  }

  final tagName = freshDeclaration('__tag');
  final domainName = freshDeclaration('__domain');
  final blockName = freshDeclaration('__block');
  final tagNames = <String, String>{
    for (final m in members)
      m.fun.name: freshDeclaration('__tag_${m.fun.name}'),
  };
  final maxTypeParams = members.fold<int>(
    0,
    (max, m) => m.fun.typeParams.length > max ? m.fun.typeParams.length : max,
  );
  final blockParamNames = [
    for (var i = 0; i < maxTypeParams; i++) freshDeclaration('__type_$i'),
  ];
  final typeEnvironment = _mutualTypeEnvironment(members, blockParamNames);
  for (final kind in typeEnvironment.renamedKinds.values) {
    _collectMutualMemberNames(kind, usedNames);
  }
  final blockTypeArgs = [for (final name in blockParamNames) _encId(name)];
  final componentCount = sharedComponents.length;
  List<_WfComponent> normalizedComponents(String name) {
    final typed = typedMeasures[name]!;
    return [
      for (var i = 0; i < componentCount; i++)
        _normalizedMutualComponent(
          sharedComponents[i],
          typed,
          measureExpr: typeEnvironment.rename(
            name,
            typed.components[i].measureExpr,
          ),
          carrier: typeEnvironment.renameShared(sharedComponents[i].carrier),
          relation: typeEnvironment.renameShared(sharedComponents[i].relation),
          proof: typeEnvironment.renameShared(sharedComponents[i].proof),
          componentIndex: i,
        ),
    ];
  }

  final blockShared = normalizedComponents(members.first.fun.name);
  final localFresh = _WfFresh(usedNames);
  final qNames = [
    for (var i = 0; i < componentCount; i++) localFresh.fresh('__wf_q'),
  ];
  final indexNames = [
    for (var i = 0; i < componentCount; i++) localFresh.fresh('__wf_index'),
  ];
  final xNames = [
    for (var i = 0; i < componentCount; i++) localFresh.fresh('__wf_x'),
  ];
  final accNames = [
    for (var i = 0; i < componentCount; i++) localFresh.fresh('__wf_acc'),
  ];
  final ihNames = [
    for (var i = 0; i < componentCount; i++) localFresh.fresh('__wf_ih'),
  ];
  final yNames = [
    for (var i = 0; i < componentCount; i++) localFresh.fresh('__wf_y'),
  ];
  final motiveAccNames = [
    for (var i = 0; i < componentCount; i++)
      localFresh.fresh('__wf_motive_acc'),
  ];
  final motiveTagNames = [
    for (var i = 0; i < componentCount; i++)
      localFresh.fresh('__wf_motive_tag'),
  ];
  final ihTagNames = [
    for (var i = 0; i < componentCount; i++) localFresh.fresh('__wf_ih_tag'),
  ];
  final proofFnNames = [
    for (var i = 0; i < componentCount; i++) localFresh.fresh('__wf_proof_fn'),
  ];
  final proofXNames = [
    for (var i = 0; i < componentCount; i++) localFresh.fresh('__wf_proof_x'),
  ];
  final stepTagName = localFresh.fresh('__wf_tag');
  final stepMotiveTagName = localFresh.fresh('__wf_step_motive_tag');
  final blockTagName = localFresh.fresh('__wf_block_tag');
  const typeSort = SExpr(STypeKind(null), DoxaSpan.synthetic);
  final tagType = _encId(tagName);
  SExpr domainType(List<SExpr> indices, SExpr tag) =>
      _encApply(_encId(domainName), [...blockTypeArgs, ...indices, tag]);

  final tagKind = SDataKind(tagName, const <(String, SExpr?)>[], typeSort, [
    for (final m in members)
      SCtorDecl(
        tagNames[m.fun.name]!,
        _encApply(tagType, const <SExpr>[]),
        m.span,
      ),
  ]);
  final tagData = _elabData(topEnv, blockSpan, tagKind, metas: meta);
  final tagEnv = TopEnv(
    topEnv.bindings,
    [...topEnv.dataDecls, tagData],
    topEnv.classRegistry,
    topEnv.namespaceBindings,
    topEnv.importState,
  );
  final recBindings = _makeRecBindings(tagEnv, tagData, blockSpan);
  var scratch = TopEnv(
    [...topEnv.bindings, ...recBindings],
    [...topEnv.dataDecls, tagData],
    topEnv.classRegistry,
    {
      ...topEnv.namespaceBindings,
      tagName: {
        ...{for (final b in recBindings) b.name},
        ...tagNames.values,
      },
    },
    topEnv.importState,
  );
  final bindings = <TopBinding>[...recBindings];
  final dataDecls = <DataDecl>[tagData];

  SExpr domainBranch(SFunKind kind, List<_WfComponent> components) {
    var result = kind.returnType;
    for (var i = componentCount - 1; i >= 0; i--) {
      result = _encArrow(
        _encEqSurface(
          components[i].carrier,
          components[i].measureExpr,
          _encId(indexNames[i]),
        ),
        result,
      );
    }
    for (final binder
        in _mutualBinders(kind, typeEnvironment.blockParams.length).reversed) {
      result = SExpr(
        SPiKind(
          binder.name,
          binder.type,
          result,
          icit: binder.icit,
          paramSpan: binder.span,
        ),
        DoxaSpan.synthetic,
      );
    }
    return result;
  }

  final domainBody = SExpr(
    SMatchKind(_encId(stepTagName), null, [
      for (final m in members)
        SMatchCase(
          tagNames[m.fun.name]!,
          const <String>[],
          domainBranch(
            typeEnvironment.renamedKinds[m.fun.name]!,
            normalizedComponents(m.fun.name),
          ),
          m.span,
        ),
    ]),
    blockSpan,
  );
  final domainKind = SFunKind(
    domainName,
    typeEnvironment.blockParams,
    [
      for (var i = 0; i < componentCount; i++)
        (indexNames[i], blockShared[i].carrier),
      (stepTagName, tagType),
    ],
    typeSort,
    domainBody,
  );
  final domainBinding = _elabFun(scratch, blockSpan, domainKind, metas: meta);
  bindings.add(domainBinding);
  scratch = TopEnv(
    [...scratch.bindings, domainBinding],
    scratch.dataDecls,
    scratch.classRegistry,
    scratch.namespaceBindings,
    scratch.importState,
  );

  final mutualMembers = <String, _MutualMemberEncoding>{
    for (final m in members)
      m.fun.name: _MutualMemberEncoding(
        kind: typeEnvironment.renamedKinds[m.fun.name]!,
        typed: typedMeasures[m.fun.name]!,
        component: normalizedComponents(m.fun.name).first,
        components: normalizedComponents(m.fun.name),
        tag: tagNames[m.fun.name]!,
      ),
  };
  final rewrittenBodies = <String, SExpr>{};
  final rewriters = <String, _GeneralWfEncodingRewriter>{};
  final memberEqNames = <String, List<String>>{};
  for (final m in members) {
    final kind = typeEnvironment.renamedKinds[m.fun.name]!;
    final components = normalizedComponents(kind.name);
    final proofBlock = kind.decreasingBy;
    final proofByKind =
        proofBlock != null && proofBlock.kind is SByKind
            ? proofBlock.kind as SByKind
            : null;
    if (proofByKind != null && proofByKind.hasArmLabels) {
      _validateDecreasingByLabelsBasic(kind.name, proofByKind, proofBlock!);
    }
    final eqNames = [
      for (var i = 0; i < componentCount; i++) localFresh.fresh('__wf_eq'),
    ];
    memberEqNames[kind.name] = eqNames;
    final rewriter = _GeneralWfEncodingRewriter(
      topEnv: scratch,
      kind: kind,
      components: components,
      paramNames: [for (final p in kind.params) p.$1],
      paramTypes: [for (final p in kind.params) p.$2],
      ihNames: ihNames,
      eqNames: eqNames,
      xNames: xNames,
      proofBlock: proofBlock,
      proofByKind: proofByKind,
      fresh: localFresh,
      mutualMembers: mutualMembers,
      mutualTypeParams: typeEnvironment.blockParams,
      mutualCurrentTypeArgs: typeEnvironment.currentArgs[kind.name]!,
    );
    try {
      rewrittenBodies[kind.name] = rewriter.rewrite(kind.body);
      if (proofByKind != null && proofByKind.hasArmLabels) {
        _validateDecreasingByLabelsAgainstCount(
          kind.name,
          proofByKind,
          proofBlock!,
          rewriter.callSites,
        );
      } else if (proofBlock != null && rewriter.callSites != 1) {
        throw _MeasureEncodingUnsupported(
          'the decreasing_by block supports one recursive call site; '
          '${rewriter.callSites} found',
        );
      }
      rewriters[kind.name] = rewriter;
    } on _MeasureEncodingUnsupported catch (e) {
      throw DecreasesUnsupportedMeasure(kind.name, e.reason, m.span);
    }
  }
  for (final component in sharedComponents) {
    if (component.natDefault) {
      for (final name in const ['ltRel', 'natWf']) {
        if (topEnv.spanOf(name) == null) {
          throw DecreasesLibraryMissing(
            members.first.fun.name,
            name,
            component.measureExpr.span,
          );
        }
      }
    }
  }
  for (final rewriter in rewriters.values) {
    for (final lemma in rewriter.usedNatLemmas) {
      if (topEnv.spanOf(lemma) == null) {
        throw DecreasesLibraryMissing(
          rewriter.kind.name,
          lemma,
          rewriter.components.first.measureExpr.span,
        );
      }
    }
  }

  final stepArms = <SMatchCaseArm>[
    for (final m in members)
      () {
        final kind = typeEnvironment.renamedKinds[m.fun.name]!;
        final components = normalizedComponents(kind.name);
        final eqNames = memberEqNames[kind.name]!;
        var armBody = rewrittenBodies[kind.name]!;
        for (var i = componentCount - 1; i >= 0; i--) {
          armBody = _encLam(
            eqNames[i],
            _encEqSurface(
              components[i].carrier,
              components[i].measureExpr,
              _encId(xNames[i]),
            ),
            armBody,
          );
        }
        for (final binder
            in _mutualBinders(
              kind,
              typeEnvironment.blockParams.length,
            ).reversed) {
          armBody = SExpr(
            SLamKind(
              binder.name,
              binder.type,
              armBody,
              icit: binder.icit,
              paramSpan: binder.span,
            ),
            DoxaSpan.synthetic,
          );
        }
        return SMatchCase(
          tagNames[kind.name]!,
          const <String>[],
          armBody,
          m.span,
        );
      }(),
  ];
  final deepestMatch = SExpr(
    SMatchKind(
      _encId(stepTagName),
      _encLam(
        stepMotiveTagName,
        tagType,
        domainType([
          for (final name in xNames) _encId(name),
        ], _encId(stepMotiveTagName)),
      ),
      stepArms,
    ),
    blockSpan,
  );

  SExpr levelMotive(int level) {
    final component = blockShared[level];
    final indices = [
      for (var l = 0; l < level; l++) _encId(xNames[l]),
      _encId(qNames[level]),
      for (var l = level + 1; l < componentCount; l++) _encId(indexNames[l]),
    ];
    var result = _encPi(
      motiveTagNames[level],
      tagType,
      domainType(indices, _encId(motiveTagNames[level])),
    );
    for (var l = componentCount - 1; l > level; l--) {
      result = _encPi(indexNames[l], blockShared[l].carrier, result);
    }
    return _encLam(
      qNames[level],
      component.carrier,
      _encLam(
        motiveAccNames[level],
        _encApply(_encId('Acc'), [
          component.carrier,
          component.relation,
          _encId(qNames[level]),
        ]),
        result,
      ),
    );
  }

  SExpr levelAccessorType(int level) {
    final component = blockShared[level];
    return _encPi(
      yNames[level],
      component.carrier,
      _encArrow(
        _wfRelApply(component, _encId(yNames[level]), _encId(xNames[level])),
        _encApply(_encId('Acc'), [
          component.carrier,
          component.relation,
          _encId(yNames[level]),
        ]),
      ),
    );
  }

  SExpr levelIhType(int level) {
    final component = blockShared[level];
    final indices = [
      for (var l = 0; l < level; l++) _encId(xNames[l]),
      _encId(yNames[level]),
      for (var l = level + 1; l < componentCount; l++) _encId(indexNames[l]),
    ];
    var result = _encPi(
      ihTagNames[level],
      tagType,
      domainType(indices, _encId(ihTagNames[level])),
    );
    for (var l = componentCount - 1; l > level; l--) {
      result = _encPi(indexNames[l], blockShared[l].carrier, result);
    }
    return _encPi(
      yNames[level],
      component.carrier,
      _encArrow(
        _wfRelApply(component, _encId(yNames[level]), _encId(xNames[level])),
        result,
      ),
    );
  }

  SExpr buildLevel(int level) {
    final component = blockShared[level];
    SExpr stepBody;
    if (level == componentCount - 1) {
      stepBody = _encLam(stepTagName, tagType, deepestMatch);
    } else {
      stepBody = _encLam(
        indexNames[level + 1],
        blockShared[level + 1].carrier,
        buildLevel(level + 1),
      );
    }
    var step = stepBody;
    step = _encLam(ihNames[level], levelIhType(level), step);
    step = _encLam(accNames[level], levelAccessorType(level), step);
    step = _encLam(xNames[level], component.carrier, step);

    final proofFn = proofFnNames[level];
    final proofX = proofXNames[level];
    final proofType = _encPi(
      proofX,
      component.carrier,
      _encApply(_encId('Acc'), [
        component.carrier,
        component.relation,
        _encId(proofX),
      ]),
    );
    final wfArg = _encApply(
      _encLam(
        proofFn,
        proofType,
        _encApply(_encId(proofFn), [_encId(indexNames[level])]),
      ),
      [component.proof],
    );
    return _encApply(_encDot('Acc', 'rect'), [
      component.carrier,
      component.relation,
      levelMotive(level),
      _encId(indexNames[level]),
      step,
      wfArg,
    ]);
  }

  var blockBody = buildLevel(0);
  if (componentCount > 1) {
    blockBody = _encApply(blockBody, [
      for (var i = 1; i < componentCount; i++) _encId(indexNames[i]),
    ]);
  }
  final blockKind = SFunKind(
    blockName,
    typeEnvironment.blockParams,
    [
      for (var i = 0; i < componentCount; i++)
        (indexNames[i], blockShared[i].carrier),
    ],
    _encPi(
      blockTagName,
      tagType,
      domainType([
        for (final name in indexNames) _encId(name),
      ], _encId(blockTagName)),
    ),
    blockBody,
  );
  DecreasesProofFailed? proofFailure(DoxaSpan span) {
    for (final rewriter in rewriters.values) {
      final obligation = _obligationForSpan(rewriter.callObligations, span);
      if (obligation != null) {
        return DecreasesProofFailed(
          rewriter.kind.name,
          obligation.obligation,
          obligation.binders,
          span,
        );
      }
    }
    return null;
  }

  final TopBinding blockBinding;
  try {
    blockBinding = _elabFun(
      scratch,
      blockSpan,
      blockKind,
      metas: meta,
      recursiveBlockMembers: memberNames,
      recursiveOwner: members.first.fun.name,
    );
  } on TacticFailed catch (e) {
    final failure = proofFailure(e.span);
    if (failure != null) throw failure;
    rethrow;
  } on TacticIncomplete catch (e) {
    final failure = proofFailure(e.span);
    if (failure != null) throw failure;
    rethrow;
  }
  bindings.add(blockBinding);
  scratch = TopEnv(
    [...scratch.bindings, blockBinding],
    scratch.dataDecls,
    scratch.classRegistry,
    scratch.namespaceBindings,
    scratch.importState,
  );

  for (final m in members) {
    final kind = m.fun;
    var body = _encApply(_encId(blockName), [
      ...typeEnvironment.wrapperArgs[kind.name]!,
      ...kind.decreases!,
      _encId(tagNames[kind.name]!),
    ]);
    body = _encApply(body, [
      for (final p in kind.params) _encId(p.$1),
      for (var i = 0; i < componentCount; i++) _encId('refl'),
    ]);
    final wrapperKind = SFunKind(
      kind.name,
      kind.typeParams,
      kind.params,
      kind.returnType,
      body,
      isOpaque: kind.isOpaque,
      decreases: kind.decreases,
      usingPairs: kind.usingPairs,
      usingSpan: kind.usingSpan,
      decreasingBy: kind.decreasingBy,
      paramSpans: kind.paramSpans,
      levelParams: kind.levelParams,
    );
    final built = _elabFun(scratch, m.span, wrapperKind, metas: meta);
    bindings.add(
      TopBinding(
        name: built.name,
        type: built.type,
        term: built.term,
        span: built.span,
        isOpaque: built.isOpaque,
        levelParams: built.levelParams,
        terminationEncoding: 'mutual-wf',
      ),
    );
    final wrapper = bindings.last;
    scratch = TopEnv(
      [...scratch.bindings, wrapper],
      scratch.dataDecls,
      scratch.classRegistry,
      scratch.namespaceBindings,
      scratch.importState,
    );
  }

  return (
    bindings: bindings,
    dataDecls: dataDecls,
    group: const CorecursiveGroup(<CorecursiveMember>[]),
    prescopeBindings: true,
  );
}

/// Counts the binders in an elaborated lambda chain.
int _lambdaChainLength(Term term) {
  var count = 0;
  var current = term;
  while (current is TLam) {
    count++;
    current = current.body;
  }
  return count;
}

/// Returns the 0-based position of the lambda binder named [name], or
/// null when the hint is absent or shadowed.
int? _elaboratedBinderIndex(Term term, String name) {
  var index = 0;
  var current = term;
  while (current is TLam) {
    if (current.name == name) return index;
    current = current.body;
    index++;
  }
  return null;
}

/// Build `(A) => (x) => body` for a binder list `[(A, _), (x, _)]`.
/// Each lambda's icity is taken from the binder (implicit for
/// `{A: Type}`-style type params, explicit otherwise).
///
/// The body is elaborated in CHECK mode against the fun's return type
/// (first elaborated and evaluated under the extended state). This is
/// what enables `_elabMatch`'s first-order index-
/// refinement path to fire for `fun`-declared bodies like
/// `vtail{A}{n}(v: Vec[A] (succ n)): Vec[A] n = match v { ... }`.
/// Infer mode would produce a TMatch with motive=null and defer to
/// the kernel's post-elab check, which treats `expected` as constant
/// and rejects dependent-index cases.
Term _buildFunBody(
  TopEnv topEnv,
  List<_FunBinder> binders,
  SExpr body,
  SExpr returnType, {
  MetaContext? metas,
  List<_FunBinder> contextBinders = const [],
  String? currentClass,
  _InstanceMethodScope? instanceScope,
  Map<String, TopBindingEntry>? extraTopBindings,
  Set<String> recursiveBlockMembers = const <String>{},
  String? recursiveOwner,
}) {
  // Build `_ElabState` from the outer topEnv, starting with no
  // locals. Push each binder with its real Value-level type so the
  // body's `_inferExpr` / `_checkExpr` paths see proper types at
  // each binder (critical for arm-binder Ctx correctness).
  //
  // Context binders are pushed first but not wrapped: an instance's
  // method body sees the instance's type parameters and dictionaries in
  // scope, while the emitted lambda chain covers only the method's own
  // binders.
  var state = _shimState(
    topEnv,
    const _LocalNil(),
    metas: metas,
    currentClass: currentClass,
    instanceScope: instanceScope,
    extraTopBindings: extraTopBindings,
    recursiveBlockMembers: recursiveBlockMembers,
    recursiveOwner: recursiveOwner,
  );
  final (contextState, _) = _pushBinders(state, contextBinders);
  final (innerState, domains) = _pushBinders(contextState, binders);
  state = innerState;
  // Elaborate the return type under the binder-extended state; eval
  // to get the expected Value for body check-mode elaboration.
  final (returnT, _) = _inferExpr(state, returnType);
  final returnV = eval(returnT, state.ctx.env);
  // Check-mode body elaboration: this is where the refinement
  // path fires for dependent matches.
  final result = _checkExpr(state, body, returnV);
  return _wrapLambdas(domains, binders, result);
}

/// Build a method body against an already elaborated field type.
///
/// The field type comes from the class dictionary at the instance's
/// target, with its earlier fields substituted. Its Pi chain supplies the
/// expected result type, so a law body sees the instance's operations
/// without the instance dictionary being in scope.
(Term, List<Term>) _buildFunBodyFromFieldType(
  TopEnv topEnv,
  Value fieldType,
  List<_FunBinder> binders,
  SExpr body, {
  SExpr? returnType,
  MetaContext? metas,
  List<_FunBinder> contextBinders = const [],
  SFunKind? method,
  _InstanceMethodScope? instanceScope,
  Map<String, TopBindingEntry>? extraTopBindings,
  Set<String> recursiveBlockMembers = const <String>{},
  String? recursiveOwner,
}) {
  final state = _shimState(
    topEnv,
    const _LocalNil(),
    metas: metas,
    instanceScope: instanceScope,
    extraTopBindings: extraTopBindings,
    recursiveBlockMembers: recursiveBlockMembers,
    recursiveOwner: recursiveOwner,
  );
  final (contextState, _) = _pushBinders(state, contextBinders);
  final (innerState, domains) = _pushBinders(contextState, binders);
  if (method != null && instanceScope != null) {
    _recordInstanceMethodClauseResolution(innerState, method);
  }
  var current = fieldType;
  var binderState = contextState;
  for (final binder in binders) {
    if (current is! VPi) {
      throw StateError(
        'field type for "${binder.name}" has no Pi at this binder',
      );
    }
    binderState = binderState.push(binder.name, current.domain, binder.span);
    final argument = eval(const TBound(0), binderState.ctx.env);
    current = _evalPiCodomain(binderState, current, argument);
  }
  final result = _checkExpr(innerState, body, current);
  if (returnType != null) {
    _recordImplReturnType(innerState, returnType);
  }
  return (_wrapLambdas(domains, binders, result), domains);
}

/// Record [SemInfo] for the identifiers in an impl method's declared return
/// type.
///
/// The class field type is authoritative for checking the method body; the
/// declared return annotation is not used for inference. Elaborating it
/// anyway records the definition sites the LSP needs for hover, definition,
/// references, and rename. The metavariable context is restored afterwards,
/// so the annotation cannot solve or allocate metas that affect the body or
/// later methods.
void _recordImplReturnType(_ElabState state, SExpr returnType) {
  final metas = state.ctx.metas;
  final snapshot = metas?.snapshot();
  final scope = state.instanceScope;
  final usedBefore = scope?.usedCurrentInstance;
  final selfBefore = scope == null ? null : Set<DoxaSpan>.of(scope.selfSpans);
  final unappliedBefore =
      scope == null ? null : Set<DoxaSpan>.of(scope.unappliedSelfSpans);
  try {
    _inferExpr(state, returnType);
  } on ElabError {
    // The annotation is ignored for checking, so an unelaborable name is
    // not a new error here.
  } on DoxaCheckError {
    // Same for a type error in the annotation.
  } finally {
    if (metas != null && snapshot != null) metas.restore(snapshot);
    if (scope != null) {
      scope.usedCurrentInstance = usedBefore!;
      scope.selfSpans
        ..clear()
        ..addAll(selfBefore!);
      scope.unappliedSelfSpans
        ..clear()
        ..addAll(unappliedBefore!);
    }
  }
}

/// Resolve the explicit expressions in an instance method's measure
/// clauses without committing their metavariables or proof state.
///
/// The ordinary body elaboration records self references in the body. The
/// `decreases`, `using`, and `decreasing_by` clauses are elaborated later by
/// the shared encoder, so this small best-effort pass records their resolution
/// decisions as well. Failures are left for the real elaboration to report.
void _recordInstanceMethodClauseResolution(_ElabState state, SFunKind method) {
  final scope = state.instanceScope!;
  void record(SExpr expr) {
    _forEachSurfaceIdent(
      expr,
      (name, span) {
        if (name != scope.currentMethod || state.lookupLocal(name) != null) {
          return;
        }
        // A top-level binding wins for a bare reference to the current
        // method. Class-qualified references below do not have that rule.
        if (state.topEnv.spanOf(name) != null) return;
        if (scope.methodIndex[name] == scope.currentIndex) {
          scope.selfSpans.add(span);
          scope.usedCurrentInstance = true;
        }
      },
      visitExpr: (expr, bound) {
        final kind = expr.kind;
        if (kind is! SDotKind ||
            kind.name != scope.currentMethod ||
            !_isCurrentClassQualifier(kind.qualifier, scope.className)) {
          return;
        }
        final qualifier = kind.qualifier;
        final qualifierKind = qualifier.kind;
        final qualifierName =
            qualifierKind is SIdentKind
                ? qualifierKind.name
                : qualifierKind is SLevelAppKind &&
                    qualifierKind.target.kind is SIdentKind
                ? (qualifierKind.target.kind as SIdentKind).name
                : null;
        if (qualifierName != null &&
            (bound.contains(qualifierName) ||
                state.lookupLocal(qualifierName) != null)) {
          return;
        }
        scope.selfSpans.add(expr.span);
        scope.usedCurrentInstance = true;
      },
    );
  }

  for (final expr in method.decreases ?? const <SExpr>[]) {
    record(expr);
  }
  for (final pair in method.usingPairs ?? const <SUsingPair>[]) {
    record(pair.relation);
    record(pair.proof);
  }
  final proof = method.decreasingBy;
  if (proof != null) record(proof);

  // Keep the elaboration-based pass as well. It records resolution decisions
  // for earlier methods and for forms whose source shape needs type
  // information; the syntactic pass above covers proof-arm binders whose
  // types are not available until the obligation is elaborated.
  for (final expr in method.decreases ?? const <SExpr>[]) {
    _resolveInstanceClauseExpression(state, expr);
  }
  for (final pair in method.usingPairs ?? const <SUsingPair>[]) {
    _resolveInstanceClauseExpression(state, pair.relation);
    _resolveInstanceClauseExpression(state, pair.proof);
  }
  if (proof != null) _resolveInstanceTacticBlock(state, proof);
}

void _resolveInstanceClauseExpression(_ElabState state, SExpr expr) {
  if (expr.kind is SByKind) {
    _resolveInstanceTacticBlock(state, expr);
    return;
  }
  if (expr.kind is SAppKind) {
    final (head, args) = _flattenApp(expr);
    _resolveInstanceClauseExpression(state, head);
    for (final arg in args) {
      _resolveInstanceClauseExpression(state, arg);
    }
  }
  final metas = state.ctx.metas;
  final snapshot = metas?.snapshot();
  final semInfoCount = metas?.semInfos?.length;
  final proofStateCount = metas?.proofStateSink?.length;
  try {
    _inferExpr(state, expr);
  } on Object {
    // Resolution is only a source of span information here. The actual
    // typed-measure or encoded-body elaboration reports any invalid clause.
  } finally {
    if (metas != null && snapshot != null) metas.restore(snapshot);
    if (metas?.semInfos != null) metas!.semInfos!.length = semInfoCount!;
    if (metas?.proofStateSink != null) {
      metas!.proofStateSink!.length = proofStateCount!;
    }
  }
}

void _resolveInstanceTacticBlock(_ElabState base, SExpr block) {
  final kind = block.kind;
  if (kind is! SByKind) {
    _resolveInstanceClauseExpression(base, block);
    return;
  }
  for (final alternative in kind.steps) {
    var state = base;
    for (final step in alternative) {
      switch (step) {
        case STacticExact(:final expr):
          _resolveInstanceClauseExpression(state, expr);
        case STacticApply(:final expr):
          _resolveInstanceClauseExpression(state, expr);
        case STacticRewrite(:final expr):
          _resolveInstanceClauseExpression(state, expr);
        case STacticSimp(:final lemmas):
          for (final lemma in lemmas) {
            _resolveInstanceClauseExpression(state, lemma);
          }
        case STacticHave(:final name, :final type, :final proof):
          if (proof != null) _resolveInstanceClauseExpression(state, proof);
          _resolveInstanceClauseExpression(state, type);
          state = state.push(name, const VUnknown());
        case STacticIntro(:final name):
          if (name != null) state = state.push(name, const VUnknown());
        case STacticCases(:final name):
          state = state.push(name, const VUnknown());
        case STacticInduction(:final name):
          state = state.push(name, const VUnknown());
        case STacticAuto() ||
            STacticOmega() ||
            STacticRefl() ||
            STacticTrivial() ||
            STacticConstructor() ||
            STacticRevert():
          break;
      }
    }
  }
}

/// Run the termination checks on an instance method body.
///
/// [selfSpans] holds the spans of occurrences that resolved to the method
/// itself during elaboration; other occurrences of the method name are
/// ignored. Every accepted measured form uses a shared encoded path when
/// the instance context is supplied. Structural methods retain their guarded
/// recursion metadata, and non-self occurrences stay outside the recursion
/// obligations.
_EncodedFun? _checkInstanceMethodTermination(
  SFunKind method,
  DoxaSpan methodSpan, {
  required Set<DoxaSpan> selfSpans,
  required String className,
  List<DataDecl> dataDecls = const <DataDecl>[],
  TopEnv? topEnv,
  List<_FunBinder> contextBinders = const [],
  _InstanceMethodScope? instanceScope,
  Map<String, TopBindingEntry>? extraTopBindings,
  String? helperName,
}) {
  final canEncode =
      topEnv != null && instanceScope != null && helperName != null;
  if (!canEncode && method.usingPairs != null) {
    throw DecreasesUnsupportedMeasure(
      method.name,
      'a `using` clause is not supported on an instance method',
      method.usingSpan ?? methodSpan,
    );
  }
  final normalized = _normalizeInstanceMethodKind(
    method,
    className: className,
    selfSpans: selfSpans,
  );
  final tby = method.decreases;
  if (tby != null && method.structAnn != null) {
    throw DecreasesWithStruct(method.name, methodSpan);
  }
  if (method.structAnn != null &&
      _findParamIndex(method, method.structAnn!) < 0) {
    throw StructAnnotationNotFound(method.name, method.structAnn!, methodSpan);
  }
  if (tby == null) {
    if (selfSpans.isNotEmpty) {
      final memberNames = {method.name};
      _checkStructuralRecursion(
        normalized,
        memberNames,
        {method.name: _designatedArgIndex(normalized) ?? 0},
        memberTypeParamCounts: {
          method.name: _explicitTypeParamCount(normalized),
        },
        memberValueParamCounts: {method.name: normalized.params.length},
        callerName: method.name,
        unguardedCrossCalls: const <_CrossCall>[],
        dataDecls: dataDecls,
      );
    }
    return null;
  }
  if (tby.isEmpty) {
    throw DecreasesBadParams(method.name, 'the measure is empty', methodSpan);
  }
  if (method.params.isEmpty) {
    throw DecreasesBadParams(
      method.name,
      '`${method.name}` has no value parameters',
      methodSpan,
    );
  }
  final names = _plainMeasureNames(tby);
  if (names != null) {
    final seen = <String>{};
    for (final name in names) {
      if (!seen.add(name)) {
        throw DecreasesBadParams(
          method.name,
          '`$name` appears more than once in the measure',
          methodSpan,
        );
      }
      if (_findParamIndex(method, name) < 0) {
        throw DecreasesBadParams(
          method.name,
          '`$name` is not a value parameter of `${method.name}`',
          methodSpan,
        );
      }
    }
  }
  bool isNatParameter(String name) {
    final index = _findParamIndex(method, name);
    final measureType = method.params[index].$2.kind;
    return measureType is SIdentKind && measureType.name == 'Nat';
  }

  final explicitMeasure =
      method.usingPairs != null || method.decreasingBy != null;
  if (!canEncode) {
    if (names == null) {
      if (tby.length > 1) {
        throw DecreasesBadParams(
          method.name,
          'a lexicographic measure accepts parameter names only',
          methodSpan,
        );
      }
      if (method.decreasingBy != null) {
        throw DecreasesUnsupportedMeasure(
          method.name,
          'a decreasing_by block is not supported on an instance method',
          methodSpan,
        );
      }
      throw DecreasesUnsupportedMeasure(
        method.name,
        'the guarded recursive path on an instance method supports named '
        'parameter measures only',
        methodSpan,
      );
    }
    if (selfSpans.isEmpty) {
      throw DecreasesNonRecursive(method.name, methodSpan);
    }
    for (final name in names) {
      if (!isNatParameter(name)) {
        throw DecreasesUnsupportedMeasure(
          method.name,
          'the measure parameter `$name` must have type Nat',
          methodSpan,
        );
      }
    }
    if (method.decreasingBy != null) {
      throw DecreasesUnsupportedMeasure(
        method.name,
        'a decreasing_by block is not supported on an instance method; '
        'the guarded recursive path has no automated decrease proof',
        methodSpan,
      );
    }
    _checkMeasuredRecursion(normalized, names);
    return null;
  }

  if (selfSpans.isEmpty) {
    if (tby.length == 1 && method.usingPairs != null) {
      throw DecreasesUnsupportedMeasure(
        method.name,
        'a `using` clause is not supported on an instance method',
        method.usingSpan ?? methodSpan,
      );
    }
    if (tby.length == 1 && method.decreasingBy != null) {
      throw DecreasesUnsupportedMeasure(
        method.name,
        'a decreasing_by block is not supported on an instance method',
        methodSpan,
      );
    }
    throw DecreasesNonRecursive(method.name, methodSpan);
  }
  if (!explicitMeasure && names != null) {
    for (final name in names) {
      if (!isNatParameter(name)) {
        throw DecreasesUnsupportedMeasure(
          method.name,
          'the measure parameter `$name` must have type Nat',
          methodSpan,
        );
      }
    }
  }
  _checkDecreasingBySelfReference(normalized, {method.name});
  final typed = _checkTypedMeasure(
    topEnv,
    method,
    blockMembers: {helperName, '$className.${method.name}'},
    declarationSpan: methodSpan,
    contextBinders: contextBinders,
    instanceScope: instanceScope,
    extraTopBindings: extraTopBindings,
  );
  _EncodedFun encodeGeneral() =>
      _encodeGeneralWfFun(topEnv, method, typed, instanceScope: instanceScope);

  if (tby.length == 1) {
    if (explicitMeasure) {
      try {
        return encodeGeneral();
      } on _MeasureEncodingUnsupported catch (e) {
        throw DecreasesUnsupportedMeasure(method.name, e.reason, methodSpan);
      }
    }
    try {
      return _encodeMeasuredFun(
        topEnv,
        method,
        tby.first,
        typed: typed,
        instanceScope: instanceScope,
        recursionKind: normalized,
      );
    } on _MeasureEncodingUnsupported catch (oldError) {
      try {
        return encodeGeneral();
      } on _MeasureEncodingUnsupported catch (_) {
        throw DecreasesUnsupportedMeasure(
          method.name,
          oldError.reason,
          methodSpan,
        );
      }
    } on DecreasesBadParams catch (oldError) {
      try {
        return encodeGeneral();
      } on _MeasureEncodingUnsupported catch (_) {
        throw oldError;
      }
    } on DecreasesUnsupportedMeasure catch (oldError) {
      try {
        return encodeGeneral();
      } on _MeasureEncodingUnsupported catch (_) {
        throw DecreasesUnsupportedMeasure(
          method.name,
          oldError.reason,
          methodSpan,
        );
      }
    }
  }

  if (!explicitMeasure) {
    if (tby.length == 2) {
      try {
        return _encodeLexFun(
          topEnv,
          method,
          typed: typed,
          instanceScope: instanceScope,
          recursionKind: normalized,
        );
      } on _MeasureEncodingUnsupported {
        // Try the general encoders below.
      }
    }
    try {
      return _encodeGeneralLexFun(
        topEnv,
        method,
        typed: typed,
        instanceScope: instanceScope,
        recursionKind: normalized,
      );
    } on _MeasureEncodingUnsupported {
      // Try the typed well-founded encoder below.
    }
  }
  try {
    return encodeGeneral();
  } on _MeasureEncodingUnsupported catch (e) {
    throw DecreasesUnsupportedMeasure(method.name, e.reason, methodSpan);
  }
}

/// Push [binders] onto [state], returning the extended state and the
/// elaborated domain term of each binder in order.
(_ElabState, List<Term>) _pushBinders(
  _ElabState state,
  List<_FunBinder> binders,
) {
  final domains = <Term>[];
  for (final b in binders) {
    final (domT, _) = _inferExpr(state, b.type);
    final domV = eval(domT, state.ctx.env);
    domains.add(domT);
    state = state.push(b.name, domV, b.span);
  }
  return (state, domains);
}

/// Wrap [body] in one lambda per binder, right to left. [domains] holds
/// the elaborated domain term of each binder in the same order.
Term _wrapLambdas(List<Term> domains, List<_FunBinder> binders, Term body) {
  var result = body;
  for (var i = binders.length - 1; i >= 0; i--) {
    result = TLam(
      domains[i],
      result,
      name: binders[i].name,
      icit: binders[i].icit,
    );
  }
  return result;
}

/// Build `(A: KA) -> (x: Tx) -> R` for a binder list `[(A, KA), (x, Tx)]`.
/// Each Pi's icity is taken from the binder (implicit for
/// `{A: Type}`-style type params, explicit otherwise).
///
/// Lazy-motive parity: this mirrors [_buildFunBody]'s real-
/// types discipline. Each binder is pushed into the state with its
/// actual Value-level type (eval'd from the just-elaborated domain
/// Term) so that subsequent domain / return-type elaboration sees
/// correct binder types, enabling SApp's new check-mode arg
/// elaboration to drive motive β-substitution into nested args.
Term _buildFunType(
  TopEnv topEnv,
  List<_FunBinder> binders,
  SExpr returnType, {
  MetaContext? metas,
  String? currentClass,
}) {
  final (state, domains) = _pushBinders(
    _shimState(
      topEnv,
      const _LocalNil(),
      metas: metas,
      currentClass: currentClass,
    ),
    binders,
  );
  final (returnT, _) = _inferExpr(state, returnType);
  // Preserve source parameter names as diagnostic hints on each Pi.
  var result = returnT;
  for (var i = binders.length - 1; i >= 0; i--) {
    result = TPi(
      domains[i],
      result,
      name: binders[i].name,
      icit: binders[i].icit,
    );
  }
  return result;
}

/// The source file of the first declaration named [name], when it lives
/// in a different file than the declaration being elaborated.
///
/// [DoxaSpan] carries offsets only, so a cross-file duplicate diagnostic
/// needs the file those offsets index. [ImportState.definitionFiles]
/// records the file of every imported declaration.
SourceFile? _previousSource(TopEnv topEnv, String name) {
  final state = topEnv.importState;
  final path = state.definitionFiles[name];
  if (path == null || path == state.currentImportPath) return null;
  return state.sourceFiles[path];
}

/// The top-level binding names a declaration introduces, each with the
/// span to blame for that name.
///
/// A block member's span is the member's own span, so a reserved name in a
/// mutual block points at the member rather than the block start.
/// Constructors and class methods are not top-level bindings: a data type's
/// `mk` constructor and a class method are reached qualified, so they are
/// not listed here. An `import` and an `impl` introduce no top-level name.
List<(String, DoxaSpan)> _topLevelBindings(SDecl decl) {
  switch (decl.kind) {
    case SValKind(:final name) ||
        STypeAliasKind(:final name) ||
        SFunKind(:final name) ||
        SDataKind(:final name) ||
        STypeclassKind(:final name):
      return [(name, decl.span)];
    case SFunBlockKind(:final members):
      return [for (final m in members) (m.fun.name, m.span)];
    case SDataBlockKind(:final members):
      return [for (final m in members) (m.data.name, m.span)];
    case SImportKind():
    case SImplKind():
      return const [];
  }
}

/// Reject a top-level declaration named `mk`.
///
/// `mk` in application position is the quotient injection (`mk value`), so
/// a top-level binding with that name would be shadowed by the parser's
/// injection form. Constructors and class methods named `mk` stay legal.
void _checkReservedNames(SDecl decl) {
  const reserved = 'mk';
  for (final (name, span) in _topLevelBindings(decl)) {
    if (name == reserved) {
      throw ReservedDeclarationName(name, span);
    }
  }
}

/// Validate a declaration's level-parameter names and install them as the
/// active level scope in [metas].
List<String> _validateLevelParams(
  MetaContext? metas,
  List<String> params,
  DoxaSpan span,
) {
  final seen = <String>{};
  for (final name in params) {
    if (!seen.add(name)) throw DuplicateLevelParam(name, span);
  }
  if (metas != null) metas.levelParams = List<String>.unmodifiable(params);
  return params;
}

void _checkDuplicate(TopEnv topEnv, SDecl decl) {
  final existing = topEnv.spanOf(decl.name);
  if (existing != null) {
    throw DuplicateDeclaration(
      decl.name,
      existing,
      decl.span,
      previousSource: _previousSource(topEnv, decl.name),
    );
  }
}

// ---------------------------------------------------------------------------
// Typed measure model and validation
// ---------------------------------------------------------------------------

/// The role of a binder in a typed-measure scope.
enum MeasureBinderKind {
  /// A declaration type parameter.
  typeParam,

  /// A declaration value parameter.
  valueParam,

  /// An implicit typeclass-constraint dictionary binder.
  constraint,

  /// A constructor-argument binder from a match or recursor arm.
  constructorArg,

  /// An induction-hypothesis binder from a recursor or family match arm.
  inductionHypothesis,

  /// A branch index equation binder for an indexed match or recursor.
  indexEquation,

  /// An ordinary lambda, let, or Pi binder.
  localBinder,
}

/// One typed binder in a measure scope.
final class MeasureBinder {
  /// The source name.
  final String name;

  /// The binder's type.
  final Value type;

  /// The binder's role.
  final MeasureBinderKind kind;

  /// The binder's source span.
  final DoxaSpan span;

  /// Creates a measure binder.
  const MeasureBinder(this.name, this.type, this.kind, this.span);
}

/// A lexical scope for typed measure checking.
///
/// Binders are stored outermost-first. Lookup returns the innermost
/// matching binder, so shadowing is mask-aware; [isValueParameterMasked]
/// reports whether a value parameter is shadowed by a later binder.
final class MeasureScope {
  /// Ordered declaration level-parameter names.
  final List<String> levelParams;

  /// Local binders, outermost-first.
  final List<MeasureBinder> binders;

  /// Creates a measure scope.
  const MeasureScope({
    this.levelParams = const <String>[],
    this.binders = const <MeasureBinder>[],
  });

  /// Look up [name], innermost binder first, or null when absent.
  MeasureBinder? lookup(String name) {
    for (var i = binders.length - 1; i >= 0; i--) {
      if (binders[i].name == name) return binders[i];
    }
    return null;
  }

  /// Whether this scope omits value parameters (the relation/proof scope).
  bool get isClosedOverValueParams =>
      !binders.any((b) => b.kind == MeasureBinderKind.valueParam);

  /// The unshadowed declaration value parameters in order.
  List<MeasureBinder> get valueParameters {
    final last = <String, int>{};
    for (var i = 0; i < binders.length; i++) {
      last[binders[i].name] = i;
    }
    return [
      for (var i = 0; i < binders.length; i++)
        if (binders[i].kind == MeasureBinderKind.valueParam &&
            last[binders[i].name] == i)
          binders[i],
    ];
  }

  /// Whether the value parameter [name] is shadowed by a later binder.
  bool isValueParameterMasked(String name) {
    var seenValue = false;
    for (final binder in binders) {
      if (binder.name == name) {
        if (binder.kind == MeasureBinderKind.valueParam) {
          seenValue = true;
        } else if (seenValue) {
          return true;
        }
      }
    }
    return false;
  }

  /// Extend the scope with [binder].
  MeasureScope push(MeasureBinder binder) =>
      MeasureScope(levelParams: levelParams, binders: [...binders, binder]);
}

/// A refined branch scope built from a match or recursor arm.
final class MeasureBranchScope {
  /// The branch kind, `match` or `recursor`.
  final String kind;

  /// The scrutinee name when the scrutinee is a simple identifier.
  final String? scrutinee;

  /// The arm constructor name, when known.
  final String? constructor;

  /// The refined scope for the arm body.
  final MeasureScope scope;

  /// Binders introduced by this branch.
  final List<MeasureBinder> introduced;

  /// Declaration value-parameter names shadowed by this branch.
  final List<String> maskedValueParameters;

  /// Creates a branch-refinement record.
  const MeasureBranchScope({
    required this.kind,
    required this.scope,
    required this.introduced,
    required this.maskedValueParameters,
    this.scrutinee,
    this.constructor,
  });
}

/// A carrier type term contains a form the general encoder cannot convert
/// faithfully to surface syntax.
final class _SurfaceCarrierUnsupported implements Exception {
  final String reason;

  const _SurfaceCarrierUnsupported(this.reason);
}

/// Convert a quoted carrier type term in the declaration binder context to
/// surface syntax for generated encoding terms. The declaration carriers are
/// closed over value parameters, so only type parameters, level parameters,
/// local Pi binders, and top-level names appear. Unsupported or unresolved
/// term and level forms raise [_SurfaceCarrierUnsupported].
SExpr _surfaceTypeForCarrier(
  Term term,
  List<String> outerNames,
  List<String> levelParams,
) {
  SLevel levelToSurface(Level level) => switch (level) {
    LLevel(:final level) => SLevelConst(level),
    LVar(:final index) =>
      index >= 0 && index < levelParams.length
          ? SLevelVar(levelParams[index])
          : throw const _SurfaceCarrierUnsupported(
            'carrier term contains an unknown level variable',
          ),
    LMeta() =>
      throw const _SurfaceCarrierUnsupported(
        'carrier term contains an unresolved level metavariable',
      ),
    LSucc(:final of) => SLevelSucc(levelToSurface(of)),
    LMax(:final lhs, :final rhs) => SLevelMax(
      levelToSurface(lhs),
      levelToSurface(rhs),
    ),
    LImax(:final lhs, :final rhs) => SLevelImax(
      levelToSurface(lhs),
      levelToSurface(rhs),
    ),
  };

  SExpr withLevels(SExpr head, List<Level> levels) {
    if (levels.isEmpty) return head;
    return SExpr(
      SLevelAppKind(head, [for (final level in levels) levelToSurface(level)]),
      DoxaSpan.synthetic,
    );
  }

  late SExpr Function(Term, List<String>, Set<String>) convert;
  convert = (t, names, used) {
    switch (t) {
      case TBound(:final index):
        final pos = names.length - 1 - index;
        final name = pos >= 0 && pos < names.length ? names[pos] : '__b$index';
        return _encId(name);
      case TFree(:final name):
        return _encId(name);
      case TTop(:final name, :final levels):
        return withLevels(_encId(name), levels);
      case TData(:final name, :final args, :final levels):
        final head = withLevels(_encId(name), levels);
        return _encApply(head, [
          for (final arg in args) convert(arg, names, used),
        ]);
      case TConstr(:final ctorName, :final args, :final levels):
        final head = withLevels(_encId(ctorName), levels);
        return _encApply(head, [
          for (final arg in args) convert(arg, names, used),
        ]);
      case TApp(:final fn, :final arg):
        return _encApply(convert(fn, names, used), [convert(arg, names, used)]);
      case TType(:final level):
        final levelExpr = levelToSurface(level);
        if (levelExpr is SLevelConst && levelExpr.value == 0) {
          return const SExpr(STypeKind(null), DoxaSpan.synthetic);
        }
        return SExpr(STypeKind(null, levelExpr: levelExpr), DoxaSpan.synthetic);
      case TProp():
        return const SExpr(SPropKind(), DoxaSpan.synthetic);
      case TSProp():
        return const SExpr(SSPropKind(), DoxaSpan.synthetic);
      case TPi(:final domain, :final codomain, :final name, :final icit):
        final preferred = name ?? '__t';
        var binder =
            preferred == '_' || used.contains(preferred) ? '__wf_t' : preferred;
        var n = 1;
        while (used.contains(binder)) {
          binder = '__wf_t$n';
          n++;
        }
        final domainSurface = convert(domain, names, used);
        final nextUsed = {...used, binder};
        final codomainSurface = convert(codomain, [...names, binder], nextUsed);
        return SExpr(
          SPiKind(binder, domainSurface, codomainSurface, icit: icit),
          DoxaSpan.synthetic,
        );
      case TLam(:final domain, :final body, :final name, :final icit):
        final preferred = name ?? '__t';
        var binder =
            preferred == '_' || used.contains(preferred) ? '__wf_t' : preferred;
        var n = 1;
        while (used.contains(binder)) {
          binder = '__wf_t$n';
          n++;
        }
        final domainSurface = convert(domain, names, used);
        final nextUsed = {...used, binder};
        return SExpr(
          SLamKind(
            binder,
            domainSurface,
            convert(body, [...names, binder], nextUsed),
            icit: icit,
          ),
          DoxaSpan.synthetic,
        );
      case TQuot(:final carrier, :final relation):
        return SExpr(
          SQuotKind(
            convert(carrier, names, used),
            convert(relation, names, used),
          ),
          DoxaSpan.synthetic,
        );
      case TMeta():
        throw const _SurfaceCarrierUnsupported(
          'carrier term contains an unresolved metavariable',
        );
      case TUnknown():
        throw const _SurfaceCarrierUnsupported(
          'carrier term contains an unknown placeholder',
        );
      case TLet():
        throw const _SurfaceCarrierUnsupported(
          'carrier term contains a let expression',
        );
      case TProj():
        throw const _SurfaceCarrierUnsupported(
          'carrier term contains a projection',
        );
      case TMatch():
        throw const _SurfaceCarrierUnsupported(
          'carrier term contains a match expression',
        );
      case TRec():
        throw const _SurfaceCarrierUnsupported(
          'carrier term contains a recursor reference',
        );
      case TMutualRec():
        throw const _SurfaceCarrierUnsupported(
          'carrier term contains a mutual recursor reference',
        );
      case TQuotMk():
      case TQuotLift():
      case TQuotSound():
      case TQuotInd():
        throw const _SurfaceCarrierUnsupported(
          'carrier term contains a quotient term form',
        );
    }
  };
  return convert(term, outerNames, <String>{...outerNames});
}

({SExpr? expr, String? error}) _carrierSurfaceOrError(
  Term term,
  List<String> outerNames,
  List<String> levelParams,
) {
  try {
    return (
      expr: _surfaceTypeForCarrier(term, outerNames, levelParams),
      error: null,
    );
  } on _SurfaceCarrierUnsupported catch (e) {
    return (expr: null, error: e.reason);
  }
}

/// One typed measure component with its carrier and relation pair.
final class TypedMeasureComponent {
  /// Zero-based component index.
  final int index;

  /// The source component expression.
  final SExpr measureExpr;

  /// The elaborated measure term in the declaration context.
  final Term measureTerm;

  /// The inferred carrier type of the component.
  final Value carrierType;

  /// The carrier type quoted in the declaration binder context.
  final Term carrierTerm;

  /// The carrier type as surface syntax in the declaration binder context.
  final SExpr? carrierExpr;

  /// Why [carrierExpr] is null, when the carrier term cannot be converted.
  final String? carrierError;

  /// The sort of [carrierType].
  final Value carrierSort;

  /// Whether the component uses the Nat default `(ltRel, natWf)`.
  final bool natDefault;

  /// The relation name for a Nat default, or null for an explicit pair.
  final String? relationName;

  /// The well-foundedness proof name for a Nat default, or null.
  final String? proofName;

  /// The explicit relation expression, when present.
  final SExpr? relationExpr;

  /// The explicit well-foundedness proof expression, when present.
  final SExpr? proofExpr;

  /// The elaborated relation term, when present.
  final Term? relationTerm;

  /// The elaborated well-foundedness proof term, when present.
  final Term? proofTerm;

  /// Creates a typed measure component.
  const TypedMeasureComponent({
    required this.index,
    required this.measureExpr,
    required this.measureTerm,
    required this.carrierType,
    required this.carrierTerm,
    required this.carrierSort,
    required this.natDefault,
    this.carrierExpr,
    this.carrierError,
    this.relationName,
    this.proofName,
    this.relationExpr,
    this.proofExpr,
    this.relationTerm,
    this.proofTerm,
  });
}

/// The typed measure model for one declaration.
final class TypedMeasure {
  /// The declaration name.
  final String funName;

  /// The typed measure components in declaration order.
  final List<TypedMeasureComponent> components;

  /// The declaration parameter scope (type, value, and constraint binders).
  final MeasureScope declarationScope;

  /// The closed scope for relation and well-foundedness expressions.
  final MeasureScope relationScope;

  /// The refined match and recursor branch scopes found in the body.
  final List<MeasureBranchScope> branchScopes;

  /// The sort of the declaration's result type.
  final Value resultSort;

  /// Creates a typed measure.
  const TypedMeasure({
    required this.funName,
    required this.components,
    required this.declarationScope,
    required this.relationScope,
    required this.branchScopes,
    required this.resultSort,
  });
}

/// Validate a declaration's `decreases`/`using` clause in the typing layer.
///
/// This is the directly testable entry point paralleling
/// [checkStructuralRecursion]. It elaborates each measure component in
/// the declaration parameter context, checks the carrier/result sorts
/// against the current `Type 0` `Acc`/`Acc.rect` limit, resolves Nat
/// defaults or checks explicit `(R, W)` pairs, enforces value-parameter
/// closure for relation and well-foundedness expressions, and builds the
/// declaration, closed relation, and match/recursor branch scopes.
/// It does not generate obligations or change the encoder.
TypedMeasure checkTypedMeasure(
  TopEnv topEnv,
  SFunKind kind, {
  Set<String> blockMembers = const <String>{},
  DoxaSpan? declarationSpan,
}) => _checkTypedMeasure(
  topEnv,
  kind,
  blockMembers: blockMembers,
  declarationSpan: declarationSpan,
);

TypedMeasure _checkTypedMeasure(
  TopEnv topEnv,
  SFunKind kind, {
  Set<String> blockMembers = const <String>{},
  DoxaSpan? declarationSpan,
  List<_FunBinder> contextBinders = const [],
  _InstanceMethodScope? instanceScope,
  Map<String, TopBindingEntry>? extraTopBindings,
}) {
  final span = declarationSpan ?? kind.returnType.span;
  _checkMeasureClausePreconditions(kind, span, checkRecursive: false);
  final decreases = kind.decreases;
  if (decreases == null) {
    throw DecreasesBadParams(
      kind.name,
      'the declaration has no decreases clause',
      span,
    );
  }
  final members = <String>{...blockMembers, kind.name};
  SExpr analysisExpr(SExpr expr) {
    final scope = instanceScope;
    if (scope == null) return expr;
    return _instanceAnalysisExpr(
      expr,
      methodName: scope.currentMethod,
      className: scope.className,
      selfSpans: scope.selfSpans,
    );
  }

  final metas = MetaContext();
  metas.levelParams = List<String>.unmodifiable(kind.levelParams);

  final decl = _buildMeasureScopeState(
    topEnv,
    metas,
    kind,
    includeValueParams: true,
    contextBinders: contextBinders,
    instanceScope: instanceScope,
    extraTopBindings: extraTopBindings,
  );
  final closed = _buildMeasureScopeState(
    topEnv,
    metas,
    kind,
    includeValueParams: false,
    contextBinders: contextBinders,
    instanceScope: instanceScope,
    extraTopBindings: extraTopBindings,
  );
  final declarationScope = MeasureScope(
    levelParams: List<String>.unmodifiable(kind.levelParams),
    binders: List<MeasureBinder>.unmodifiable(decl.binders),
  );
  final relationScope = MeasureScope(
    levelParams: List<String>.unmodifiable(kind.levelParams),
    binders: List<MeasureBinder>.unmodifiable(closed.binders),
  );

  // Check the result type fits the Type 0 Acc.rect motive limit. A
  // return type that references a block member (for example a recursive
  // call in the type) is left to the existing recursion check so its
  // established diagnostic is preserved.
  Value resultSort = const VType(LLevel(0));
  try {
    final (_, rawResultSort) = _inferExpr(decl.state, kind.returnType);
    resultSort = _forceMeasureValue(decl.state, rawResultSort);
    final resultFits =
        (resultSort is VType &&
            levelEq(normalizeLevel(resultSort.level), lZero)) ||
        resultSort is VProp ||
        resultSort is VSProp;
    if (!resultFits) {
      final sortText = _prettyMeasureValue(decl.state, resultSort);
      throw DecreasesUnsupportedMeasure(
        kind.name,
        'the result type does not fit the Type 0 Acc.rect motive '
        '(sort $sortText)',
        kind.returnType.span,
      );
    }
  } on UnresolvedName catch (e) {
    if (!members.contains(e.name)) rethrow;
  }

  final using = kind.usingPairs;
  if (using != null && using.length != decreases.length) {
    final DoxaSpan pairSpan;
    if (using.length > decreases.length) {
      pairSpan = using[decreases.length].span;
    } else {
      pairSpan = kind.usingSpan ?? decreases.last.span;
    }
    throw DecreasesBadParams(
      kind.name,
      'using needs ${decreases.length} pair(s), one per measure '
      'component, but has ${using.length}',
      pairSpan,
    );
  }

  final valueParamBoundIndices = _valueParamBoundIndices(
    kind,
    decl.state.ctx.level,
    contextBinderCount: contextBinders.length,
  );

  final components = <TypedMeasureComponent>[];
  for (var i = 0; i < decreases.length; i++) {
    final measureExpr = decreases[i];
    final blockRef = _findFreeSurfaceReference(
      analysisExpr(kind.decreases![i]),
      members,
    );
    if (blockRef != null) {
      throw DecreasesUnsupportedMeasure(
        kind.name,
        'measure component ${i + 1} references block member '
        '`${blockRef.name}`',
        blockRef.span,
      );
    }
    final (rawMeasureTerm, rawCarrier) = _inferExpr(decl.state, measureExpr);
    final measureTerm = _measureTermValue(decl.state, rawMeasureTerm);
    final carrierValue = _forceMeasureValue(decl.state, rawCarrier);
    final carrierTerm = quote(decl.state.ctx.level, carrierValue);
    final rawCarrierSort = infer(decl.state.ctx, carrierTerm);
    final carrierSort = _forceMeasureValue(decl.state, rawCarrierSort);
    if (!(carrierSort is VType &&
        levelEq(normalizeLevel(carrierSort.level), lZero))) {
      final carrierText = _prettyMeasureValue(decl.state, carrierValue);
      final sortText = _prettyMeasureValue(decl.state, carrierSort);
      throw DecreasesUnsupportedMeasure(
        kind.name,
        'the carrier type of measure component ${i + 1} '
        '($carrierText) does not inhabit Type 0 (sort $sortText)',
        measureExpr.span,
      );
    }
    final carrierText = _prettyMeasureValue(decl.state, carrierValue);
    final resolvedCarrierTerm = _measureTermValue(decl.state, carrierTerm);
    final carrierSurface = _carrierSurfaceOrError(
      resolvedCarrierTerm,
      declarationScope.binders.map((b) => b.name).toList(),
      kind.levelParams,
    );

    if (using == null) {
      if (!_isMeasureNatCarrier(decl.state, carrierValue)) {
        throw DecreasesUnsupportedMeasure(
          kind.name,
          'measure component ${i + 1} has carrier type $carrierText; '
          'a non-Nat component needs a `using (R, W)` pair',
          measureExpr.span,
        );
      }
      Term? defaultRelationTerm;
      Term? defaultProofTerm;
      Value? defaultRelationValue;
      if (topEnv.spanOf('ltRel') != null) {
        final relExpr = SExpr(const SIdentKind('ltRel'), measureExpr.span);
        final expectedRelation = _measurePiValue(
          closed.state,
          carrierValue,
          _measurePiValue(closed.state, carrierValue, const VProp()),
        );
        final relationCheck = _checkMeasureExpressionAgainst(
          closed.state,
          relExpr,
          expectedRelation,
          mismatch:
              (actual) => DecreasesRelationTypeMismatch(
                kind.name,
                i,
                '$carrierText -> $carrierText -> Prop',
                actual,
                componentSpan: measureExpr.span,
                span: measureExpr.span,
              ),
        );
        defaultRelationTerm = relationCheck.term;
        defaultRelationValue = relationCheck.value;
      }
      if (defaultRelationValue != null && topEnv.spanOf('natWf') != null) {
        final proofExpr = SExpr(const SIdentKind('natWf'), measureExpr.span);
        final accType = VData('Acc', [
          carrierValue,
          defaultRelationValue,
          VNeutral(NVar(closed.state.ctx.level)),
        ]);
        final expectedProof = _measurePiValue(
          closed.state,
          carrierValue,
          accType,
        );
        final relationText = _prettyMeasureTerm(
          closed.state,
          defaultRelationTerm!,
        );
        final proofCheck = _checkMeasureExpressionAgainst(
          closed.state,
          proofExpr,
          expectedProof,
          mismatch:
              (actual) => DecreasesWellFoundedTypeMismatch(
                kind.name,
                i,
                '(x: $carrierText) -> Acc $carrierText $relationText x',
                actual,
                componentSpan: measureExpr.span,
                span: measureExpr.span,
              ),
        );
        defaultProofTerm = proofCheck.term;
      }
      components.add(
        TypedMeasureComponent(
          index: i,
          measureExpr: measureExpr,
          measureTerm: measureTerm,
          carrierType: carrierValue,
          carrierTerm: carrierTerm,
          carrierExpr: carrierSurface.expr,
          carrierError: carrierSurface.error,
          carrierSort: carrierSort,
          natDefault: true,
          relationName: 'ltRel',
          proofName: 'natWf',
          relationTerm: defaultRelationTerm,
          proofTerm: defaultProofTerm,
        ),
      );
      continue;
    }

    final pair = using[i];
    _checkClosedOverValueParameters(
      kind,
      pair.relation,
      component: i,
      role: 'relation',
    );
    _checkClosedOverValueParameters(
      kind,
      pair.proof,
      component: i,
      role: 'well-foundedness proof',
    );
    final relationBlockRef = _findFreeSurfaceReference(
      analysisExpr(kind.usingPairs![i].relation),
      members,
    );
    if (relationBlockRef != null) {
      throw DecreasesUnsupportedMeasure(
        kind.name,
        'the relation for measure component ${i + 1} references block '
        'member `${relationBlockRef.name}`',
        relationBlockRef.span,
      );
    }
    final proofBlockRef = _findFreeSurfaceReference(
      analysisExpr(kind.usingPairs![i].proof),
      members,
    );
    if (proofBlockRef != null) {
      throw DecreasesUnsupportedMeasure(
        kind.name,
        'the well-foundedness proof for measure component ${i + 1} '
        'references block member `${proofBlockRef.name}`',
        proofBlockRef.span,
      );
    }
    if (_termHasBoundIndex(carrierTerm, valueParamBoundIndices)) {
      throw DecreasesUnsupportedMeasure(
        kind.name,
        'the carrier type of measure component ${i + 1} depends on a '
        'value parameter; a closed relation cannot have type '
        '$carrierText -> $carrierText -> Prop',
        measureExpr.span,
      );
    }

    final relationExpected = _measurePiValue(
      closed.state,
      carrierValue,
      _measurePiValue(closed.state, carrierValue, const VProp()),
    );
    final relationCheck = _checkMeasureExpressionAgainst(
      closed.state,
      pair.relation,
      relationExpected,
      mismatch:
          (actual) => DecreasesRelationTypeMismatch(
            kind.name,
            i,
            '$carrierText -> $carrierText -> Prop',
            actual,
            componentSpan: measureExpr.span,
            span: pair.relation.span,
          ),
    );
    final relationValue = relationCheck.value;
    final relationText = _prettyMeasureTerm(closed.state, relationCheck.term);
    final xLevel = closed.state.ctx.level;
    final accType = VData('Acc', [
      carrierValue,
      relationValue,
      VNeutral(NVar(xLevel)),
    ]);
    final proofExpected = _measurePiValue(closed.state, carrierValue, accType);
    final proofCheck = _checkMeasureExpressionAgainst(
      closed.state,
      pair.proof,
      proofExpected,
      mismatch:
          (actual) => DecreasesWellFoundedTypeMismatch(
            kind.name,
            i,
            '(x: $carrierText) -> Acc $carrierText $relationText x',
            actual,
            componentSpan: measureExpr.span,
            span: pair.proof.span,
          ),
    );
    components.add(
      TypedMeasureComponent(
        index: i,
        measureExpr: measureExpr,
        measureTerm: measureTerm,
        carrierType: carrierValue,
        carrierTerm: carrierTerm,
        carrierExpr: carrierSurface.expr,
        carrierError: carrierSurface.error,
        carrierSort: carrierSort,
        natDefault: false,
        relationExpr: pair.relation,
        proofExpr: pair.proof,
        relationTerm: relationCheck.term,
        proofTerm: proofCheck.term,
      ),
    );
  }

  final branchScopes = _collectMeasureBranchScopes(
    topEnv,
    kind,
    declarationScope,
    decl.state,
  );

  return TypedMeasure(
    funName: kind.name,
    components: List<TypedMeasureComponent>.unmodifiable(components),
    declarationScope: declarationScope,
    relationScope: relationScope,
    branchScopes: List<MeasureBranchScope>.unmodifiable(branchScopes),
    resultSort: resultSort,
  );
}

/// Shared clause-shape preconditions for a measured declaration.
///
/// In T1 a bare identifier measure component is a value-parameter name,
/// matching the existing parameter-name prechecks. A visible top-level
/// constant or constructor used bare (for example `zero`) is rejected
/// here with [DecreasesBadParams] instead of reaching the guarded
/// encoder, which interprets identifier components as parameter names.
/// General expression measures use an application form such as `size t`
/// or `plus m n`.
void _checkMeasureClausePreconditions(
  SFunKind fun,
  DoxaSpan span, {
  required bool checkRecursive,
}) {
  if (fun.usingPairs != null && fun.decreases == null) {
    throw DecreasesBadParams(
      fun.name,
      'a `using` clause requires a `decreases` clause',
      fun.usingSpan ?? span,
    );
  }
  final tby = fun.decreases;
  if (tby == null) return;
  if (fun.structAnn != null) {
    throw DecreasesWithStruct(fun.name, span);
  }
  if (tby.isEmpty) {
    throw DecreasesBadParams(fun.name, 'the measure is empty', span);
  }
  if (fun.params.isEmpty) {
    throw DecreasesBadParams(
      fun.name,
      '`${fun.name}` has no value parameters',
      span,
    );
  }
  final names = _plainMeasureNames(tby);
  if (names != null) {
    final seen = <String>{};
    for (final name in names) {
      if (!seen.add(name)) {
        throw DecreasesBadParams(
          fun.name,
          '`$name` appears more than once in the measure',
          span,
        );
      }
      if (_findParamIndex(fun, name) < 0) {
        throw DecreasesBadParams(
          fun.name,
          '`$name` is not a value parameter of `${fun.name}`',
          span,
        );
      }
    }
  }
  if (checkRecursive &&
      !_hasRecursiveReference(fun.body, {fun.name}) &&
      !_hasRecursiveReference(fun.returnType, {fun.name})) {
    throw DecreasesNonRecursive(fun.name, span);
  }
}

({_ElabState state, List<MeasureBinder> binders}) _buildMeasureScopeState(
  TopEnv topEnv,
  MetaContext metas,
  SFunKind kind, {
  required bool includeValueParams,
  List<_FunBinder> contextBinders = const [],
  _InstanceMethodScope? instanceScope,
  Map<String, TopBindingEntry>? extraTopBindings,
}) {
  var state = _shimState(
    topEnv,
    const _LocalNil(),
    metas: metas,
    instanceScope: instanceScope,
    extraTopBindings: extraTopBindings,
  );
  final binders = <MeasureBinder>[];
  final specs = <(String, SExpr, DoxaSpan, MeasureBinderKind)>[
    for (final binder in contextBinders)
      (binder.name, binder.type, binder.span, MeasureBinderKind.localBinder),
    for (final tp in kind.typeParams)
      (
        tp.name,
        tp.kind ?? const SExpr(STypeKind(null), DoxaSpan.synthetic),
        tp.span,
        MeasureBinderKind.typeParam,
      ),
    if (includeValueParams)
      for (var i = 0; i < kind.params.length; i++)
        (
          kind.params[i].$1,
          kind.params[i].$2,
          i < kind.paramSpans.length ? kind.paramSpans[i] : DoxaSpan.synthetic,
          MeasureBinderKind.valueParam,
        ),
    for (final tp in kind.typeParams)
      for (final c in tp.constraints)
        (
          'inst_${tp.name}_${c.hashCode}',
          _constraintApp(c, tp.name),
          tp.span,
          MeasureBinderKind.constraint,
        ),
  ];
  for (final spec in specs) {
    final (domT, _) = _inferExpr(state, spec.$2);
    final domV = eval(domT, state.ctx.env);
    state = state.push(spec.$1, domV, spec.$3);
    binders.add(MeasureBinder(spec.$1, domV, spec.$4, spec.$3));
  }
  return (state: state, binders: binders);
}

Set<int> _valueParamBoundIndices(
  SFunKind kind,
  int totalDepth, {
  int contextBinderCount = 0,
}) {
  final start = contextBinderCount + kind.typeParams.length;
  return {
    for (var i = 0; i < kind.params.length; i++) totalDepth - 1 - (start + i),
  };
}

Value _forceMeasureValue(_ElabState state, Value value) {
  var current = forceHeadMeta(state.ctx, value);
  if (current is VDelayed) {
    try {
      current = forceHeadMeta(
        state.ctx,
        eval(quote(state.ctx.level, current), state.ctx.env),
      );
    } catch (_) {
      return current;
    }
  }
  return current;
}

Term _measureTermValue(_ElabState state, Term term) {
  final metas = state.ctx.metas;
  if (metas == null) return term;
  return inlineSolvedMetas(term, metas, outerDepth: state.ctx.level);
}

bool _isMeasureNatCarrier(_ElabState state, Value carrier) {
  final result = conv(
    state.ctx.level,
    carrier,
    const VData('Nat', <Value>[]),
    dataDecls: state.ctx.dataDecls,
    metas: state.ctx.metas,
    topBindings: state.ctx.env.topBindings,
  );
  return result.isOk;
}

Value _measurePiValue(_ElabState state, Value domain, Value codomain) =>
    VPi(domain, Closure(state.ctx.env, quote(state.ctx.level + 1, codomain)));

({Term term, Value value}) _checkMeasureExpressionAgainst(
  _ElabState state,
  SExpr expr,
  Value expected, {
  required ElabError Function(String actual) mismatch,
}) {
  final metas = state.ctx.metas;
  String? actualText;
  final snapshot = metas?.snapshot();
  try {
    final (rawTerm, rawType) = _inferExpr(state, expr);
    final (_, insertedType) = _insertImplicits(
      state,
      rawTerm,
      rawType,
      expr.span,
    );
    actualText = _prettyMeasureValue(state, insertedType);
  } catch (_) {
    actualText = null;
  } finally {
    if (metas != null && snapshot != null) metas.restore(snapshot);
  }
  try {
    final term = _checkExpr(state, expr, expected);
    final value = _measureTermValue(state, term);
    return (term: value, value: eval(value, state.ctx.env));
  } on TypeMismatch catch (e) {
    throw mismatch(actualText ?? _prettyMeasureValue(state, e.got));
  }
}

List<String?> _measureOuterNames(_LocalScope names) {
  final innermostFirst = <String?>[];
  var scope = names;
  while (scope is _LocalCons) {
    innermostFirst.add(scope.name_);
    scope = scope.rest;
  }
  return innermostFirst.reversed.toList(growable: false);
}

String _prettyMeasureValue(_ElabState state, Value value) {
  final level = state.ctx.level;
  return prettyTerm(
    quote(level, value),
    outerDepth: level,
    outerNames: _measureOuterNames(state.names),
  );
}

String _prettyMeasureTerm(_ElabState state, Term term) {
  final level = state.ctx.level;
  return prettyTerm(
    term,
    outerDepth: level,
    outerNames: _measureOuterNames(state.names),
  );
}

void _checkClosedOverValueParameters(
  SFunKind kind,
  SExpr expr, {
  required int component,
  required String role,
}) {
  final names = <String>{
    for (final p in kind.params)
      if (p.$1 != '_') p.$1,
  };
  if (names.isEmpty) return;
  final found = _findFreeSurfaceReference(expr, names);
  if (found != null) {
    throw DecreasesUnsupportedMeasure(
      kind.name,
      'the $role for measure component ${component + 1} references value '
      'parameter `${found.name}`; relation and well-foundedness '
      'expressions must be closed over value parameters',
      found.span,
    );
  }
}

/// Reject a direct block-member reference in a `decreasing_by` proof
/// block before the block is encoded or elaborated.
///
/// The scan uses the same tactic-expression shadowing rules as the other
/// tactic-block checks: parameters and type parameters are in scope, and
/// names introduced by `intro`, `cases`, `induction`, or `have` mask a
/// same-named block member from that point on. Local binders inside an
/// explicit expression are handled by [_findFreeSurfaceReferenceAt].
void _checkDecreasingBySelfReference(SFunKind fun, Set<String> blockMembers) {
  final block = fun.decreasingBy;
  if (block == null) return;
  final initialBound = <String>{
    for (final tp in fun.typeParams) tp.name,
    for (final p in fun.params) p.$1,
  };
  final hit = _findFreeSurfaceReferenceAt(block, blockMembers, initialBound);
  if (hit != null) {
    throw RecursionInTacticBlock(fun.name, hit.span);
  }
}

({String name, DoxaSpan span})? _findFreeSurfaceReference(
  SExpr expr,
  Set<String> targets,
) => _findFreeSurfaceReferenceAt(expr, targets, const <String>{});

({String name, DoxaSpan span})? _findFreeSurfaceReferenceAt(
  SExpr expr,
  Set<String> targets,
  Set<String> bound,
) {
  switch (expr.kind) {
    case SIdentKind(:final name):
      return targets.contains(name) && !bound.contains(name)
          ? (name: name, span: expr.span)
          : null;
    case SLevelAppKind(:final target):
      return _findFreeSurfaceReferenceAt(target, targets, bound);
    case STypeKind():
    case SPropKind():
    case SSPropKind():
    case SCalcHoleKind():
      return null;
    case SDotKind(:final qualifier):
      return _findFreeSurfaceReferenceAt(qualifier, targets, bound);
    case SAppKind(:final fn, :final arg):
      return _findFreeSurfaceReferenceAt(fn, targets, bound) ??
          _findFreeSurfaceReferenceAt(arg, targets, bound);
    case SEqKind(:final lhs, :final rhs) || SAppendKind(:final lhs, :final rhs):
      return _findFreeSurfaceReferenceAt(lhs, targets, bound) ??
          _findFreeSurfaceReferenceAt(rhs, targets, bound);
    case SLamKind(:final param, :final domain, :final body):
      return (domain == null
              ? null
              : _findFreeSurfaceReferenceAt(domain, targets, bound)) ??
          _findFreeSurfaceReferenceAt(body, targets, {...bound, param});
    case SPiKind(:final param, :final domain, :final codomain):
      return _findFreeSurfaceReferenceAt(domain, targets, bound) ??
          _findFreeSurfaceReferenceAt(
            codomain,
            targets,
            param == null ? bound : {...bound, param},
          );
    case SLetKind(
      param: final letParam,
      domain: final letDomain,
      bound: final letBound,
      body: final letBody,
      isRec: final letIsRec,
    ):
      final domainHit =
          letDomain == null
              ? null
              : _findFreeSurfaceReferenceAt(letDomain, targets, bound);
      if (domainHit != null) return domainHit;
      final boundHit = _findFreeSurfaceReferenceAt(
        letBound,
        targets,
        letIsRec ? {...bound, letParam} : bound,
      );
      if (boundHit != null) return boundHit;
      return _findFreeSurfaceReferenceAt(letBody, targets, {
        ...bound,
        letParam,
      });
    case SMatchKind(:final scrutinee, :final motive, :final cases):
      final scrutineeHit = _findFreeSurfaceReferenceAt(
        scrutinee,
        targets,
        bound,
      );
      if (scrutineeHit != null) return scrutineeHit;
      if (motive != null) {
        final motiveHit = _findFreeSurfaceReferenceAt(motive, targets, bound);
        if (motiveHit != null) return motiveHit;
      }
      for (final arm in cases) {
        switch (arm) {
          case SMatchCase(:final binders, :final body):
            final armBound = {...bound, ...binders};
            final hit = _findFreeSurfaceReferenceAt(body, targets, armBound);
            if (hit != null) return hit;
          case SWildcardCase(:final body):
            final hit = _findFreeSurfaceReferenceAt(body, targets, bound);
            if (hit != null) return hit;
        }
      }
      return null;
    case SQuotKind(:final carrier, :final relation):
      return _findFreeSurfaceReferenceAt(carrier, targets, bound) ??
          _findFreeSurfaceReferenceAt(relation, targets, bound);
    case SQuotMkKind(:final arg):
      return _findFreeSurfaceReferenceAt(arg, targets, bound);
    case SQuotLiftKind(:final fn, :final proof):
      return _findFreeSurfaceReferenceAt(fn, targets, bound) ??
          _findFreeSurfaceReferenceAt(proof, targets, bound);
    case SQuotSoundKind(:final proof):
      return _findFreeSurfaceReferenceAt(proof, targets, bound);
    case SQuotIndKind(:final proof):
      return _findFreeSurfaceReferenceAt(proof, targets, bound);
    case SCalcKind(:final steps):
      for (final step in steps) {
        final hit =
            _findFreeSurfaceReferenceAt(step.lhs, targets, bound) ??
            _findFreeSurfaceReferenceAt(step.rhs, targets, bound) ??
            _findFreeSurfaceReferenceAt(step.proof, targets, bound);
        if (hit != null) return hit;
      }
      return null;
    case SIntersectionKind(:final constraints):
      for (final constraint in constraints) {
        final hit = _findFreeSurfaceReferenceAt(constraint, targets, bound);
        if (hit != null) return hit;
      }
      return null;
    case SByKind(:final steps):
      ({String name, DoxaSpan span})? found;
      _visitTacticExpressions(
        steps,
        shadowed: bound,
        onExpr: (e, scope) {
          found ??= _findFreeSurfaceReferenceAt(e, targets, scope);
        },
      );
      return found;
  }
}

bool _termHasBoundIndex(Term term, Set<int> indices) {
  if (indices.isEmpty) return false;
  bool walk(Term term, int depth) {
    switch (term) {
      case TBound(:final index):
        return index >= depth && indices.contains(index - depth);
      case TType():
      case TProp():
      case TSProp():
      case TUnknown():
      case TFree():
      case TTop():
      case TMeta():
        return false;
      case TApp(:final fn, :final arg):
        return walk(fn, depth) || walk(arg, depth);
      case TProj(:final expr):
        return walk(expr, depth);
      case TLam(:final domain, :final body):
        return walk(domain, depth) || walk(body, depth + 1);
      case TLet(:final domain, :final bound, :final body):
        return walk(domain, depth) ||
            walk(bound, depth) ||
            walk(body, depth + 1);
      case TPi(:final domain, :final codomain):
        return walk(domain, depth) || walk(codomain, depth + 1);
      case TData(:final args):
        return args.any((arg) => walk(arg, depth));
      case TConstr(:final args):
        return args.any((arg) => walk(arg, depth));
      case TRec(:final motiveSort):
        return motiveSort != null && walk(motiveSort, depth);
      case TMutualRec(:final motiveSorts):
        return motiveSorts.any((sort) => sort != null && walk(sort, depth));
      case TMatch(:final scrutinee, :final motive, :final cases):
        return walk(scrutinee, depth) ||
            (motive != null && walk(motive, depth)) ||
            cases.any((c) => walk(c.body, depth + c.nBinders));
      case TQuot(:final carrier, :final relation, :final sort):
        return walk(carrier, depth) ||
            walk(relation, depth) ||
            walk(sort, depth);
      case TQuotMk(:final arg, :final sort):
        return walk(arg, depth) || walk(sort, depth);
      case TQuotLift(:final fn, :final proof):
        return walk(fn, depth) || walk(proof, depth);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        return walk(lhs, depth) || walk(rhs, depth) || walk(proof, depth);
      case TQuotInd(:final motive, :final proof):
        return walk(motive, depth) || walk(proof, depth);
    }
  }

  return walk(term, 0);
}

/// Build match and recursor branch scopes for a typed measure.
List<MeasureBranchScope> _collectMeasureBranchScopes(
  TopEnv topEnv,
  SFunKind kind,
  MeasureScope declarationScope,
  _ElabState declarationState,
) {
  final collector = _MeasureBranchCollector(kind, declarationScope);
  try {
    collector.walk(declarationState, declarationScope, kind.body);
  } catch (_) {
    // Branch-scope collection is a model for later obligation work. A
    // body that fails elaboration keeps its ordinary diagnostic.
  }
  return collector.branches;
}

final class _MeasureBranchCollector {
  final SFunKind kind;
  final List<MeasureBranchScope> branches = <MeasureBranchScope>[];
  final Set<String> valueParamNames;

  _MeasureBranchCollector(this.kind, MeasureScope declarationScope)
    : valueParamNames = {
        for (final p in kind.params)
          if (p.$1 != '_') p.$1,
      };

  void walk(_ElabState state, MeasureScope scope, SExpr expr) {
    switch (expr.kind) {
      case SIdentKind():
      case STypeKind():
      case SPropKind():
      case SSPropKind():
      case SCalcHoleKind():
        return;
      case SLevelAppKind(:final target):
        walk(state, scope, target);
        return;
      case SDotKind(:final qualifier):
        walk(state, scope, qualifier);
        return;
      case SEqKind(:final lhs, :final rhs) ||
          SAppendKind(:final lhs, :final rhs):
        walk(state, scope, lhs);
        walk(state, scope, rhs);
        return;
      case SAppKind():
        final (head, args) = _flattenApp(expr);
        final flatHead = _flattenDottedIdent(head);
        if (flatHead != null && _isInductiveRecursor(flatHead)) {
          final dot = flatHead.lastIndexOf('.');
          final dataName = flatHead.substring(0, dot);
          final data = state.topEnv.lookupData(dataName);
          if (data != null && _walkRecursor(state, scope, data, args)) {
            return;
          }
        }
        walk(state, scope, head);
        for (final arg in args) {
          walk(state, scope, arg);
        }
        return;
      case SLamKind(:final param, :final domain, :final body):
        if (domain != null) {
          walk(state, scope, domain);
        }
        final typeV =
            domain == null
                ? const VUnknown()
                : _tryMeasureType(state, domain) ?? const VUnknown();
        final binder = MeasureBinder(
          param,
          typeV,
          MeasureBinderKind.localBinder,
          expr.span,
        );
        walk(state.push(param, typeV, expr.span), scope.push(binder), body);
        return;
      case SPiKind(:final param, :final domain, :final codomain):
        walk(state, scope, domain);
        final typeV = _tryMeasureType(state, domain) ?? const VUnknown();
        if (param == null) {
          walk(state, scope, codomain);
        } else {
          final binder = MeasureBinder(
            param,
            typeV,
            MeasureBinderKind.localBinder,
            expr.span,
          );
          walk(
            state.push(param, typeV, expr.span),
            scope.push(binder),
            codomain,
          );
        }
        return;
      case SLetKind(
        param: final letParam,
        domain: final letDomain,
        bound: final letBound,
        body: final letBody,
        isRec: final isRec,
      ):
        if (letDomain != null) walk(state, scope, letDomain);
        walk(state, scope, letBound);
        final typeV =
            (letDomain == null ? null : _tryMeasureType(state, letDomain)) ??
            _tryMeasureExprType(state, letBound) ??
            const VUnknown();
        var boundState = state;
        var boundScope = scope;
        if (isRec) {
          final recBinder = MeasureBinder(
            letParam,
            typeV,
            MeasureBinderKind.localBinder,
            expr.span,
          );
          boundState = boundState.push(letParam, typeV, expr.span);
          boundScope = boundScope.push(recBinder);
        }
        final binder = MeasureBinder(
          letParam,
          typeV,
          MeasureBinderKind.localBinder,
          expr.span,
        );
        walk(
          boundState.push(letParam, typeV, expr.span),
          boundScope.push(binder),
          letBody,
        );
        return;
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        walk(state, scope, scrutinee);
        if (motive != null) walk(state, scope, motive);
        _walkMatch(state, scope, scrutinee, cases);
        return;
      case SQuotKind(:final carrier, :final relation):
        walk(state, scope, carrier);
        walk(state, scope, relation);
        return;
      case SQuotMkKind(:final arg):
        walk(state, scope, arg);
        return;
      case SQuotLiftKind(:final fn, :final proof):
        walk(state, scope, fn);
        walk(state, scope, proof);
        return;
      case SQuotSoundKind(:final proof):
        walk(state, scope, proof);
        return;
      case SQuotIndKind(:final proof):
        walk(state, scope, proof);
        return;
      case SCalcKind(:final steps):
        for (final step in steps) {
          walk(state, scope, step.lhs);
          walk(state, scope, step.rhs);
          walk(state, scope, step.proof);
        }
        return;
      case SIntersectionKind(:final constraints):
        for (final constraint in constraints) {
          walk(state, scope, constraint);
        }
        return;
      case SByKind():
        return;
    }
  }

  void _walkMatch(
    _ElabState state,
    MeasureScope scope,
    SExpr scrutinee,
    List<SMatchCaseArm> cases,
  ) {
    final scrutineeName =
        scrutinee.kind is SIdentKind
            ? (scrutinee.kind as SIdentKind).name
            : null;
    final scrutineeType = _tryMeasureExprType(state, scrutinee);
    final data =
        scrutineeType is VData
            ? state.topEnv.lookupData(scrutineeType.name)
            : null;
    if (scrutineeType is! VData || data == null) {
      for (final arm in cases) {
        walk(state, scope, arm.body);
      }
      return;
    }
    final paramCount = data.params.length;
    final paramsV = <Value>[
      for (var i = 0; i < paramCount; i++)
        i < scrutineeType.args.length
            ? scrutineeType.args[i]
            : const VUnknown(),
    ];
    final indicesV = <Value>[
      for (var i = paramCount; i < scrutineeType.args.length; i++)
        scrutineeType.args[i],
    ];
    for (final arm in cases) {
      switch (arm) {
        case SMatchCase(:final ctor, :final binders, :final body):
          final CtorDecl? ctorDecl = () {
            for (final c in data.ctors) {
              if (c.name == ctor) return c;
            }
            return null;
          }();
          if (ctorDecl == null) {
            walk(state, scope, body);
            continue;
          }
          var armState = state;
          var armScope = scope;
          final introduced = <MeasureBinder>[];
          final masked = <String>[];
          Env paramsEnv = ENil.withRegistries(
            dataDecls: state.ctx.dataDecls,
            topBindings: state.ctx.env.topBindings,
          );
          for (final param in paramsV) {
            paramsEnv = paramsEnv.extend(param);
          }
          var teleEnv = paramsEnv;
          for (var j = 0; j < ctorDecl.args.length; j++) {
            Value argType;
            try {
              argType = _forceMeasureValue(
                state,
                eval(ctorDecl.args[j].type, teleEnv),
              );
            } catch (_) {
              argType = const VUnknown();
            }
            final name =
                j < binders.length
                    ? binders[j]
                    : (ctorDecl.args[j].name ?? '_');
            final binder = MeasureBinder(
              name,
              argType,
              MeasureBinderKind.constructorArg,
              arm.span,
            );
            if (name != '_') {
              introduced.add(binder);
              if (valueParamNames.contains(name)) masked.add(name);
            }
            armState = armState.push(name, argType, arm.span);
            armScope = armScope.push(binder);
            final neutral = VNeutral(NVar(armState.ctx.level - 1));
            teleEnv = teleEnv.extend(neutral);
          }
          // A family match arm may name induction hypotheses after the
          // constructor-argument binders.
          for (var j = ctorDecl.args.length; j < binders.length; j++) {
            final name = binders[j];
            final binder = MeasureBinder(
              name,
              const VUnknown(),
              MeasureBinderKind.inductionHypothesis,
              arm.span,
            );
            if (name != '_') {
              introduced.add(binder);
              if (valueParamNames.contains(name)) masked.add(name);
            }
            armState = armState.push(name, const VUnknown(), arm.span);
            armScope = armScope.push(binder);
          }
          if (data.indices.isNotEmpty) {
            for (var k = 0; k < data.indices.length; k++) {
              Value eqType = const VUnknown();
              try {
                final indexTypeV = eval(data.indices[k].type, paramsEnv);
                final lhs =
                    k < indicesV.length ? indicesV[k] : const VUnknown();
                final rhs =
                    k < ctorDecl.resultIndices.length
                        ? eval(ctorDecl.resultIndices[k], teleEnv)
                        : lhs;
                if (state.topEnv.lookupData('Eq') != null) {
                  eqType = VData(
                    'Eq',
                    [indexTypeV, lhs, rhs],
                    levels: const [LLevel(0)],
                  );
                }
              } catch (_) {
                eqType = const VUnknown();
              }
              final eqName =
                  '__index_eq_${scrutineeName ?? 'scrutinee'}'
                  '_${ctorDecl.name}_$k';
              final eqBinder = MeasureBinder(
                eqName,
                eqType,
                MeasureBinderKind.indexEquation,
                arm.span,
              );
              introduced.add(eqBinder);
              armState = armState.push(eqName, eqType, arm.span);
              armScope = armScope.push(eqBinder);
            }
          }
          branches.add(
            MeasureBranchScope(
              kind: 'match',
              scrutinee: scrutineeName,
              constructor: ctorDecl.name,
              scope: armScope,
              introduced: List<MeasureBinder>.unmodifiable(introduced),
              maskedValueParameters: List<String>.unmodifiable(masked.toSet()),
            ),
          );
          walk(armState, armScope, body);
        case SWildcardCase(:final body):
          walk(state, scope, body);
      }
    }
  }

  bool _walkRecursor(
    _ElabState state,
    MeasureScope scope,
    DataDecl data,
    List<SExpr> args,
  ) {
    final paramCount = data.params.length;
    final motiveIndex = paramCount;
    final indexStart = motiveIndex + 1;
    final indexCount = data.indices.length;
    final methodStart = indexStart + indexCount;
    final methodCount = data.ctors.length;
    final scrutineeIndex = methodStart + methodCount;
    final required = scrutineeIndex + 1;
    if (args.length < required) return false;

    // Walk the non-method arguments for nested refinements.
    for (var i = 0; i < methodStart; i++) {
      walk(state, scope, args[i]);
    }
    walk(state, scope, args[scrutineeIndex]);
    for (var i = scrutineeIndex + 1; i < args.length; i++) {
      walk(state, scope, args[i]);
    }

    final paramsV = <Value>[
      for (var i = 0; i < paramCount; i++)
        _tryMeasureExprValue(state, args[i]) ?? const VUnknown(),
    ];
    final indexValues = <Value>[
      for (var k = 0; k < indexCount; k++)
        _tryMeasureExprValue(state, args[indexStart + k]) ?? const VUnknown(),
    ];
    Env paramsEnv = ENil.withRegistries(
      dataDecls: state.ctx.dataDecls,
      topBindings: state.ctx.env.topBindings,
    );
    for (final param in paramsV) {
      paramsEnv = paramsEnv.extend(param);
    }

    for (var methodIdx = 0; methodIdx < methodCount; methodIdx++) {
      final ctorDecl = data.ctors[methodIdx];
      final methodExpr = args[methodStart + methodIdx];
      var armState = state;
      var armScope = scope;
      final introduced = <MeasureBinder>[];
      final masked = <String>[];
      var current = methodExpr;
      var teleArgsEnv = paramsEnv;
      // Constructor-argument binders: the first ctor.args.length lambdas.
      for (var j = 0; j < ctorDecl.args.length; j++) {
        final kind = current.kind;
        if (kind is! SLamKind) break;
        if (kind.domain != null) {
          walk(armState, armScope, kind.domain!);
        }
        final typeV =
            kind.domain == null
                ? const VUnknown()
                : _tryMeasureType(armState, kind.domain!) ?? const VUnknown();
        final name = kind.param;
        final binder = MeasureBinder(
          name,
          typeV,
          MeasureBinderKind.constructorArg,
          methodExpr.span,
        );
        if (name != '_') {
          introduced.add(binder);
          if (valueParamNames.contains(name)) masked.add(name);
        }
        armState = armState.push(name, typeV, methodExpr.span);
        armScope = armScope.push(binder);
        final neutral = VNeutral(NVar(armState.ctx.level - 1));
        teleArgsEnv = teleArgsEnv.extend(neutral);
        current = kind.body;
      }
      // The recursor method's remaining IH binders follow the
      // constructor-argument binders. Consume exactly one lambda per
      // recursive constructor argument.
      final ihCount =
          ctorDecl.args
              .where((arg) => _isRecursiveCtorArg(data.name, arg.type))
              .length;
      for (var ihIdx = 0; ihIdx < ihCount; ihIdx++) {
        final kind = current.kind;
        if (kind is! SLamKind) break;
        if (kind.domain != null) {
          walk(armState, armScope, kind.domain!);
        }
        final typeV =
            kind.domain == null
                ? const VUnknown()
                : _tryMeasureType(armState, kind.domain!) ?? const VUnknown();
        final name = kind.param;
        final binder = MeasureBinder(
          name,
          typeV,
          MeasureBinderKind.inductionHypothesis,
          methodExpr.span,
        );
        if (name != '_') {
          introduced.add(binder);
          if (valueParamNames.contains(name)) masked.add(name);
        }
        armState = armState.push(name, typeV, methodExpr.span);
        armScope = armScope.push(binder);
        current = kind.body;
      }
      if (data.indices.isNotEmpty) {
        for (var k = 0; k < data.indices.length; k++) {
          Value eqType = const VUnknown();
          try {
            final indexTypeV = eval(data.indices[k].type, paramsEnv);
            final lhs =
                k < indexValues.length ? indexValues[k] : const VUnknown();
            final rhs =
                k < ctorDecl.resultIndices.length
                    ? eval(ctorDecl.resultIndices[k], teleArgsEnv)
                    : lhs;
            if (state.topEnv.lookupData('Eq') != null) {
              eqType = VData(
                'Eq',
                [indexTypeV, lhs, rhs],
                levels: const [LLevel(0)],
              );
            }
          } catch (_) {
            eqType = const VUnknown();
          }
          final eqName = '__index_eq_${data.name}_${ctorDecl.name}_$k';
          final eqBinder = MeasureBinder(
            eqName,
            eqType,
            MeasureBinderKind.indexEquation,
            methodExpr.span,
          );
          introduced.add(eqBinder);
          armState = armState.push(eqName, eqType, methodExpr.span);
          armScope = armScope.push(eqBinder);
        }
      }
      branches.add(
        MeasureBranchScope(
          kind: 'recursor',
          scrutinee:
              args[scrutineeIndex].kind is SIdentKind
                  ? (args[scrutineeIndex].kind as SIdentKind).name
                  : null,
          constructor: ctorDecl.name,
          scope: armScope,
          introduced: List<MeasureBinder>.unmodifiable(introduced),
          maskedValueParameters: List<String>.unmodifiable(masked.toSet()),
        ),
      );
      walk(armState, armScope, current);
    }
    return true;
  }
}

Value? _tryMeasureType(_ElabState state, SExpr typeExpr) {
  try {
    final (term, _) = _inferExpr(state, typeExpr);
    return _forceMeasureValue(state, eval(term, state.ctx.env));
  } catch (_) {
    return null;
  }
}

Value? _tryMeasureExprType(_ElabState state, SExpr expr) {
  try {
    final (_, type) = _inferExpr(state, expr);
    return _forceMeasureValue(state, type);
  } catch (_) {
    return null;
  }
}

Value? _tryMeasureExprValue(_ElabState state, SExpr expr) {
  try {
    final (term, _) = _inferExpr(state, expr);
    return eval(term, state.ctx.env);
  } catch (_) {
    return null;
  }
}

// ---------------------------------------------------------------------------
// Structural-recursion checker
// ---------------------------------------------------------------------------

/// Walks [kind]'s body, return type, and parameter types looking for
/// references to names in [blockMembers], the set of functions in
/// the same mutual block as [kind], including [kind.name] itself.
///
/// Each reference must be an applied call to a block member. A call is
/// guarded when the callee's designated value argument (after accounting
/// for the callee's explicit type arguments) is a simple identifier bound
/// to a strict syntactic subterm of the caller's unshadowed designated
/// parameter. A non-guarded call to a different block member is allowed
/// only when its designated argument is the caller's unshadowed designated
/// parameter itself, unchanged; such calls are recorded as unguarded
/// cross-member edges and their graph must be acyclic. A non-guarded
/// self-call is always rejected, including a call that passes the
/// designated parameter unchanged. Every other call raises
/// [NonStructuralRecursion].
///
/// The designated argument convention: the first explicit value-level
/// `fun` parameter, or the `{struct name}` parameter. Type-parameter
/// binders ([SFunKind.typeParams]) do not count. A function with no value
/// parameters has no designated argument, so any reference to a block
/// member from its body is non-structural by definition.
///
/// A call may supply the callee's explicit type arguments before its value
/// arguments. The walker offsets the designated value position by that
/// count; implicit type parameters never appear in an argument list.
///
/// Strict sub-term relation (syntactic and scope-aware):
///   * A pattern binder introduced by `match`ing on the designated
///     parameter or a tracked strict subterm is itself a strict subterm.
///   * Constructor-argument binders of a recursor method are strict
///     subterms when the recursor's scrutinee is the designated parameter
///     or a tracked strict subterm. Induction-hypothesis binders are not.
///   * Ordinary lambda, `let`, and Pi binders are never strict subterms.
///   * No other identifier qualifies, in particular, the designated
///     parameter itself is not a strict subterm of itself.
///
/// Shadowing is mask-aware: lambda, Pi, `let`, match, and recursor binders
/// that reuse a designated-parameter, tracked-subterm, or block-member name
/// replace the earlier referent in scope. A match or recursor scrutinee is
/// a tracked source only when its identifier resolves to the designated
/// parameter or a tracked strict subterm in the current scope.
///
/// Every argument expression of every call is walked, including argument
/// zero, so nested recursive calls cannot escape the check.
///
/// Exposed as a stand-alone, directly testable entry point; the
/// elaboration pipeline invokes it from [_elabDecl]'s `fun` paths.
void checkStructuralRecursion(
  SFunKind kind,
  Set<String> blockMembers, [
  Map<String, int> memberDeclIdxs = const <String, int>{},
  List<SFunKind> blockKinds = const <SFunKind>[],
  List<DataDecl> dataDecls = const <DataDecl>[],
]) {
  final calls = <_CrossCall>[];
  final allKinds = [kind, ...blockKinds];
  final typeParamCounts = <String, int>{
    for (final k in allKinds) k.name: _explicitTypeParamCount(k),
  };
  final valueParamCounts = <String, int>{
    for (final k in allKinds) k.name: k.params.length,
  };
  final declIdxs = <String, int>{
    for (final k in allKinds)
      k.name: memberDeclIdxs[k.name] ?? _designatedArgIndex(k) ?? 0,
  };
  for (final k in allKinds) {
    _checkStructuralRecursion(
      k,
      blockMembers,
      declIdxs,
      memberTypeParamCounts: typeParamCounts,
      memberValueParamCounts: valueParamCounts,
      callerName: k.name,
      unguardedCrossCalls: calls,
      dataDecls: dataDecls,
    );
  }
  _analyzeCrossCallCycles(calls, blockMembers);
}

/// The number of type arguments a call to [kind] supplies explicitly.
///
/// Implicit type parameters are inserted by the elaborator and never appear
/// in a surface argument list, so they do not shift the value-argument
/// positions. Constraints add implicit dictionary binders after the value
/// parameters and do not appear in [SFunKind.params] either.
int _explicitTypeParamCount(SFunKind kind) =>
    kind.typeParams.where((tp) => !tp.isImplicit).length;

/// Find the de-Bruijn position of a value parameter [name] in [fun].
/// Returns the position counting type params first, so the first value
/// param has position [fun.typeParams.length]. Returns -1 if not found.
int _findParamIndex(SFunKind fun, String name) {
  for (var i = 0; i < fun.params.length; i++) {
    if (fun.params[i].$1 == name) return fun.typeParams.length + i;
  }
  return -1;
}

/// The parameter names of a lexicographic measure, or null when a
/// component is not a bare identifier (the single-expression form).
///
/// Bare identifier components are parameter-only in T1, including names
/// that resolve to top-level constants or constructors. Expression
/// measures over visible library declarations use application form.
List<String>? _plainMeasureNames(List<SExpr> measure) {
  final names = <String>[];
  for (final expr in measure) {
    final kind = expr.kind;
    if (kind is! SIdentKind) return null;
    names.add(kind.name);
  }
  return names;
}

/// The two parameter names of a `plus` measure, or null when [expr] is not
/// `plus p q` over two bare identifiers.
({String first, SExpr second})? _plusMeasureParts(SExpr expr) {
  final (head, args) = _flattenApp(expr);
  final headKind = head.kind;
  if (headKind is! SIdentKind || headKind.name != 'plus' || args.length != 2) {
    return null;
  }
  final firstKind = args[0].kind;
  final secondKind = args[1].kind;
  if (firstKind is! SIdentKind || secondKind is! SIdentKind) return null;
  return (first: firstKind.name, second: args[1]);
}

/// Validate a `decreasing_by` measure expression. Every identifier must be a
/// Nat value parameter or one of the supported Nat operations.
void _validateArbitraryMeasure(SFunKind kind, SExpr measure) {
  const operations = <String>{
    'sub',
    'plus',
    'multiply',
    'pred',
    'zero',
    'succ',
  };
  for (final name in _surfaceNames(measure)) {
    if (operations.contains(name)) continue;
    final index = kind.params.indexWhere((p) => p.$1 == name);
    if (index < 0) {
      throw DecreasesBadParams(
        kind.name,
        '`$name` is not a value parameter of `${kind.name}`',
        measure.span,
      );
    }
    final type = kind.params[index].$2.kind;
    if (type is! SIdentKind || type.name != 'Nat') {
      throw DecreasesUnsupportedMeasure(
        kind.name,
        'the measure parameter `$name` must have type Nat',
        measure.span,
      );
    }
  }
}

// ---------------------------------------------------------------------------
// Automated well-founded encoding for a single Nat measure
// ---------------------------------------------------------------------------

/// Elaborate a single measured function into the sound `Acc.rect` encoding.
///
/// The generated term has the parameter-carrying motive from the hand-written
/// foundation:
///
///   P q = (x1: T1) -> ... -> (xk: Tk) -> Eq Nat mu(x) q -> R
///
/// The step receives the current parameters, the equation relating their
/// measure to the step measure, and the induction hypothesis at every smaller
/// measure with the same parameters and equation. Each recursive call passes
/// the smaller parameters, transports the decrease proof across the equation,
/// and supplies the reflexive index equation.
///
/// This encoder supports a value parameter as the measure, a sum
/// `p + q` of two Nat value parameters that descends on the first, and an
/// arbitrary Nat measure with a `decreasing_by` block. Shapes outside this
/// encoder's narrow operation vocabulary raise [_MeasureEncodingUnsupported];
/// the caller tries the general typed encoder or reports a named diagnostic.
/// An encoded measured function plus the obligation text of its
/// `decreasing_by` block, for a diagnostic when the block fails.
///
/// [encoding] names the elaborator path that produced [kind]: `acc-rect`
/// for `_encodeMeasuredFun` and `lexicographic-tuple` for `_encodeLexFun`.
/// [nestedMeasuredMatch] records whether the measured rewriter lowered a
/// nested match on the measured parameter with `_recursorMatch`.
final class _CallObligation {
  final String obligation;
  final List<String> binders;
  final DoxaSpan span;

  const _CallObligation(this.obligation, this.binders, this.span);
}

_CallObligation? _obligationForSpan(
  List<_CallObligation> obligations,
  DoxaSpan span,
) {
  for (final obligation in obligations) {
    if (!obligation.span.isSynthetic &&
        !span.isSynthetic &&
        span.start >= obligation.span.start &&
        span.end <= obligation.span.end) {
      return obligation;
    }
  }
  if (obligations.isEmpty) return null;
  return obligations.last;
}

typedef _EncodedFun =
    ({
      SFunKind kind,
      List<_CallObligation> obligations,
      String encoding,
      bool nestedMeasuredMatch,
    });

/// Parse a `decreasing_by` arm label of the form `call_N` with N >= 1.
int? _callSiteLabelNumber(String label) {
  final match = RegExp(r'^call_([1-9][0-9]*)$').firstMatch(label);
  if (match == null) return null;
  return int.tryParse(match.group(1)!);
}

/// Validate label shape, duplicate labels, and mixed labelled/unlabelled
/// arms before encoding. Call-site count validation runs after the
/// rewriter has counted every recursive call site.
void _validateDecreasingByLabelsBasic(
  String funName,
  SByKind byKind,
  SExpr proofBlock,
) {
  final labels = byKind.armLabels;
  if (labels == null) return;
  final labelSpans = byKind.armLabelSpans;
  final armSpans = byKind.armSpans;
  final seen = <int>{};
  for (var i = 0; i < labels.length; i++) {
    final label = labels[i];
    final labelSpan =
        labelSpans != null && i < labelSpans.length
            ? labelSpans[i]
            : (armSpans != null && i < armSpans.length
                ? armSpans[i]
                : proofBlock.span);
    if (label == null) {
      final armSpan =
          armSpans != null && i < armSpans.length
              ? armSpans[i]
              : proofBlock.span;
      throw DecreasesBadParams(
        funName,
        'a labelled decreasing_by block cannot mix labelled and '
        'unlabelled arms; add a call_N label to this arm',
        armSpan,
      );
    }
    final number = _callSiteLabelNumber(label);
    if (number == null) {
      throw DecreasesBadParams(
        funName,
        'decreasing_by arm label `$label` is not a call-site name '
        '(expected call_1, call_2, ...)',
        labelSpan,
      );
    }
    if (!seen.add(number)) {
      throw DecreasesBadParams(
        funName,
        'decreasing_by arm label `$label` appears more than once',
        labelSpan,
      );
    }
  }
}

void _validateDecreasingByLabelsAgainstCount(
  String funName,
  SByKind byKind,
  SExpr proofBlock,
  int callSites,
) {
  final labels = byKind.armLabels;
  if (labels == null) return;
  final labelSpans = byKind.armLabelSpans;
  final numbers = <int>[];
  for (var i = 0; i < labels.length; i++) {
    final label = labels[i]!;
    final number = _callSiteLabelNumber(label)!;
    final labelSpan =
        labelSpans != null && i < labelSpans.length
            ? labelSpans[i]
            : proofBlock.span;
    if (number > callSites) {
      throw DecreasesBadParams(
        funName,
        'decreasing_by arm label `$label` does not match a recursive call '
        'site; `$funName` has $callSites call site'
        '${callSites == 1 ? '' : 's'}',
        labelSpan,
      );
    }
    numbers.add(number);
  }
  final present = numbers.toSet();
  for (var i = 1; i <= callSites; i++) {
    if (!present.contains(i)) {
      throw DecreasesBadParams(
        funName,
        'decreasing_by block is missing an arm for call_$i',
        proofBlock.span,
      );
    }
  }
}

_EncodedFun _encodeMeasuredFun(
  TopEnv topEnv,
  SFunKind kind,
  SExpr measureExpr, {
  TypedMeasure? typed,
  _InstanceMethodScope? instanceScope,
  SFunKind? recursionKind,
}) {
  final proofBlock = kind.decreasingBy;
  final proofByKind =
      proofBlock != null && proofBlock.kind is SByKind
          ? proofBlock.kind as SByKind
          : null;
  if (proofBlock != null && proofByKind != null && proofByKind.hasArmLabels) {
    _validateDecreasingByLabelsBasic(kind.name, proofByKind, proofBlock);
  }
  String? measureName;
  SExpr? plusSecond;
  int? measureParamIndex;
  if (proofBlock != null) {
    if (kind.decreases == null || kind.decreases!.length != 1) {
      throw DecreasesUnsupportedMeasure(
        kind.name,
        'a decreasing_by block needs a single measure component',
        measureExpr.span,
      );
    }
    _validateArbitraryMeasure(kind, measureExpr);
  } else {
    final measureKind = measureExpr.kind;
    if (measureKind is SIdentKind) {
      measureName = measureKind.name;
    } else {
      final parts = _plusMeasureParts(measureExpr);
      if (parts == null) {
        throw DecreasesUnsupportedMeasure(
          kind.name,
          'the automated encoding supports a value parameter or a sum of two '
          'Nat parameters as the measure; this expression needs a different '
          'decrease lemma',
          measureExpr.span,
        );
      }
      measureName = parts.first;
      plusSecond = parts.second;
      final secondName = (plusSecond.kind as SIdentKind).name;
      if (secondName == measureName) {
        throw DecreasesUnsupportedMeasure(
          kind.name,
          'a sum measure needs two distinct parameters',
          measureExpr.span,
        );
      }
      final secondIndex = kind.params.indexWhere((p) => p.$1 == secondName);
      if (secondIndex < 0) {
        throw DecreasesBadParams(
          kind.name,
          '`$secondName` is not a value parameter of `${kind.name}`',
          measureExpr.span,
        );
      }
      final secondType = kind.params[secondIndex].$2.kind;
      if (secondType is! SIdentKind || secondType.name != 'Nat') {
        throw DecreasesUnsupportedMeasure(
          kind.name,
          'the sum parameter `$secondName` must have type Nat',
          measureExpr.span,
        );
      }
    }
    if (measureName == '_') {
      throw DecreasesBadParams(
        kind.name,
        'the measure parameter must be named',
        measureExpr.span,
      );
    }
    measureParamIndex = kind.params.indexWhere((p) => p.$1 == measureName);
    if (measureParamIndex < 0) {
      throw DecreasesBadParams(
        kind.name,
        '`$measureName` is not a value parameter of `${kind.name}`',
        measureExpr.span,
      );
    }
    final measureType = kind.params[measureParamIndex].$2;
    final measureTypeKind = measureType.kind;
    if (measureTypeKind is! SIdentKind || measureTypeKind.name != 'Nat') {
      throw DecreasesUnsupportedMeasure(
        kind.name,
        'the measure parameter `$measureName` must have type Nat',
        measureExpr.span,
      );
    }

    // The syntactic checker supplies the call-shape validation and the
    // `by`-block rejection. A non-decreasing call fails here with the
    // existing diagnostic before any term is generated.
    _checkMeasuredRecursion(recursionKind ?? kind, [measureName]);
  }

  final resultFits =
      typed == null
          ? _resultFitsType0AccRectMotive(topEnv, kind)
          : typed.resultSort is VType &&
              levelEq(normalizeLevel((typed.resultSort as VType).level), lZero);
  if (!resultFits) {
    throw const _MeasureEncodingUnsupported(
      'the result type does not fit the Type 0 Acc.rect motive',
    );
  }

  final measureParams =
      proofBlock != null
          ? {
            for (final name in _surfaceNames(measureExpr))
              if (kind.params.any((p) => p.$1 == name)) name,
          }
          : <String>{measureName!};

  final used =
      _surfaceNames(kind.body)
        ..addAll(_surfaceNames(kind.returnType))
        ..addAll([
          for (final p in kind.params) p.$1,
          for (final tp in kind.typeParams) tp.name,
        ]);
  if (typed != null) {
    used.addAll([
      for (final b in typed.declarationScope.binders)
        if (b.kind == MeasureBinderKind.localBinder) b.name,
    ]);
  }
  final xName = _freshSurfaceName('__wf_x', used);
  final ihName = _freshSurfaceName('__wf_ih', used);
  final eqName = _freshSurfaceName('__wf_eq', used);
  final qName = _freshSurfaceName('__wf_q', used);
  final vName = _freshSurfaceName('__wf_v', used);
  final yName = _freshSurfaceName('__wf_y', used);
  final accName = _freshSurfaceName('__wf_acc', used);
  final plusSecondName =
      plusSecond == null ? null : (plusSecond.kind as SIdentKind).name;
  final plusSecondIndex =
      plusSecondName == null
          ? null
          : kind.params.indexWhere((p) => p.$1 == plusSecondName);

  final rewriter = _MeasureEncodingRewriter(
    kind: kind,
    measureExpr: measureExpr,
    measureName: measureName,
    measureIndex: measureParamIndex,
    measureParams: measureParams,
    plusSecond: plusSecond,
    plusSecondIndex: plusSecondIndex,
    proofBlock: proofBlock,
    ihName: ihName,
    xName: xName,
    eqName: eqName,
    instanceScope: instanceScope,
  );
  final rewrittenBody = rewriter.rewrite(kind.body);
  if (proofBlock != null) {
    if (proofByKind != null && proofByKind.hasArmLabels) {
      _validateDecreasingByLabelsAgainstCount(
        kind.name,
        proofByKind,
        proofBlock,
        rewriter.callSites,
      );
    } else if (rewriter.callSites != 1) {
      throw _MeasureEncodingUnsupported(
        'the decreasing_by block supports one recursive call site; '
        '${rewriter.callSites} found',
      );
    }
  }

  // Check the required bindings only after the rewriter accepts an encoded
  // shape.
  final required = <String>[
    'Acc',
    'Nat',
    'ltRel',
    'natWf',
    'eqSelf',
    'Lt',
    'ltSucc',
    'ltTrans',
    if (plusSecond != null) 'plusLtSucc',
  ];
  for (final name in required) {
    if (topEnv.spanOf(name) == null) {
      throw DecreasesLibraryMissing(kind.name, name, measureExpr.span);
    }
  }

  final paramNames = [for (final p in kind.params) p.$1];
  final paramTypes = [for (final p in kind.params) p.$2];

  SExpr piChain(SExpr result) {
    var term = result;
    for (var i = paramNames.length - 1; i >= 0; i--) {
      term = _encPi(paramNames[i], paramTypes[i], term);
    }
    return term;
  }

  // P q = (x1: T1) -> ... -> (xk: Tk) -> Eq Nat mu(x) q -> R
  final motiveCodomain = _encArrow(
    _encEqNat(measureExpr, _encId(qName)),
    kind.returnType,
  );
  final motive = _encLam(
    qName,
    _encId('Nat'),
    _encLam(
      vName,
      _encApply(_encId('Acc'), [_encId('Nat'), _encId('ltRel'), _encId(qName)]),
      piChain(motiveCodomain),
    ),
  );

  // ih : (y: Nat) -> ltRel y x ->
  //        (x1: T1) -> ... -> (xk: Tk) -> Eq Nat mu(x) y -> R
  final ihCodomain = _encArrow(
    _encEqNat(measureExpr, _encId(yName)),
    kind.returnType,
  );
  final ihType = _encPi(
    yName,
    _encId('Nat'),
    _encArrow(_encLt(_encId(yName), _encId(xName)), piChain(ihCodomain)),
  );
  final accessorType = _encPi(
    yName,
    _encId('Nat'),
    _encArrow(
      _encLt(_encId(yName), _encId(xName)),
      _encApply(_encId('Acc'), [_encId('Nat'), _encId('ltRel'), _encId(yName)]),
    ),
  );

  var step = rewrittenBody;
  step = _encLam(eqName, _encEqNat(measureExpr, _encId(xName)), step);
  for (var i = paramNames.length - 1; i >= 0; i--) {
    step = _encLam(paramNames[i], paramTypes[i], step);
  }
  step = _encLam(ihName, ihType, step);
  step = _encLam(accName, accessorType, step);
  step = _encLam(xName, _encId('Nat'), step);

  final wrapper = _encApply(_encDot('Acc', 'rect'), [
    _encId('Nat'),
    _encId('ltRel'),
    motive,
    measureExpr,
    step,
    _encApply(_encId('natWf'), [measureExpr]),
    for (final name in paramNames) _encId(name),
    _encApply(_encId('eqSelf'), [measureExpr]),
  ]);

  return (
    kind: SFunKind(
      kind.name,
      kind.typeParams,
      kind.params,
      kind.returnType,
      wrapper,
      isOpaque: kind.isOpaque,
      paramSpans: kind.paramSpans,
      levelParams: kind.levelParams,
    ),
    obligations: rewriter.callObligations,
    encoding: 'acc-rect',
    nestedMeasuredMatch: rewriter.nestedMeasuredMatch,
  );
}

/// Elaborate a plain two-parameter lexicographic measure into the nested
/// `Acc.rect` encoding.
///
/// The outer recursor is over the first measure; its step takes the second
/// parameter as an argument. An inner recursor over the second measure
/// computes the equal-first case. A call that decreases the first component
/// uses the outer induction hypothesis; a call that keeps the first component
/// and decreases the second uses the inner one. The static lexicographic
/// checker has already accepted every call shape.
///
/// A shape this builder cannot express raises [_MeasureEncodingUnsupported],
/// so the caller tries the general lexicographic or typed well-founded encoder.
_EncodedFun _encodeLexFun(
  TopEnv topEnv,
  SFunKind kind, {
  TypedMeasure? typed,
  _InstanceMethodScope? instanceScope,
  SFunKind? recursionKind,
}) {
  final decreases = kind.decreases;
  if (decreases == null || decreases.length != 2 || kind.decreasingBy != null) {
    throw const _MeasureEncodingUnsupported(
      'the lexicographic encoder supports a plain two-component measure',
    );
  }
  final names = _plainMeasureNames(decreases);
  if (names == null) {
    throw const _MeasureEncodingUnsupported(
      'the lexicographic encoder supports two named parameters',
    );
  }
  if (kind.params.length != 2) {
    throw const _MeasureEncodingUnsupported(
      'the lexicographic encoder supports exactly two value parameters',
    );
  }
  final firstParam = kind.params[0].$1;
  final secondParam = kind.params[1].$1;
  if (names[0] != firstParam || names[1] != secondParam) {
    throw const _MeasureEncodingUnsupported(
      'the lexicographic encoder needs the measure to name the value '
      'parameters in order',
    );
  }
  for (final param in kind.params) {
    final type = param.$2.kind;
    if (type is! SIdentKind || type.name != 'Nat') {
      throw const _MeasureEncodingUnsupported(
        'the lexicographic encoder supports Nat value parameters',
      );
    }
  }
  // A dependent return type would need a per-step substitution the nested
  // scheme does not carry; the caller tries the general encoders.
  final returnNames = _surfaceNames(kind.returnType);
  if (returnNames.contains(firstParam) ||
      returnNames.contains(secondParam) ||
      _hasRecursiveReference(kind.returnType, {kind.name})) {
    throw const _MeasureEncodingUnsupported(
      'the lexicographic encoder supports a return type that does not '
      'mention the measured parameters',
    );
  }
  final resultFits =
      typed == null
          ? _resultFitsType0AccRectMotive(topEnv, kind)
          : typed.resultSort is VType &&
              levelEq(normalizeLevel((typed.resultSort as VType).level), lZero);
  if (!resultFits) {
    throw const _MeasureEncodingUnsupported(
      'the lexicographic encoder supports result types that fit the '
      'Type 0 Acc.rect motive',
    );
  }
  _checkMeasuredRecursion(recursionKind ?? kind, names);

  final used =
      _surfaceNames(kind.body)
        ..addAll(returnNames)
        ..addAll(names)
        ..addAll([for (final tp in kind.typeParams) tp.name]);
  if (typed != null) {
    used.addAll([
      for (final b in typed.declarationScope.binders)
        if (b.kind == MeasureBinderKind.localBinder) b.name,
    ]);
  }
  String fresh(String base) => _freshSurfaceName(base, used);
  final xName = fresh('__wf_x');
  final qName = fresh('__wf_q');
  final qOuter = fresh('__wf_qo');
  final n2Name = fresh('__wf_n');
  final accName = fresh('__wf_acc');
  final acc2Name = fresh('__wf_acc2');
  final vOuter = fresh('__wf_vo');
  final yName = fresh('__wf_y');
  final y2Name = fresh('__wf_y2');
  final ihName = fresh('__wf_ih');
  final ih2Name = fresh('__wf_ih2');

  final returnType = kind.returnType;

  // Inner motive P2 q v = R.
  final innerMotive = _encLam(
    qName,
    _encId('Nat'),
    _encLam(
      acc2Name,
      _encApply(_encId('Acc'), [_encId('Nat'), _encId('ltRel'), _encId(qName)]),
      returnType,
    ),
  );
  final innerAccessorType = _encPi(
    y2Name,
    _encId('Nat'),
    _encArrow(
      _encLt(_encId(y2Name), _encId(qName)),
      _encApply(_encId('Acc'), [
        _encId('Nat'),
        _encId('ltRel'),
        _encId(y2Name),
      ]),
    ),
  );
  final innerIhType = _encPi(
    y2Name,
    _encId('Nat'),
    _encArrow(_encLt(_encId(y2Name), _encId(qName)), returnType),
  );

  // Outer motive P q v = (n2: Nat) -> R.
  final outerMotive = _encLam(
    qOuter,
    _encId('Nat'),
    _encLam(
      vOuter,
      _encApply(_encId('Acc'), [
        _encId('Nat'),
        _encId('ltRel'),
        _encId(qOuter),
      ]),
      _encArrow(_encId('Nat'), returnType),
    ),
  );
  final outerAccessorType = _encPi(
    yName,
    _encId('Nat'),
    _encArrow(
      _encLt(_encId(yName), _encId(xName)),
      _encApply(_encId('Acc'), [_encId('Nat'), _encId('ltRel'), _encId(yName)]),
    ),
  );
  final outerIhType = _encPi(
    yName,
    _encId('Nat'),
    _encArrow(
      _encLt(_encId(yName), _encId(xName)),
      _encArrow(_encId('Nat'), returnType),
    ),
  );

  final parts = _LexInnerParts(
    motive: innerMotive,
    accessorType: innerAccessorType,
    ihType: innerIhType,
    qName: qName,
    acc2Name: acc2Name,
    ih2Name: ih2Name,
  );

  final rewriter = _LexEncodingRewriter(
    funName: kind.name,
    firstParam: firstParam,
    secondParam: secondParam,
    firstIndex: _encId(xName),
    secondIndex: _encId(n2Name),
    outerIh: ihName,
    innerIh: null,
    innerParts: parts,
    instanceScope: instanceScope,
  );
  final outerBody = rewriter.rewrite(kind.body);

  // Check the required bindings only after the rewriter accepts an encoded
  // shape.
  const required = <String>[
    'Acc',
    'Nat',
    'ltRel',
    'natWf',
    'eqSelf',
    'Lt',
    'ltSucc',
    'ltTrans',
  ];
  for (final name in required) {
    if (topEnv.spanOf(name) == null) {
      throw DecreasesLibraryMissing(kind.name, name, kind.params[0].$2.span);
    }
  }

  var outerStep = outerBody;
  outerStep = _encLam(n2Name, _encId('Nat'), outerStep);
  outerStep = _encLam(ihName, outerIhType, outerStep);
  outerStep = _encLam(accName, outerAccessorType, outerStep);
  outerStep = _encLam(xName, _encId('Nat'), outerStep);

  final wrapper = _encApply(_encDot('Acc', 'rect'), [
    _encId('Nat'),
    _encId('ltRel'),
    outerMotive,
    _encId(firstParam),
    outerStep,
    _encApply(_encId('natWf'), [_encId(firstParam)]),
    _encId(secondParam),
  ]);

  return (
    kind: SFunKind(
      kind.name,
      kind.typeParams,
      kind.params,
      kind.returnType,
      wrapper,
      isOpaque: kind.isOpaque,
      paramSpans: kind.paramSpans,
      levelParams: kind.levelParams,
    ),
    obligations: const <_CallObligation>[],
    encoding: 'lexicographic-tuple',
    nestedMeasuredMatch: false,
  );
}

/// Whether the declaration's result type fits the `Type 0` motive of the
/// current `Acc.rect` eliminator.
///
/// `Prop`- and `SProp`-sorted results, like higher-universe results, do not
/// fit the current `Type 0` motive; the lexicographic encoders reject those
/// shapes so the caller can try the general typed encoder or report the
/// unsupported result sort.
bool _resultFitsType0AccRectMotive(TopEnv topEnv, SFunKind kind) {
  final metas = MetaContext();
  metas.levelParams = List<String>.unmodifiable(kind.levelParams);
  final decl = _buildMeasureScopeState(
    topEnv,
    metas,
    kind,
    includeValueParams: true,
  );
  try {
    final (_, rawResultSort) = _inferExpr(decl.state, kind.returnType);
    final resultSort = _forceMeasureValue(decl.state, rawResultSort);
    return resultSort is VType &&
        levelEq(normalizeLevel(resultSort.level), lZero);
  } on UnresolvedName catch (e) {
    if (e.name != kind.name) rethrow;
    return false;
  }
}

/// Elaborate a plain k-ary `Nat` lexicographic measure (`k >= 2`) into a
/// static nesting of `Acc.rect` recursors.
///
/// Level `j` recurses on the `j`-th measure component. Its motive takes
/// every value parameter except the fixed earlier components and the current
/// index, so calls that keep earlier components unchanged and decrease a
/// later component use that level's induction hypothesis. A call that
/// decreases component `j` passes the call's argument for `j`, an `ltSucc`
/// or `ltTrans` proof, and the call's values for the remaining parameters.
///
/// This path emits `encoding: "well-founded"` and leaves the old in-order
/// two-parameter `_encodeLexFun` path untouched for its existing shapes.
_EncodedFun _encodeGeneralLexFun(
  TopEnv topEnv,
  SFunKind kind, {
  TypedMeasure? typed,
  _InstanceMethodScope? instanceScope,
  SFunKind? recursionKind,
}) {
  final decreases = kind.decreases;
  if (decreases == null || decreases.length < 2 || kind.decreasingBy != null) {
    throw const _MeasureEncodingUnsupported(
      'the general lexicographic encoder supports a plain k-ary measure',
    );
  }
  final names = _plainMeasureNames(decreases);
  if (names == null) {
    throw const _MeasureEncodingUnsupported(
      'the general lexicographic encoder supports named parameters',
    );
  }
  if (names.toSet().length != names.length) {
    throw const _MeasureEncodingUnsupported(
      'the general lexicographic encoder needs distinct measure parameters',
    );
  }
  final paramTypes = {for (final p in kind.params) p.$1: p.$2};
  final componentLevel = {for (var j = 0; j < names.length; j++) names[j]: j};
  for (final name in names) {
    final type = paramTypes[name];
    if (type == null) {
      throw _MeasureEncodingUnsupported(
        'the lexicographic encoder could not find measure parameter `$name`',
      );
    }
    final typeKind = type.kind;
    if (typeKind is! SIdentKind || typeKind.name != 'Nat') {
      throw const _MeasureEncodingUnsupported(
        'the lexicographic encoder supports Nat measure parameters',
      );
    }
  }
  for (final p in kind.params) {
    final typeNames = _surfaceNames(p.$2);
    if (typeNames.any(paramTypes.containsKey)) {
      throw const _MeasureEncodingUnsupported(
        'the lexicographic encoder supports parameter types that do not '
        'mention value parameters',
      );
    }
  }
  final returnNames = _surfaceNames(kind.returnType);
  if (returnNames.any(paramTypes.containsKey) ||
      _hasRecursiveReference(kind.returnType, {kind.name})) {
    throw const _MeasureEncodingUnsupported(
      'the lexicographic encoder supports a return type that does not '
      'mention the value parameters',
    );
  }
  final resultFits =
      typed == null
          ? _resultFitsType0AccRectMotive(topEnv, kind)
          : typed.resultSort is VType &&
              levelEq(normalizeLevel((typed.resultSort as VType).level), lZero);
  if (!resultFits) {
    throw const _MeasureEncodingUnsupported(
      'the lexicographic encoder supports result types that fit the '
      'Type 0 Acc.rect motive',
    );
  }
  _checkMeasuredRecursion(recursionKind ?? kind, names);

  final k = names.length;
  final argParams = <List<(String, SExpr)>>[];
  final excluded = <String>{};
  for (var j = 0; j < k; j++) {
    excluded.add(names[j]);
    argParams.add([
      for (final p in kind.params)
        if (!excluded.contains(p.$1)) p,
    ]);
  }

  final used = <String>{
    ..._surfaceNames(kind.body),
    ...returnNames,
    for (final p in kind.params) ..._surfaceNames(p.$2),
    for (final p in kind.params) p.$1,
    for (final tp in kind.typeParams) tp.name,
    ...names,
  };
  if (typed != null) {
    used.addAll([
      for (final b in typed.declarationScope.binders)
        if (b.kind == MeasureBinderKind.localBinder) b.name,
    ]);
  }
  String fresh(String base) {
    final generated = _freshSurfaceName(base, used);
    used.add(generated);
    return generated;
  }

  final xNames = [for (var j = 0; j < k; j++) fresh('__wf_x')];
  final accNames = [for (var j = 0; j < k; j++) fresh('__wf_acc')];
  final ihNames = [for (var j = 0; j < k; j++) fresh('__wf_ih')];
  final qNames = [for (var j = 0; j < k; j++) fresh('__wf_q')];
  final accMotiveNames = [for (var j = 0; j < k; j++) fresh('__wf_v')];
  final yNames = [for (var j = 0; j < k; j++) fresh('__wf_y')];
  final argBinderNames = <Map<String, String>>[
    for (var j = 0; j < k; j++)
      {for (final p in argParams[j]) p.$1: fresh('__wf_${p.$1}')},
  ];

  final initialCurrent = <String, SExpr>{
    for (final p in kind.params)
      p.$1:
          componentLevel.containsKey(p.$1)
              ? _encId(xNames[componentLevel[p.$1]!])
              : _encId(argBinderNames[k - 1][p.$1]!),
  };
  final rewriter = _GeneralLexEncodingRewriter(
    kind: kind,
    componentNames: names,
    componentLevel: componentLevel,
    levelArgParamNames: [
      for (final params in argParams) [for (final p in params) p.$1],
    ],
    ihNames: ihNames,
    initialBound: {for (final tp in kind.typeParams) tp.name},
    instanceScope: instanceScope,
  );
  final rewrittenBody = rewriter.rewrite(kind.body, initialCurrent);

  const required = <String>[
    'Acc',
    'Nat',
    'ltRel',
    'natWf',
    'eqSelf',
    'Lt',
    'ltSucc',
    'ltTrans',
  ];
  for (final name in required) {
    if (topEnv.spanOf(name) == null) {
      throw DecreasesLibraryMissing(kind.name, name, kind.params[0].$2.span);
    }
  }

  SExpr piArgs(int level, SExpr result) {
    var term = result;
    final params = argParams[level];
    for (var i = params.length - 1; i >= 0; i--) {
      final p = params[i];
      term = _encPi(argBinderNames[level][p.$1]!, p.$2, term);
    }
    return term;
  }

  SExpr buildLevel(int level, SExpr index, List<SExpr> args) {
    final motive = _encLam(
      qNames[level],
      _encId('Nat'),
      _encLam(
        accMotiveNames[level],
        _encApply(_encId('Acc'), [
          _encId('Nat'),
          _encId('ltRel'),
          _encId(qNames[level]),
        ]),
        piArgs(level, kind.returnType),
      ),
    );
    final accessorType = _encPi(
      yNames[level],
      _encId('Nat'),
      _encArrow(
        _encLt(_encId(yNames[level]), _encId(xNames[level])),
        _encApply(_encId('Acc'), [
          _encId('Nat'),
          _encId('ltRel'),
          _encId(yNames[level]),
        ]),
      ),
    );
    final ihType = _encPi(
      yNames[level],
      _encId('Nat'),
      _encArrow(
        _encLt(_encId(yNames[level]), _encId(xNames[level])),
        piArgs(level, kind.returnType),
      ),
    );
    SExpr stepBody;
    if (level == k - 1) {
      stepBody = rewrittenBody;
    } else {
      final innerIndexName = argBinderNames[level][names[level + 1]]!;
      final innerIndex = _encId(innerIndexName);
      final innerArgs = [
        for (final p in argParams[level + 1])
          _encId(argBinderNames[level][p.$1]!),
      ];
      stepBody = buildLevel(level + 1, innerIndex, innerArgs);
    }
    var step = stepBody;
    for (var i = argParams[level].length - 1; i >= 0; i--) {
      final p = argParams[level][i];
      step = _encLam(argBinderNames[level][p.$1]!, p.$2, step);
    }
    step = _encLam(ihNames[level], ihType, step);
    step = _encLam(accNames[level], accessorType, step);
    step = _encLam(xNames[level], _encId('Nat'), step);
    return _encApply(_encDot('Acc', 'rect'), [
      _encId('Nat'),
      _encId('ltRel'),
      motive,
      index,
      step,
      _encApply(_encId('natWf'), [index]),
      ...args,
    ]);
  }

  final wrapper = buildLevel(0, _encId(names[0]), [
    for (final p in argParams[0]) _encId(p.$1),
  ]);

  return (
    kind: SFunKind(
      kind.name,
      kind.typeParams,
      kind.params,
      kind.returnType,
      wrapper,
      isOpaque: kind.isOpaque,
      paramSpans: kind.paramSpans,
      levelParams: kind.levelParams,
    ),
    obligations: const <_CallObligation>[],
    encoding: 'well-founded',
    nestedMeasuredMatch: false,
  );
}

// ---------------------------------------------------------------------------
// General typed well-founded encoder
// ---------------------------------------------------------------------------

/// One validated measure component prepared for the general encoder.
final class _WfComponent {
  final int index;
  final SExpr measureExpr;
  final SExpr carrier;
  final SExpr relation;
  final SExpr proof;
  final bool natDefault;
  final bool autoNat;

  const _WfComponent({
    required this.index,
    required this.measureExpr,
    required this.carrier,
    required this.relation,
    required this.proof,
    required this.natDefault,
    required this.autoNat,
  });
}

/// A fresh-name allocator for one general encoding.
/// One member of a measured mutual block, prepared for the shared encoder.
final class _MutualMemberEncoding {
  final SFunKind kind;
  final TypedMeasure typed;
  final _WfComponent component;
  final List<_WfComponent> components;
  final String tag;

  const _MutualMemberEncoding({
    required this.kind,
    required this.typed,
    required this.component,
    required this.components,
    required this.tag,
  });
}

final class _WfFresh {
  final Set<String> used;

  _WfFresh(Set<String> used) : used = {...used};

  String fresh(String base) {
    var name = base;
    while (used.contains(name)) {
      name = '${name}_';
    }
    used.add(name);
    return name;
  }
}

_WfDataInfo? _wfDataInfoFromType(SExpr type, TopEnv topEnv) {
  final (head, args) = _flattenApp(type);
  final headName = _flattenDottedIdent(head);
  if (headName == null) return null;
  final data = topEnv.lookupData(headName);
  if (data == null) return null;
  final expected = data.params.length + data.indices.length;
  if (args.length != expected) return null;
  final pc = data.params.length;
  return _WfDataInfo(
    dataName: headName,
    head: head,
    paramArgs: args.sublist(0, pc),
    indexArgs: args.sublist(pc),
    typeExpr: type,
  );
}

/// The data type of one local value in the general encoder.
final class _WfDataInfo {
  final String dataName;
  final SExpr head;
  final List<SExpr> paramArgs;
  final List<SExpr> indexArgs;
  final SExpr typeExpr;

  const _WfDataInfo({
    required this.dataName,
    required this.head,
    required this.paramArgs,
    required this.indexArgs,
    required this.typeExpr,
  });
}

/// One branch equality introduced by a lowered match or recursor arm.
final class _WfBranchEq {
  final String? paramName;
  final SExpr carrier;
  final SExpr fromExpr;
  final SExpr toExpr;
  final String eqBinder;

  const _WfBranchEq({
    required this.paramName,
    required this.carrier,
    required this.fromExpr,
    required this.toExpr,
    required this.eqBinder,
  });
}

/// The rewrite state for the general typed well-founded encoder.
final class _WfState {
  final Map<String, SExpr> current;
  final Map<String, SExpr> binderCurrent;
  final Map<String, List<String>> ancestors;
  final Map<String, String> binderRoot;
  final Set<String> localBound;
  final Set<String> shadowedParams;
  final Set<String> availableBinders;
  final Set<String> matched;
  final Map<String, _WfDataInfo> dataInfos;
  final List<_WfBranchEq> branchEqs;
  final bool eqBinderRefined;

  const _WfState({
    required this.current,
    required this.binderCurrent,
    required this.ancestors,
    required this.binderRoot,
    required this.localBound,
    required this.shadowedParams,
    required this.availableBinders,
    required this.matched,
    required this.dataInfos,
    required this.branchEqs,
    required this.eqBinderRefined,
  });

  _WfState copyWith({
    Map<String, SExpr>? current,
    Map<String, SExpr>? binderCurrent,
    Map<String, List<String>>? ancestors,
    Map<String, String>? binderRoot,
    Set<String>? localBound,
    Set<String>? shadowedParams,
    Set<String>? availableBinders,
    Set<String>? matched,
    Map<String, _WfDataInfo>? dataInfos,
    List<_WfBranchEq>? branchEqs,
    bool? eqBinderRefined,
  }) => _WfState(
    current: current ?? this.current,
    binderCurrent: binderCurrent ?? this.binderCurrent,
    ancestors: ancestors ?? this.ancestors,
    binderRoot: binderRoot ?? this.binderRoot,
    localBound: localBound ?? this.localBound,
    shadowedParams: shadowedParams ?? this.shadowedParams,
    availableBinders: availableBinders ?? this.availableBinders,
    matched: matched ?? this.matched,
    dataInfos: dataInfos ?? this.dataInfos,
    branchEqs: branchEqs ?? this.branchEqs,
    eqBinderRefined: eqBinderRefined ?? this.eqBinderRefined,
  );
}

/// Rewrites a body for the general typed well-founded encoder. Recursive
/// calls become induction-hypothesis applications carrying the first
/// differing component's relation proof and the lexical equality proofs for
/// every earlier component.
final class _GeneralWfEncodingRewriter {
  final TopEnv topEnv;
  final SFunKind kind;
  final List<_WfComponent> components;
  final List<String> paramNames;
  final List<SExpr> paramTypes;
  final List<String> ihNames;
  final List<String> eqNames;
  final List<String> xNames;
  final SExpr? proofBlock;
  final SByKind? proofByKind;
  final _WfFresh fresh;
  final Map<String, _MutualMemberEncoding>? mutualMembers;
  final List<SFunTypeParam> mutualTypeParams;
  final List<SExpr> mutualCurrentTypeArgs;
  final Set<DoxaSpan>? instanceSelfSpans;
  final String? instanceClassName;
  final Set<String> outerBinders;

  int _callSites = 0;
  final Map<int, _CallObligation> _callObligationsByIndex =
      <int, _CallObligation>{};
  final Set<String> usedNatLemmas = <String>{};

  /// One obligation per recursive call site, in source call-site order.
  List<_CallObligation> get callObligations {
    final indices = _callObligationsByIndex.keys.toList()..sort();
    return [for (final index in indices) _callObligationsByIndex[index]!];
  }

  /// Whether the single-component rewrite pushed the equality binders into
  /// match arms so arm contexts stay well-scoped.
  bool eqBindersInMatchArms = false;

  int get callSites => _callSites;

  _GeneralWfEncodingRewriter({
    required this.topEnv,
    required this.kind,
    required this.components,
    required this.paramNames,
    required this.paramTypes,
    required this.ihNames,
    required this.eqNames,
    required this.xNames,
    required this.proofBlock,
    required this.proofByKind,
    required this.fresh,
    this.mutualMembers,
    this.mutualTypeParams = const <SFunTypeParam>[],
    this.mutualCurrentTypeArgs = const <SExpr>[],
    this.instanceSelfSpans,
    this.instanceClassName,
    this.outerBinders = const <String>{},
  });

  SExpr _analysisExpr(SExpr expr) {
    final spans = instanceSelfSpans;
    if (spans == null) return expr;
    return _instanceAnalysisExpr(
      expr,
      methodName: kind.name,
      className: instanceClassName,
      selfSpans: spans,
    );
  }

  bool _hasAnalysisRecursiveReference(
    SExpr expr,
    Set<String> names,
    Set<String> bound,
  ) => _hasRecursiveReferenceAt(_analysisExpr(expr), names, bound);

  bool get _proofIsLabelled => proofByKind?.hasArmLabels ?? false;

  int? _armIndexForCall(int callIndex) {
    if (!_proofIsLabelled) return null;
    final labels = proofByKind!.armLabels!;
    for (var i = 0; i < labels.length; i++) {
      if (labels[i] == 'call_$callIndex') return i;
    }
    return null;
  }

  DoxaSpan _proofSpanForCall(int callIndex, DoxaSpan callSpan) {
    if (proofBlock == null) return callSpan;
    final armIndex = _armIndexForCall(callIndex);
    if (armIndex != null &&
        proofByKind?.armSpans != null &&
        armIndex < proofByKind!.armSpans!.length) {
      return proofByKind!.armSpans![armIndex];
    }
    return proofBlock!.span;
  }

  SExpr _proofExprForCall(int callIndex) {
    if (!_proofIsLabelled) return proofBlock!;
    final armIndex = _armIndexForCall(callIndex);
    if (armIndex == null) return proofBlock!;
    final byKind = proofByKind!;
    final armSpan =
        byKind.armSpans != null && armIndex < byKind.armSpans!.length
            ? byKind.armSpans![armIndex]
            : proofBlock!.span;
    return SExpr(SByKind([byKind.steps[armIndex]]), armSpan);
  }

  _WfState initial(_WfState state) => state;

  _WfState initialState() {
    final dataInfos = <String, _WfDataInfo>{};
    for (var i = 0; i < paramNames.length; i++) {
      final info = _wfDataInfoFromType(paramTypes[i], topEnv);
      if (info != null) dataInfos[paramNames[i]] = info;
    }
    return _WfState(
      current: {for (final name in paramNames) name: _encId(name)},
      binderCurrent: const <String, SExpr>{},
      ancestors: const <String, List<String>>{},
      binderRoot: const <String, String>{},
      localBound: {for (final tp in kind.typeParams) tp.name, ...outerBinders},
      shadowedParams: const <String>{},
      availableBinders: {
        for (final tp in kind.typeParams) tp.name,
        ...outerBinders,
        ...paramNames,
      },
      matched: const <String>{},
      dataInfos: dataInfos,
      branchEqs: const <_WfBranchEq>[],
      eqBinderRefined: false,
    );
  }

  SExpr rewrite(SExpr body) => _walk(body, initialState());

  /// Rewrite a single-component body, pushing the equality binder into
  /// parameter matches so the refined arm context does not give an outer
  /// context binder a type that mentions an arm binder.
  SExpr rewriteWithEqInMatchArms(SExpr body) {
    final result = _rewriteAtEqPosition(body, initialState(), top: true);
    eqBindersInMatchArms = !result.wrapEq;
    return result.term;
  }

  ({SExpr term, bool wrapEq}) _rewriteAtEqPosition(
    SExpr body,
    _WfState state, {
    bool top = false,
  }) {
    final k = body.kind;
    if (k is SMatchKind) {
      final match = k;
      String? rootParam;
      final sk = match.scrutinee.kind;
      if (sk is SIdentKind) {
        final name = sk.name;
        if (paramNames.contains(name) && !state.shadowedParams.contains(name)) {
          rootParam = name;
        } else if (state.binderRoot.containsKey(name) &&
            !state.shadowedParams.contains(name)) {
          rootParam = state.binderRoot[name];
        }
      }
      if (rootParam != null) {
        final name = (match.scrutinee.kind as SIdentKind).name;
        final directParam =
            paramNames.contains(name) && !state.shadowedParams.contains(name)
                ? name
                : null;
        if (_shouldLowerMatch(
          match.scrutinee,
          match.motive,
          match.cases,
          state,
          directParam: directParam,
          rootParam: rootParam,
        )) {
          return (
            term: _lowerMatch(
              match.scrutinee,
              match.cases,
              state,
              body.span,
              directParam: directParam ?? name,
              rootParam: rootParam,
              isDirect: directParam != null,
              includeStepEq: components.length == 1,
            ),
            wrapEq: false,
          );
        }
        return (
          term: _walkMatchAtEqPosition(
            match.scrutinee,
            match.motive,
            match.cases,
            state,
            body.span,
          ),
          wrapEq: false,
        );
      }
    }
    return (term: _walk(body, state), wrapEq: true);
  }

  SExpr _wrapEqLambdas(SExpr body, _WfState state) {
    var term = body;
    for (var l = components.length - 1; l >= 0; l--) {
      final comp = components[l];
      final currentSubst = <String, SExpr>{
        for (final p in paramNames) p: state.current[p]!,
      };
      final currentMeasure = _substSurfaceFree(comp.measureExpr, currentSubst);
      term = _encLam(
        eqNames[l],
        _encEqSurface(comp.carrier, currentMeasure, _encId(xNames[l])),
        term,
      );
    }
    return term;
  }

  _WfState _bindLegacyMatchBinders(
    _WfState state,
    _WfDataInfo? info,
    String ctorName,
    List<String> binders,
  ) {
    final data = info == null ? null : topEnv.lookupData(info.dataName);
    CtorDecl? ctor;
    if (data != null) {
      for (final c in data.ctors) {
        if (c.name == ctorName) {
          ctor = c;
          break;
        }
      }
    }
    var arm = state;
    for (var j = 0; j < binders.length; j++) {
      SExpr? argType;
      if (data != null &&
          ctor != null &&
          info != null &&
          j < ctor.args.length) {
        argType = _ctorArgTypeSurface(data, info, ctor, binders, j);
      }
      arm = _bindTypedLocal(arm, binders[j], argType);
    }
    return arm;
  }

  SExpr _walkMatchAtEqPosition(
    SExpr scrutinee,
    SExpr? motive,
    List<SMatchCaseArm> cases,
    _WfState state,
    DoxaSpan span,
  ) {
    final sk = scrutinee.kind;
    final name = (sk as SIdentKind).name;
    final directParam =
        paramNames.contains(name) && !state.shadowedParams.contains(name)
            ? name
            : null;
    final rootParam = directParam ?? state.binderRoot[name] ?? name;
    if (state.matched.contains(name)) {
      throw _MeasureEncodingUnsupported(
        'the general encoder cannot refine `$name` more than once',
      );
    }
    final newScrutinee =
        directParam != null ? state.current[directParam]! : scrutinee;
    if (directParam != null && !_sameSurfaceIdent(newScrutinee, directParam)) {
      throw _MeasureEncodingUnsupported(
        'the general encoder cannot rematch the already refined parameter '
        '`$directParam`',
      );
    }
    final newMotive = motive == null ? null : _walk(motive, state);
    final newCases = <SMatchCaseArm>[];
    for (final arm in cases) {
      switch (arm) {
        case SMatchCase(
          :final ctor,
          :final binders,
          :final body,
          span: final armSpan,
        ):
          if (binders.any((b) => b == '_')) {
            throw _MeasureEncodingUnsupported(
              'the general encoder cannot refine the `$ctor` arm of `$name` '
              'with an underscore binder',
            );
          }
          final form = _encApply(_encId(ctor), [
            for (final binder in binders) _encId(binder),
          ]);
          var armState = _bindLegacyMatchBinders(
            state,
            state.dataInfos[name],
            ctor,
            binders,
          );
          final refinedCurrent = <String, SExpr>{
            for (final entry in armState.current.entries)
              entry.key: _substSurfaceFree(entry.value, {name: form}),
          };
          final oldAncestors = state.ancestors[rootParam] ?? const <String>[];
          final newAncestors =
              directParam != null
                  ? [...binders]
                  : [...oldAncestors, ...binders];
          final newRoots = {...armState.binderRoot};
          for (final binder in binders) {
            newRoots[binder] = rootParam;
          }
          final refinedBinders = {...armState.binderCurrent};
          if (directParam == null) {
            refinedBinders[name] = form;
          }
          armState = armState.copyWith(
            current: refinedCurrent,
            binderCurrent: refinedBinders,
            ancestors: {...armState.ancestors, rootParam: newAncestors},
            binderRoot: newRoots,
            matched: {...armState.matched, name},
          );
          final rewritten = _rewriteAtEqPosition(body, armState);
          final armBody =
              rewritten.wrapEq
                  ? _wrapEqLambdas(rewritten.term, armState)
                  : rewritten.term;
          newCases.add(SMatchCase(ctor, binders, armBody, armSpan));
        case SWildcardCase():
          throw _MeasureEncodingUnsupported(
            'the general encoder does not support a wildcard arm on the '
            'matched parameter `$name`',
          );
      }
    }
    return SExpr(SMatchKind(newScrutinee, newMotive, newCases), span);
  }

  // ---------------------------------------------------------------------
  // Explicit inductive recursor lowering.
  // ---------------------------------------------------------------------

  SExpr _replaceSurfaceSubterm(SExpr expr, SExpr target, SExpr replacement) {
    if (_surfaceCanonical(expr) == _surfaceCanonical(target)) {
      return replacement;
    }
    final targetKind = target.kind;
    if (targetKind is SIdentKind) {
      return _substSurfaceFree(expr, {targetKind.name: replacement});
    }
    final k = expr.kind;
    switch (k) {
      case SLevelAppKind(target: final levelTarget, :final levels):
        return SExpr(
          SLevelAppKind(
            _replaceSurfaceSubterm(levelTarget, target, replacement),
            levels,
          ),
          expr.span,
        );
      case SDotKind(:final qualifier, :final name):
        return SExpr(
          SDotKind(
            _replaceSurfaceSubterm(qualifier, target, replacement),
            name,
          ),
          expr.span,
        );
      case SAppKind(:final fn, :final arg):
        return SExpr(
          SAppKind(
            _replaceSurfaceSubterm(fn, target, replacement),
            _replaceSurfaceSubterm(arg, target, replacement),
          ),
          expr.span,
        );
      case SEqKind(:final lhs, :final rhs):
        return SExpr(
          SEqKind(
            _replaceSurfaceSubterm(lhs, target, replacement),
            _replaceSurfaceSubterm(rhs, target, replacement),
          ),
          expr.span,
        );
      case SAppendKind(:final lhs, :final rhs):
        return SExpr(
          SAppendKind(
            _replaceSurfaceSubterm(lhs, target, replacement),
            _replaceSurfaceSubterm(rhs, target, replacement),
          ),
          expr.span,
        );
      case SLamKind(
        :final param,
        :final domain,
        :final body,
        :final icit,
        :final paramSpan,
      ):
        return SExpr(
          SLamKind(
            param,
            domain == null
                ? null
                : _replaceSurfaceSubterm(domain, target, replacement),
            _replaceSurfaceSubterm(body, target, replacement),
            icit: icit,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SPiKind(
        :final param,
        :final domain,
        :final codomain,
        :final icit,
        :final paramSpan,
      ):
        return SExpr(
          SPiKind(
            param,
            _replaceSurfaceSubterm(domain, target, replacement),
            _replaceSurfaceSubterm(codomain, target, replacement),
            icit: icit,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SLetKind(
        :final param,
        :final domain,
        :final bound,
        :final body,
        :final isRec,
        :final paramSpan,
      ):
        return SExpr(
          SLetKind(
            param,
            domain == null
                ? null
                : _replaceSurfaceSubterm(domain, target, replacement),
            _replaceSurfaceSubterm(bound, target, replacement),
            _replaceSurfaceSubterm(body, target, replacement),
            isRec: isRec,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        return SExpr(
          SMatchKind(
            _replaceSurfaceSubterm(scrutinee, target, replacement),
            motive == null
                ? null
                : _replaceSurfaceSubterm(motive, target, replacement),
            [
              for (final arm in cases)
                switch (arm) {
                  SMatchCase(
                    :final ctor,
                    :final binders,
                    :final body,
                    :final span,
                  ) =>
                    SMatchCase(
                      ctor,
                      binders,
                      _replaceSurfaceSubterm(body, target, replacement),
                      span,
                    ),
                  SWildcardCase(:final body, :final span) => SWildcardCase(
                    _replaceSurfaceSubterm(body, target, replacement),
                    span,
                  ),
                },
            ],
          ),
          expr.span,
        );
      case SQuotKind(:final carrier, :final relation):
        return SExpr(
          SQuotKind(
            _replaceSurfaceSubterm(carrier, target, replacement),
            _replaceSurfaceSubterm(relation, target, replacement),
          ),
          expr.span,
        );
      case SQuotMkKind(:final arg):
        return SExpr(
          SQuotMkKind(_replaceSurfaceSubterm(arg, target, replacement)),
          expr.span,
        );
      case SQuotLiftKind(:final fn, :final proof):
        return SExpr(
          SQuotLiftKind(
            _replaceSurfaceSubterm(fn, target, replacement),
            _replaceSurfaceSubterm(proof, target, replacement),
          ),
          expr.span,
        );
      case SQuotSoundKind(:final proof):
        return SExpr(
          SQuotSoundKind(_replaceSurfaceSubterm(proof, target, replacement)),
          expr.span,
        );
      case SQuotIndKind(:final proof):
        return SExpr(
          SQuotIndKind(_replaceSurfaceSubterm(proof, target, replacement)),
          expr.span,
        );
      case SCalcKind(:final steps):
        return SExpr(
          SCalcKind([
            for (final step in steps)
              SCalcStep(
                _replaceSurfaceSubterm(step.lhs, target, replacement),
                _replaceSurfaceSubterm(step.rhs, target, replacement),
                _replaceSurfaceSubterm(step.proof, target, replacement),
                step.span,
              ),
          ]),
          expr.span,
        );
      case SIntersectionKind(:final constraints):
        return SExpr(
          SIntersectionKind([
            for (final constraint in constraints)
              _replaceSurfaceSubterm(constraint, target, replacement),
          ]),
          expr.span,
        );
      case SIdentKind():
      case STypeKind():
      case SPropKind():
      case SSPropKind():
      case SCalcHoleKind():
      case SByKind():
        return expr;
    }
  }

  ({
    Map<String, SExpr> baseMap,
    List<
      ({
        _WfBranchEq eq,
        SExpr from,
        SExpr to,
        Map<String, SExpr> beforeMap,
        Map<String, SExpr> afterMap,
      })
    >
    steps,
  })
  _branchTransform(_WfState state) {
    final baseMap = <String, SExpr>{
      for (final entry in state.current.entries) entry.key: entry.value,
    };
    for (var i = state.branchEqs.length - 1; i >= 0; i--) {
      final eq = state.branchEqs[i];
      for (final key in baseMap.keys.toList()) {
        baseMap[key] = _replaceSurfaceSubterm(
          baseMap[key]!,
          eq.toExpr,
          eq.fromExpr,
        );
      }
    }
    final steps =
        <
          ({
            _WfBranchEq eq,
            SExpr from,
            SExpr to,
            Map<String, SExpr> beforeMap,
            Map<String, SExpr> afterMap,
          })
        >[];
    var current = <String, SExpr>{...baseMap};
    for (var i = 0; i < state.branchEqs.length; i++) {
      final eq = state.branchEqs[i];
      final from = eq.fromExpr;
      final to = eq.toExpr;
      if (_sameSurface(from, to)) continue;
      final next = <String, SExpr>{};
      var changed = false;
      for (final entry in current.entries) {
        final replaced = _replaceSurfaceSubterm(entry.value, from, to);
        next[entry.key] = replaced;
        if (!_sameSurface(replaced, entry.value)) changed = true;
      }
      if (!changed) continue;
      steps.add((
        eq: eq,
        from: from,
        to: to,
        beforeMap: {...current},
        afterMap: next,
      ));
      current = next;
    }
    return (baseMap: baseMap, steps: steps);
  }

  SExpr _transportEqualityAcrossBranchEqs(
    _WfComponent comp,
    SExpr eqProof,
    _WfState state,
  ) {
    if (state.branchEqs.isEmpty) return eqProof;
    final transform = _branchTransform(state);
    var result = eqProof;
    for (final step in transform.steps) {
      final eq = step.eq;
      final beforeMap = step.beforeMap;
      final afterMap = step.afterMap;
      final beforeMeasure = _substSurfaceFree(comp.measureExpr, beforeMap);
      final afterMeasure = _substSurfaceFree(comp.measureExpr, afterMap);
      if (_sameSurface(beforeMeasure, afterMeasure)) continue;
      SExpr measureWith(String zName) {
        final subst = <String, SExpr>{};
        for (final entry in beforeMap.entries) {
          subst[entry.key] = _replaceSurfaceSubterm(
            entry.value,
            step.from,
            _encId(zName),
          );
        }
        return _substSurfaceFree(comp.measureExpr, subst);
      }

      final aName = fresh.fresh('__wf_ee_a');
      final bName = fresh.fresh('__wf_ee_b');
      final eName = fresh.fresh('__wf_ee_e');
      final zName = fresh.fresh('__wf_ee_z');
      final hName = fresh.fresh('__wf_ee_h');
      final eqDomain = _encEqSurface(eq.carrier, _encId(aName), _encId(bName));
      final beforeEq = _encEqSurface(
        comp.carrier,
        measureWith(aName),
        _encId(xNames[comp.index]),
      );
      final afterEq = _encEqSurface(
        comp.carrier,
        measureWith(bName),
        _encId(xNames[comp.index]),
      );
      final motive = _encLam(
        aName,
        eq.carrier,
        _encLam(
          bName,
          eq.carrier,
          _encLam(eName, eqDomain, _encArrow(beforeEq, afterEq)),
        ),
      );
      final base = _encLam(
        zName,
        eq.carrier,
        _encLam(
          hName,
          _encEqSurface(
            comp.carrier,
            measureWith(zName),
            _encId(xNames[comp.index]),
          ),
          _encId(hName),
        ),
      );
      result = _encApply(_encDot('Eq', 'rec'), [
        eq.carrier,
        motive,
        step.from,
        step.to,
        base,
        _encId(eq.eqBinder),
        result,
      ]);
    }
    return result;
  }

  ({SExpr proof, Map<String, SExpr> baseMap}) _transportAcrossBranchEqs(
    _WfComponent comp,
    SExpr callMeasure,
    SExpr proof,
    _WfState state,
  ) {
    if (state.branchEqs.isEmpty) {
      return (proof: proof, baseMap: {...state.current});
    }
    final transform = _branchTransform(state);
    var result = proof;
    for (var i = transform.steps.length - 1; i >= 0; i--) {
      final step = transform.steps[i];
      final eq = step.eq;
      final beforeMap = step.beforeMap;
      final afterMap = step.afterMap;
      final beforeMeasure = _substSurfaceFree(comp.measureExpr, beforeMap);
      final afterMeasure = _substSurfaceFree(comp.measureExpr, afterMap);
      if (_sameSurface(beforeMeasure, afterMeasure)) continue;
      SExpr measureWith(String zName) {
        final subst = <String, SExpr>{};
        for (final entry in beforeMap.entries) {
          subst[entry.key] = _replaceSurfaceSubterm(
            entry.value,
            step.from,
            _encId(zName),
          );
        }
        return _substSurfaceFree(comp.measureExpr, subst);
      }

      final aName = fresh.fresh('__wf_be_a');
      final bName = fresh.fresh('__wf_be_b');
      final eName = fresh.fresh('__wf_be_e');
      final zName = fresh.fresh('__wf_be_z');
      final hName = fresh.fresh('__wf_be_h');
      final motive = _encLam(
        aName,
        eq.carrier,
        _encLam(
          bName,
          eq.carrier,
          _encLam(
            eName,
            _encEqSurface(eq.carrier, _encId(aName), _encId(bName)),
            _encArrow(
              _wfRelApply(comp, callMeasure, measureWith(bName)),
              _wfRelApply(comp, callMeasure, measureWith(aName)),
            ),
          ),
        ),
      );
      final base = _encLam(
        zName,
        eq.carrier,
        _encLam(
          hName,
          _wfRelApply(comp, callMeasure, measureWith(zName)),
          _encId(hName),
        ),
      );
      result = _encApply(_encDot('Eq', 'rec'), [
        eq.carrier,
        motive,
        step.from,
        step.to,
        base,
        _encId(eq.eqBinder),
        result,
      ]);
    }
    return (proof: result, baseMap: transform.baseMap);
  }

  bool _methodSelfCallUsesCtorBinder(
    SExpr expr,
    Set<String> ctorNames,
    Set<String> bound,
  ) {
    if (ctorNames.isEmpty) return false;
    expr = _analysisExpr(expr);
    switch (expr.kind) {
      case SIdentKind():
      case STypeKind():
      case SPropKind():
      case SSPropKind():
      case SCalcHoleKind():
        return false;
      case SLevelAppKind(:final target):
        return _methodSelfCallUsesCtorBinder(target, ctorNames, bound);
      case SDotKind(:final qualifier):
        return _methodSelfCallUsesCtorBinder(qualifier, ctorNames, bound);
      case SAppKind():
        final (head, args) = _flattenApp(expr);
        final headName = _plainIdentName(head);
        if (headName == kind.name && !bound.contains(headName)) {
          for (final arg in args) {
            if (_findFreeSurfaceReferenceAt(arg, ctorNames, bound) != null) {
              return true;
            }
          }
        }
        if (_methodSelfCallUsesCtorBinder(head, ctorNames, bound)) {
          return true;
        }
        for (final arg in args) {
          if (_methodSelfCallUsesCtorBinder(arg, ctorNames, bound)) {
            return true;
          }
        }
        return false;
      case SEqKind(:final lhs, :final rhs) ||
          SAppendKind(:final lhs, :final rhs):
        return _methodSelfCallUsesCtorBinder(lhs, ctorNames, bound) ||
            _methodSelfCallUsesCtorBinder(rhs, ctorNames, bound);
      case SLamKind(:final param, :final domain, :final body):
        return (domain != null &&
                _methodSelfCallUsesCtorBinder(domain, ctorNames, bound)) ||
            _methodSelfCallUsesCtorBinder(body, ctorNames, {...bound, param});
      case SPiKind(:final param, :final domain, :final codomain):
        return _methodSelfCallUsesCtorBinder(domain, ctorNames, bound) ||
            _methodSelfCallUsesCtorBinder(
              codomain,
              ctorNames,
              param == null ? bound : {...bound, param},
            );
      case SLetKind(
        :final param,
        :final domain,
        bound: final letBound,
        :final body,
        :final isRec,
      ):
        return (domain != null &&
                _methodSelfCallUsesCtorBinder(domain, ctorNames, bound)) ||
            _methodSelfCallUsesCtorBinder(
              letBound,
              ctorNames,
              isRec ? {...bound, param} : bound,
            ) ||
            _methodSelfCallUsesCtorBinder(body, ctorNames, {...bound, param});
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        if (_methodSelfCallUsesCtorBinder(scrutinee, ctorNames, bound)) {
          return true;
        }
        if (motive != null &&
            _methodSelfCallUsesCtorBinder(motive, ctorNames, bound)) {
          return true;
        }
        for (final arm in cases) {
          switch (arm) {
            case SMatchCase(:final binders, :final body):
              if (_methodSelfCallUsesCtorBinder(body, ctorNames, {
                ...bound,
                ...binders,
              })) {
                return true;
              }
            case SWildcardCase(:final body):
              if (_methodSelfCallUsesCtorBinder(body, ctorNames, bound)) {
                return true;
              }
          }
        }
        return false;
      case SQuotKind(:final carrier, :final relation):
        return _methodSelfCallUsesCtorBinder(carrier, ctorNames, bound) ||
            _methodSelfCallUsesCtorBinder(relation, ctorNames, bound);
      case SQuotMkKind(:final arg):
        return _methodSelfCallUsesCtorBinder(arg, ctorNames, bound);
      case SQuotLiftKind(:final fn, :final proof):
        return _methodSelfCallUsesCtorBinder(fn, ctorNames, bound) ||
            _methodSelfCallUsesCtorBinder(proof, ctorNames, bound);
      case SQuotSoundKind(:final proof):
        return _methodSelfCallUsesCtorBinder(proof, ctorNames, bound);
      case SQuotIndKind(:final proof):
        return _methodSelfCallUsesCtorBinder(proof, ctorNames, bound);
      case SCalcKind(:final steps):
        for (final step in steps) {
          if (_methodSelfCallUsesCtorBinder(step.lhs, ctorNames, bound) ||
              _methodSelfCallUsesCtorBinder(step.rhs, ctorNames, bound) ||
              _methodSelfCallUsesCtorBinder(step.proof, ctorNames, bound)) {
            return true;
          }
        }
        return false;
      case SIntersectionKind(:final constraints):
        return constraints.any(
          (constraint) =>
              _methodSelfCallUsesCtorBinder(constraint, ctorNames, bound),
        );
      case SByKind(:final steps):
        var found = false;
        _visitTacticExpressions(
          steps,
          shadowed: bound,
          onExpr: (e, scope) {
            if (!found && _methodSelfCallUsesCtorBinder(e, ctorNames, scope)) {
              found = true;
            }
          },
        );
        return found;
    }
  }

  SExpr _rewriteRecursorUnwrapped(
    SExpr head,
    DataDecl data,
    List<SExpr> args,
    _WfState state,
    DoxaSpan span,
  ) {
    final paramCount = data.params.length;
    final motiveIndex = paramCount;
    final indexStart = motiveIndex + 1;
    final indexCount = data.indices.length;
    final methodStart = indexStart + indexCount;
    final methodCount = data.ctors.length;
    final scrutineeIndex = methodStart + methodCount;
    final rewrittenParams = <SExpr>[
      for (var i = 0; i < paramCount; i++) _walk(args[i], state),
    ];
    final rewrittenIndices = <SExpr>[
      for (var k = 0; k < indexCount; k++) _walk(args[indexStart + k], state),
    ];
    final rewrittenMethods = <SExpr>[];
    for (var methodIdx = 0; methodIdx < methodCount; methodIdx++) {
      final ctorDecl = data.ctors[methodIdx];
      final source = args[methodStart + methodIdx];
      final ihCount =
          ctorDecl.args
              .where((arg) => _isRecursiveCtorArg(data.name, arg.type))
              .length;
      var current = source;
      final ctorLams = <SLamKind>[];
      final ctorNames = <String>[];
      for (var j = 0; j < ctorDecl.args.length; j++) {
        final k = current.kind;
        if (k is! SLamKind) break;
        ctorLams.add(k);
        ctorNames.add(k.param);
        current = k.body;
      }
      final ihLams = <SLamKind>[];
      final ihNames = <String>[];
      for (var j = 0; j < ihCount; j++) {
        final k = current.kind;
        if (k is! SLamKind) break;
        ihLams.add(k);
        ihNames.add(k.param);
        current = k.body;
      }
      var armState = state;
      for (var j = 0; j < ctorNames.length; j++) {
        final name = ctorNames[j];
        if (name == '_') continue;
        armState = _bindLocal(armState, name);
      }
      for (final name in ihNames) {
        if (name == '_') continue;
        armState = _bindLocal(armState, name);
      }
      var method = _walk(current, armState);
      for (var i = ihLams.length - 1; i >= 0; i--) {
        final lam = ihLams[i];
        method = SExpr(
          SLamKind(
            lam.param,
            lam.domain,
            method,
            icit: lam.icit,
            paramSpan: lam.paramSpan,
          ),
          DoxaSpan.synthetic,
        );
      }
      for (var i = ctorLams.length - 1; i >= 0; i--) {
        final lam = ctorLams[i];
        method = SExpr(
          SLamKind(
            lam.param,
            lam.domain,
            method,
            icit: lam.icit,
            paramSpan: lam.paramSpan,
          ),
          DoxaSpan.synthetic,
        );
      }
      rewrittenMethods.add(method);
    }
    final rewrittenScrutinee = _walk(args[scrutineeIndex], state);
    final extraArgs = [
      for (var i = scrutineeIndex + 1; i < args.length; i++)
        _walk(args[i], state),
    ];
    final result = _encApply(_walk(head, state), [
      ...rewrittenParams,
      args[motiveIndex],
      ...rewrittenIndices,
      ...rewrittenMethods,
      rewrittenScrutinee,
      ...extraArgs,
    ]);
    return result;
  }

  SExpr _rewriteRecursorApp(
    SExpr head,
    String flatHead,
    DataDecl data,
    List<SExpr> args,
    _WfState state,
    DoxaSpan span,
  ) {
    final dot = flatHead.lastIndexOf('.');
    if (dot <= 0) {
      throw const _MeasureEncodingUnsupported(
        'the general encoder could not read the recursor data type',
      );
    }
    final paramCount = data.params.length;
    final motiveIndex = paramCount;
    final indexStart = motiveIndex + 1;
    final indexCount = data.indices.length;
    final methodStart = indexStart + indexCount;
    final methodCount = data.ctors.length;
    final scrutineeIndex = methodStart + methodCount;
    final required = scrutineeIndex + 1;
    if (args.length < required) {
      throw const _MeasureEncodingUnsupported(
        'the explicit recursor application is under-applied',
      );
    }
    final motiveExpr = args[motiveIndex];
    if (_hasAnalysisRecursiveReference(motiveExpr, {
      kind.name,
    }, state.localBound)) {
      throw const _MeasureEncodingUnsupported(
        'a recursive call in a recursor motive is not supported',
      );
    }
    final scrutineeArg = args[scrutineeIndex];
    String? scrutineeName;
    String? directParam;
    String? rootParam;
    final sk = scrutineeArg.kind;
    if (sk is SIdentKind) {
      final name = sk.name;
      if (paramNames.contains(name) && !state.shadowedParams.contains(name)) {
        scrutineeName = name;
        directParam = name;
        rootParam = name;
      } else if (state.binderRoot.containsKey(name) &&
          !state.shadowedParams.contains(name)) {
        scrutineeName = name;
        rootParam = state.binderRoot[name];
        directParam = null;
      }
    }
    final info = scrutineeName == null ? null : state.dataInfos[scrutineeName];
    if (scrutineeName == null ||
        info == null ||
        rootParam == null ||
        info.dataName != data.name) {
      // No measured source: keep the ordinary recursor application but
      // still walk every argument.
      return _encApply(_walk(head, state), [
        for (var i = 0; i < args.length; i++)
          if (i == motiveIndex) args[i] else _walk(args[i], state),
      ]);
    }
    final oldScrutinee = _walk(scrutineeArg, state);
    if (!_sameSurfaceIdent(oldScrutinee, scrutineeName)) {
      throw _MeasureEncodingUnsupported(
        'the general encoder cannot lower a recursor application on the '
        'already refined parameter `$scrutineeName`',
      );
    }
    final indexed = data.indices.isNotEmpty;
    // If any recursor method references its own induction-hypothesis binder,
    // the equality-carrying motive would change the hypothesis type. Keep
    // the original recursor and walk it with the original hypothesis types
    // so calls through the hypothesis become named obligations.
    var anyMethodUsesIh = false;
    var anyMethodSelfCallOnCtorBinder = false;
    for (var methodIdx = 0; methodIdx < methodCount; methodIdx++) {
      final ctorDecl = data.ctors[methodIdx];
      final ihCount =
          ctorDecl.args
              .where((arg) => _isRecursiveCtorArg(data.name, arg.type))
              .length;
      var cur = args[methodStart + methodIdx];
      final ctorBinderNames = <String>{};
      for (var j = 0; j < ctorDecl.args.length; j++) {
        final k = cur.kind;
        if (k is! SLamKind) break;
        if (k.param != '_') ctorBinderNames.add(k.param);
        cur = k.body;
      }
      final ihNames = <String>{};
      for (var j = 0; j < ihCount; j++) {
        final k = cur.kind;
        if (k is! SLamKind) break;
        if (k.param != '_') ihNames.add(k.param);
        cur = k.body;
      }
      if (ihNames.isNotEmpty &&
          _findFreeSurfaceReference(cur, ihNames) != null) {
        anyMethodUsesIh = true;
      }
      if (_methodSelfCallUsesCtorBinder(
        cur,
        ctorBinderNames,
        state.localBound,
      )) {
        anyMethodSelfCallOnCtorBinder = true;
      }
    }
    if (anyMethodUsesIh && anyMethodSelfCallOnCtorBinder) {
      throw const _MeasureEncodingUnsupported(
        'a recursor method that uses its induction hypothesis together with '
        'a recursive call on a constructor binder cannot be preserved '
        'without changing the induction-hypothesis type',
      );
    }
    if (anyMethodUsesIh) {
      return _rewriteRecursorUnwrapped(head, data, args, state, span);
    }
    // Walk parameters and indices in source order before method bodies.
    final rewrittenParams = <SExpr>[
      for (var i = 0; i < paramCount; i++) _walk(args[i], state),
    ];
    final rewrittenIndices = <SExpr>[
      for (var k = 0; k < indexCount; k++) _walk(args[indexStart + k], state),
    ];
    final indexBinders = [
      for (var k = 0; k < indexCount; k++) fresh.fresh('__wf_i'),
    ];
    final valueBinder = fresh.fresh('__wf_k');
    final valueParamArgs = _dataParamArgsCurrent(info, state);
    final valueDomain = _encApply(info.head, [
      ...valueParamArgs,
      for (final i in indexBinders) _encId(i),
    ]);
    final indexActuals =
        indexed ? <SExpr>[...rewrittenIndices] : const <SExpr>[];
    final eqDomains = <SExpr>[];
    if (indexed) {
      for (var k = 0; k < indexCount; k++) {
        final idxType = _dataIndexTypeSurface(data, info, indexBinders, k);
        if (idxType == null) {
          throw const _MeasureEncodingUnsupported(
            'the general encoder could not read the data index type',
          );
        }
        eqDomains.add(
          _encEqSurface(idxType, indexActuals[k], _encId(indexBinders[k])),
        );
      }
    } else {
      eqDomains.add(
        _encEqSurface(info.typeExpr, oldScrutinee, _encId(valueBinder)),
      );
    }
    SExpr applyOriginalMotive(List<SExpr> argsList) =>
        _encApply(motiveExpr, argsList);
    var motiveBody = applyOriginalMotive([
      for (final i in indexBinders) _encId(i),
      _encId(valueBinder),
    ]);
    for (var i = eqDomains.length - 1; i >= 0; i--) {
      motiveBody = _encArrow(eqDomains[i], motiveBody);
    }
    var newMotive = _encLam(valueBinder, valueDomain, motiveBody);
    for (var k = indexBinders.length - 1; k >= 0; k--) {
      final idxType = _dataIndexTypeSurface(data, info, indexBinders, k);
      if (idxType == null) {
        throw const _MeasureEncodingUnsupported(
          'the general encoder could not read the data index type',
        );
      }
      newMotive = _encLam(indexBinders[k], idxType, newMotive);
    }
    final rewrittenMethods = <SExpr>[];
    for (var methodIdx = 0; methodIdx < methodCount; methodIdx++) {
      final ctorDecl = data.ctors[methodIdx];
      final source = args[methodStart + methodIdx];
      final ctorLamCount = ctorDecl.args.length;
      final ihCount =
          ctorDecl.args
              .where((arg) => _isRecursiveCtorArg(data.name, arg.type))
              .length;
      // Consume exactly the constructor-argument and IH lambdas.
      var current = source;
      final ctorLams = <SLamKind>[];
      final ctorNames = <String>[];
      for (var j = 0; j < ctorLamCount; j++) {
        final k = current.kind;
        if (k is! SLamKind) {
          throw const _MeasureEncodingUnsupported(
            'the general encoder needs a lambda for every recursor method '
            'constructor argument',
          );
        }
        ctorLams.add(k);
        final name =
            k.param == '_' ? fresh.fresh('__wf_${ctorDecl.name}_$j') : k.param;
        ctorNames.add(name);
        current = k.body;
      }
      final ihLams = <SLamKind>[];
      final ihNames = <String>[];
      for (var j = 0; j < ihCount; j++) {
        final k = current.kind;
        if (k is! SLamKind) break;
        ihLams.add(k);
        final name = k.param == '_' ? fresh.fresh('__wf_ih_$j') : k.param;
        ihNames.add(name);
        current = k.body;
      }
      SExpr ihDomainFor(int ihIdx) {
        final recursivePositions = <int>[
          for (var j = 0; j < ctorDecl.args.length; j++)
            if (_isRecursiveCtorArg(data.name, ctorDecl.args[j].type)) j,
        ];
        if (ihIdx >= recursivePositions.length) {
          return const SExpr(STypeKind(null), DoxaSpan.synthetic);
        }
        final pos = recursivePositions[ihIdx];
        final argType = _ctorArgTypeSurface(
          data,
          info,
          ctorDecl,
          ctorNames,
          pos,
        );
        final ctorArgName = ctorNames[pos];
        if (indexed) {
          final argInfo =
              argType == null ? null : _wfDataInfoFromType(argType, topEnv);
          if (argInfo != null && argInfo.dataName == data.name) {
            return _encApply(newMotive, [
              ...argInfo.indexArgs,
              _encId(ctorArgName),
            ]);
          }
        } else {
          return _encApply(newMotive, [_encId(ctorArgName)]);
        }
        throw const _MeasureEncodingUnsupported(
          'the general encoder cannot compute the induction-hypothesis type '
          'for this recursive recursor argument',
        );
      }

      final armEqNames = <String>[];
      final armEqTypes = <SExpr>[];
      if (indexed) {
        for (var k = 0; k < indexCount; k++) {
          final eqName = '__index_eq_${scrutineeName}_${ctorDecl.name}_$k';
          final uniqueEq =
              fresh.used.contains(eqName) || state.localBound.contains(eqName)
                  ? fresh.fresh(eqName)
                  : eqName;
          final idxType = _dataIndexTypeSurface(data, info, indexBinders, k);
          final refinedIndex = _ctorResultIndexSurface(
            data,
            info,
            ctorDecl,
            ctorNames,
            k,
          );
          if (idxType == null || refinedIndex == null) {
            throw const _MeasureEncodingUnsupported(
              'the general encoder could not read the constructor result '
              'index',
            );
          }
          armEqNames.add(uniqueEq);
          armEqTypes.add(_encEqSurface(idxType, indexActuals[k], refinedIndex));
        }
      } else {
        final eqName =
            fresh.used.contains('__wf_h') || state.localBound.contains('__wf_h')
                ? fresh.fresh('__wf_h')
                : '__wf_h';
        armEqNames.add(eqName);
        armEqTypes.add(
          _encEqSurface(
            info.typeExpr,
            oldScrutinee,
            _encCtorForm(ctorDecl.name, ctorNames),
          ),
        );
      }
      var armState = _refineArmState(
        state,
        scrutineeName: scrutineeName,
        rootParam: rootParam,
        directParam: directParam != null,
        ctorName: ctorDecl.name,
        binders: ctorNames,
        data: data,
        info: info,
        ctor: ctorDecl,
        eqBinders: armEqNames,
        indexed: indexed,
        indexBinders: indexBinders,
        armSpan: span,
        addValueEquality: !indexed,
        explicitValueEqBinder: indexed ? null : armEqNames.first,
      );
      for (final ihName in ihNames) {
        armState = _bindLocal(armState, ihName);
      }
      final bodyRewritten = _walk(current, armState);
      var method = _wrapArmEqs(bodyRewritten, armEqNames, armEqTypes);
      for (var i = ihLams.length - 1; i >= 0; i--) {
        final lam = ihLams[i];
        method = SExpr(
          SLamKind(
            ihNames[i],
            ihDomainFor(i),
            method,
            icit: lam.icit,
            paramSpan: lam.paramSpan,
          ),
          DoxaSpan.synthetic,
        );
      }
      for (var i = ctorLams.length - 1; i >= 0; i--) {
        final lam = ctorLams[i];
        final argType = _ctorArgTypeSurface(data, info, ctorDecl, ctorNames, i);
        final domain = lam.domain == null ? argType : _walk(lam.domain!, state);
        method = SExpr(
          SLamKind(
            ctorNames[i],
            domain,
            method,
            icit: lam.icit,
            paramSpan: lam.paramSpan,
          ),
          DoxaSpan.synthetic,
        );
      }
      rewrittenMethods.add(method);
    }
    final rewrittenScrutinee = _walk(scrutineeArg, state);
    final extraArgs = [
      for (var i = scrutineeIndex + 1; i < args.length; i++)
        _walk(args[i], state),
    ];
    final baseArgs = <SExpr>[
      ...rewrittenParams,
      newMotive,
      ...rewrittenIndices,
      ...rewrittenMethods,
      rewrittenScrutinee,
    ];
    var result = _encApply(_walk(head, state), baseArgs);
    if (indexed) {
      for (final actual in indexActuals) {
        result = _encApply(result, [
          _encApply(_encId('refl'), [actual]),
        ]);
      }
    } else {
      result = _encApply(result, [
        _encApply(_encId('refl'), [rewrittenScrutinee]),
      ]);
    }
    for (final extra in extraArgs) {
      result = _encApply(result, [extra]);
    }
    return result;
  }

  _WfState _bindLocal(_WfState state, String name) {
    if (name == '_') return state;
    final ancestors = <String, List<String>>{
      for (final entry in state.ancestors.entries)
        entry.key: [
          for (final b in entry.value)
            if (b != name) b,
        ],
    };
    final binderRoot = {...state.binderRoot}..remove(name);
    final binderCurrent = {...state.binderCurrent}..remove(name);
    final dataInfos = {...state.dataInfos}..remove(name);
    final shadowedParams =
        paramNames.contains(name)
            ? {...state.shadowedParams, name}
            : state.shadowedParams;
    return state.copyWith(
      ancestors: ancestors,
      binderCurrent: binderCurrent,
      binderRoot: binderRoot,
      localBound: {...state.localBound, name},
      shadowedParams: shadowedParams,
      availableBinders: {...state.availableBinders, name},
      dataInfos: dataInfos,
    );
  }

  // ---------------------------------------------------------------------
  // Data-type helpers for match and recursor lowering.
  // ---------------------------------------------------------------------

  _WfState _bindTypedLocal(_WfState state, String name, SExpr? typeExpr) {
    if (name == '_') return state;
    final next = _bindLocal(state, name);
    if (typeExpr == null) return next;
    final info = _wfDataInfoFromType(typeExpr, topEnv);
    if (info == null) return next;
    return next.copyWith(dataInfos: {...next.dataInfos, name: info});
  }

  SExpr _currentReturnType(_WfState state) {
    var changed = false;
    final subst = <String, SExpr>{};
    for (final p in paramNames) {
      final cur = state.current[p] ?? _encId(p);
      if (!_sameSurfaceIdent(cur, p)) {
        subst[p] = cur;
        changed = true;
      }
    }
    if (!changed) return kind.returnType;
    return _substSurfaceFree(kind.returnType, subst);
  }

  List<String> _dataOuterParamNames(DataDecl data, _WfDataInfo info) {
    final names = <String>[];
    for (var i = 0; i < data.params.length; i++) {
      final arg = i < info.paramArgs.length ? info.paramArgs[i] : null;
      if (arg != null && arg.kind is SIdentKind) {
        names.add((arg.kind as SIdentKind).name);
      } else {
        names.add(data.params[i].name ?? '__wf_dp$i');
      }
    }
    return names;
  }

  List<String> _dataLevelNames(DataDecl data) =>
      data.levelParams.isNotEmpty ? data.levelParams : kind.levelParams;

  SExpr? _surfaceTerm(
    Term term,
    List<String> outerNames,
    List<String> levelParams,
  ) {
    final converted = _carrierSurfaceOrError(term, outerNames, levelParams);
    return converted.expr;
  }

  SExpr? _dataIndexTypeSurface(
    DataDecl data,
    _WfDataInfo info,
    List<String> indexBinders,
    int k,
  ) {
    final names = [
      ..._dataOuterParamNames(data, info),
      ...indexBinders.take(k),
    ];
    return _surfaceTerm(data.indices[k].type, names, _dataLevelNames(data));
  }

  SExpr? _ctorArgTypeSurface(
    DataDecl data,
    _WfDataInfo info,
    CtorDecl ctor,
    List<String> ctorBinders,
    int j,
  ) {
    final names = [..._dataOuterParamNames(data, info), ...ctorBinders.take(j)];
    return _surfaceTerm(ctor.args[j].type, names, _dataLevelNames(data));
  }

  SExpr? _ctorResultIndexSurface(
    DataDecl data,
    _WfDataInfo info,
    CtorDecl ctor,
    List<String> ctorBinders,
    int k,
  ) {
    final names = [..._dataOuterParamNames(data, info), ...ctorBinders];
    return _surfaceTerm(ctor.resultIndices[k], names, _dataLevelNames(data));
  }

  List<SExpr> _dataParamArgsCurrent(_WfDataInfo info, _WfState state) {
    final subst = <String, SExpr>{
      for (final p in paramNames) p: state.current[p] ?? _encId(p),
    };
    return [for (final arg in info.paramArgs) _substSurfaceFree(arg, subst)];
  }

  SExpr _substituteIndexActual(SExpr expr, SExpr actual, String freshName) {
    final actualKind = actual.kind;
    if (actualKind is SIdentKind) {
      return _substSurfaceFree(expr, {actualKind.name: _encId(freshName)});
    }
    throw _MeasureEncodingUnsupported(
      'the general encoder supports a simple parameter as an indexed match '
      'index, not `${_measureText(actual)}`',
    );
  }

  bool _shouldLowerMatch(
    SExpr scrutinee,
    SExpr? motive,
    List<SMatchCaseArm> cases,
    _WfState state, {
    required String? directParam,
    required String? rootParam,
  }) {
    if (motive != null) return false;
    if (directParam == null && rootParam == null) return false;
    final sk = scrutinee.kind;
    if (sk is! SIdentKind) return false;
    final info = state.dataInfos[sk.name];
    if (info == null) return false;
    final data = topEnv.lookupData(info.dataName);
    if (data == null) return false;
    if (data.indices.isNotEmpty) return true;
    final hasWildcard = cases.any((arm) => arm is SWildcardCase);
    if (hasWildcard) return directParam != null;
    if (directParam == null) return true;
    return state.branchEqs.isNotEmpty || state.eqBinderRefined;
  }

  SExpr _encCtorForm(String ctor, List<String> binders) =>
      _encApply(_encId(ctor), [for (final binder in binders) _encId(binder)]);

  _WfState _refineArmState(
    _WfState state, {
    required String scrutineeName,
    required String rootParam,
    required bool directParam,
    required String ctorName,
    required List<String> binders,
    required DataDecl data,
    required _WfDataInfo info,
    required CtorDecl ctor,
    required List<String> eqBinders,
    required bool indexed,
    required List<String> indexBinders,
    required DoxaSpan armSpan,
    bool addValueEquality = true,
    String? explicitValueEqBinder,
  }) {
    var armState = state;
    final ctorForm = _encCtorForm(ctorName, binders);
    final ctorBinders = <String>[...binders];
    for (var j = 0; j < ctor.args.length && j < ctorBinders.length; j++) {
      final name = ctorBinders[j];
      final argType = _ctorArgTypeSurface(data, info, ctor, ctorBinders, j);
      armState = _bindTypedLocal(armState, name, argType);
    }
    final oldAncestors = state.ancestors[rootParam] ?? const <String>[];
    final newAncestors =
        directParam
            ? <String>[...binders.where((b) => b != '_')]
            : <String>[...oldAncestors, ...binders.where((b) => b != '_')];
    final newRoots = {...armState.binderRoot};
    for (final binder in binders) {
      if (binder != '_') newRoots[binder] = rootParam;
    }
    final passedAncestors = <String, List<String>>{...armState.ancestors};
    var refinedCurrent = <String, SExpr>{
      for (final entry in armState.current.entries)
        entry.key: _substSurfaceFree(entry.value, {scrutineeName: ctorForm}),
    };
    final refinedBinders = {...armState.binderCurrent};
    if (!directParam) refinedBinders[scrutineeName] = ctorForm;
    final branchEqs = [...armState.branchEqs];
    // Index refinement: simple index parameter names are replaced by the
    // constructor result index, with the arm equality binder recorded for
    // proof transport.
    if (indexed) {
      for (var k = 0; k < data.indices.length; k++) {
        final actual =
            k < info.indexArgs.length
                ? _substSurfaceFree(info.indexArgs[k], {
                  for (final p in paramNames) p: state.current[p] ?? _encId(p),
                })
                : info.indexArgs.last;
        final refinedIndex = _ctorResultIndexSurface(
          data,
          info,
          ctor,
          ctorBinders,
          k,
        );
        if (refinedIndex == null) {
          throw const _MeasureEncodingUnsupported(
            'the general encoder could not read the constructor result '
            'index',
          );
        }
        final defaultEqName = '__index_eq_${scrutineeName}_${ctor.name}_$k';
        final eqName =
            k < eqBinders.length
                ? eqBinders[k]
                : fresh.used.contains(defaultEqName) ||
                    state.localBound.contains(defaultEqName)
                ? fresh.fresh(defaultEqName)
                : defaultEqName;
        final idxType = _dataIndexTypeSurface(data, info, indexBinders, k);
        if (idxType == null) {
          throw const _MeasureEncodingUnsupported(
            'the general encoder could not read the data index type',
          );
        }
        final actualKind = actual.kind;
        refinedCurrent = {
          for (final entry in refinedCurrent.entries)
            entry.key: _replaceSurfaceSubterm(
              entry.value,
              actual,
              refinedIndex,
            ),
        };
        branchEqs.add(
          _WfBranchEq(
            paramName:
                actualKind is SIdentKind &&
                        !state.shadowedParams.contains(actualKind.name)
                    ? actualKind.name
                    : null,
            carrier: idxType,
            fromExpr: actual,
            toExpr: refinedIndex,
            eqBinder: eqName,
          ),
        );
        final subTermBinders = [
          for (final b in binders)
            if (b != '_' && _surfaceNames(refinedIndex).contains(b)) b,
        ];
        if (subTermBinders.isNotEmpty) {
          for (final p in paramNames) {
            final cur = state.current[p];
            if (cur != null && _sameSurface(cur, actual)) {
              passedAncestors[p] = [
                ...(passedAncestors[p] ?? const <String>[]),
                ...subTermBinders,
              ];
            }
          }
        }
        armState = armState.copyWith(
          localBound: {...armState.localBound, eqName},
          availableBinders: {...armState.availableBinders, eqName},
        );
      }
    } else if (addValueEquality) {
      final eqName =
          explicitValueEqBinder ??
          (eqBinders.isNotEmpty
              ? eqBinders.first
              : fresh.used.contains('__wf_h')
              ? fresh.fresh('__wf_h')
              : '__wf_h');
      final carrier = info.typeExpr;
      final before =
          directParam
              ? (state.current[scrutineeName] ?? _encId(scrutineeName))
              : _encId(scrutineeName);
      branchEqs.add(
        _WfBranchEq(
          paramName: scrutineeName,
          carrier: carrier,
          fromExpr: before,
          toExpr: ctorForm,
          eqBinder: eqName,
        ),
      );
      armState = armState.copyWith(
        localBound: {...armState.localBound, eqName},
        availableBinders: {...armState.availableBinders, eqName},
      );
    }
    armState = armState.copyWith(
      current: refinedCurrent,
      binderCurrent: refinedBinders,
      ancestors: {...passedAncestors, rootParam: newAncestors},
      binderRoot: newRoots,
      matched: {...armState.matched, scrutineeName},
      branchEqs: branchEqs,
    );
    return armState;
  }

  SExpr _wrapArmEqs(SExpr body, List<String> eqNames, List<SExpr> eqTypes) {
    var term = body;
    for (var i = eqNames.length - 1; i >= 0; i--) {
      term = _encLam(eqNames[i], eqTypes[i], term);
    }
    return term;
  }

  SExpr _lowerMatch(
    SExpr scrutinee,
    List<SMatchCaseArm> cases,
    _WfState state,
    DoxaSpan span, {
    required String directParam,
    required String rootParam,
    required bool isDirect,
    bool includeStepEq = false,
  }) {
    final name = directParam;
    final info = state.dataInfos[name];
    if (info == null) {
      throw const _MeasureEncodingUnsupported(
        'the general encoder needs the matched value data type',
      );
    }
    final data = topEnv.lookupData(info.dataName);
    if (data == null) {
      throw const _MeasureEncodingUnsupported(
        'the general encoder could not resolve the matched data type',
      );
    }
    final oldScrutinee =
        isDirect ? (state.current[name] ?? _encId(name)) : scrutinee;
    if (isDirect && !_sameSurfaceIdent(oldScrutinee, name)) {
      throw _MeasureEncodingUnsupported(
        'the general encoder cannot rematch the already refined parameter '
        '`$name`',
      );
    }
    final indexed = data.indices.isNotEmpty;
    // Expand a wildcard arm from the data declaration's constructor set.
    final seenCtors = <String>{};
    final explicitArms = <SMatchCase>[];
    SWildcardCase? wildcard;
    for (final arm in cases) {
      switch (arm) {
        case SMatchCase():
          seenCtors.add(arm.ctor);
          explicitArms.add(arm);
        case SWildcardCase():
          if (wildcard != null) {
            throw const _MeasureEncodingUnsupported(
              'the general encoder supports one wildcard match arm',
            );
          }
          wildcard = arm;
      }
    }
    final expanded =
        <({String ctor, List<String> binders, SExpr body, DoxaSpan span})>[];
    for (final arm in cases) {
      switch (arm) {
        case SMatchCase(:final ctor, :final binders, :final body, :final span):
          final ctorDecl = data.ctors.firstWhere(
            (c) => c.name == ctor,
            orElse:
                () =>
                    throw _MeasureEncodingUnsupported(
                      'unknown constructor `$ctor` in match on `${data.name}`',
                    ),
          );
          expanded.add((ctor: ctor, binders: binders, body: body, span: span));
          // Keep ctorDecl referenced for the arity check below.
          if (binders.length != ctorDecl.args.length) {
            throw _MeasureEncodingUnsupported(
              'the general encoder needs ${ctorDecl.args.length} binder(s) '
              'for `$ctor`',
            );
          }
        case SWildcardCase(:final body, :final span):
          for (final ctorDecl in data.ctors) {
            if (seenCtors.contains(ctorDecl.name)) continue;
            expanded.add((
              ctor: ctorDecl.name,
              binders: List<String>.filled(ctorDecl.args.length, '_'),
              body: body,
              span: span,
            ));
          }
      }
    }
    // Fresh index binders and value binder for the equality-carrying motive.
    final indexBinders = [
      for (var k = 0; k < data.indices.length; k++) fresh.fresh('__wf_i'),
    ];
    final valueBinder = fresh.fresh('__wf_k');
    final valueParamArgs = _dataParamArgsCurrent(info, state);
    final valueDomain = _encApply(info.head, [
      ...valueParamArgs,
      for (final i in indexBinders) _encId(i),
    ]);
    // Expected result type before lowering, in the current refined state.
    var bodyType = _currentReturnType(state);
    final indexActuals = <SExpr>[];
    for (var k = 0; k < data.indices.length; k++) {
      final actual =
          k < info.indexArgs.length
              ? _substSurfaceFree(info.indexArgs[k], {
                for (final p in paramNames) p: state.current[p] ?? _encId(p),
              })
              : const SExpr(SIdentKind('_'), DoxaSpan.synthetic);
      indexActuals.add(actual);
      bodyType = _substituteIndexActual(bodyType, actual, indexBinders[k]);
    }
    bodyType = _substSurfaceFree(bodyType, {name: _encId(valueBinder)});
    // Build the equality arrows appended to the value binder.
    final eqDomains = <SExpr>[];
    final eqShapes = <String>[];
    if (indexed) {
      for (var k = 0; k < data.indices.length; k++) {
        final idxType = _dataIndexTypeSurface(data, info, indexBinders, k);
        if (idxType == null) {
          throw const _MeasureEncodingUnsupported(
            'the general encoder could not read the data index type',
          );
        }
        eqDomains.add(
          _encEqSurface(idxType, indexActuals[k], _encId(indexBinders[k])),
        );
        eqShapes.add('index');
      }
    } else {
      eqDomains.add(
        _encEqSurface(info.typeExpr, oldScrutinee, _encId(valueBinder)),
      );
      eqShapes.add('value');
    }
    SExpr measureWithScrutinee(SExpr scrutId) {
      final subst = <String, SExpr>{};
      if (paramNames.contains(name) && !state.shadowedParams.contains(name)) {
        for (final p in paramNames) {
          subst[p] = p == name ? scrutId : (state.current[p] ?? _encId(p));
        }
      } else {
        final repl = {name: scrutId};
        for (final p in paramNames) {
          subst[p] = _substSurfaceFree(state.current[p] ?? _encId(p), repl);
        }
      }
      var measure = _substSurfaceFree(components.first.measureExpr, subst);
      for (var k = 0; k < indexActuals.length; k++) {
        measure = _substituteIndexActual(
          measure,
          indexActuals[k],
          indexBinders[k],
        );
      }
      return measure;
    }

    var resultType = bodyType;
    if (includeStepEq) {
      final comp = components.first;
      resultType = _encArrow(
        _encEqSurface(
          comp.carrier,
          measureWithScrutinee(_encId(valueBinder)),
          _encId(xNames.first),
        ),
        resultType,
      );
    }
    for (var i = eqDomains.length - 1; i >= 0; i--) {
      resultType = _encArrow(eqDomains[i], resultType);
    }
    // Motive: (i...) -> (k: Data ...) -> eqs -> result.
    var motive = _encLam(valueBinder, valueDomain, resultType);
    for (var k = indexBinders.length - 1; k >= 0; k--) {
      final idxType = _dataIndexTypeSurface(data, info, indexBinders, k);
      if (idxType == null) {
        throw const _MeasureEncodingUnsupported(
          'the general encoder could not read the data index type',
        );
      }
      motive = _encLam(indexBinders[k], idxType, motive);
    }
    final methodsByCtor = <String, SExpr>{};
    for (final arm in expanded) {
      final ctorDecl = data.ctors.firstWhere((c) => c.name == arm.ctor);
      final assigned = <String>[];
      for (var j = 0; j < arm.binders.length; j++) {
        final b = arm.binders[j];
        assigned.add(b == '_' ? fresh.fresh('__wf_${arm.ctor}_$j') : b);
      }
      // Equality binders in the arm, in motive arrow order.
      final armEqNames = <String>[];
      final armEqTypes = <SExpr>[];
      if (indexed) {
        for (var k = 0; k < data.indices.length; k++) {
          final eqName = '__index_eq_${name}_${arm.ctor}_$k';
          final idxType = _dataIndexTypeSurface(data, info, indexBinders, k);
          final refinedIndex = _ctorResultIndexSurface(
            data,
            info,
            ctorDecl,
            assigned,
            k,
          );
          if (idxType == null || refinedIndex == null) {
            throw const _MeasureEncodingUnsupported(
              'the general encoder could not read the constructor result '
              'index',
            );
          }
          final uniqueEq =
              fresh.used.contains(eqName) || state.localBound.contains(eqName)
                  ? fresh.fresh(eqName)
                  : eqName;
          armEqNames.add(uniqueEq);
          armEqTypes.add(_encEqSurface(idxType, indexActuals[k], refinedIndex));
        }
      } else {
        final eqName =
            fresh.used.contains('__wf_h') || state.localBound.contains('__wf_h')
                ? fresh.fresh('__wf_h')
                : '__wf_h';
        armEqNames.add(eqName);
        armEqTypes.add(
          _encEqSurface(
            info.typeExpr,
            oldScrutinee,
            _encCtorForm(arm.ctor, assigned),
          ),
        );
      }
      final armState = _refineArmState(
        state,
        scrutineeName: name,
        rootParam: rootParam,
        directParam: isDirect,
        ctorName: arm.ctor,
        binders: assigned,
        data: data,
        info: info,
        ctor: ctorDecl,
        eqBinders: armEqNames,
        indexed: indexed,
        indexBinders: indexBinders,
        armSpan: arm.span,
        addValueEquality: !indexed,
      );
      final allArmEqNames = <String>[...armEqNames];
      final allArmEqTypes = <SExpr>[...armEqTypes];
      var walkState = armState;
      if (includeStepEq) {
        final comp = components.first;
        final refinedMeasure = _substSurfaceFree(comp.measureExpr, {
          for (final p in paramNames) p: armState.current[p]!,
        });
        allArmEqNames.add(eqNames.first);
        allArmEqTypes.add(
          _encEqSurface(comp.carrier, refinedMeasure, _encId(xNames.first)),
        );
        walkState = walkState.copyWith(
          localBound: {...walkState.localBound, eqNames.first},
          availableBinders: {...walkState.availableBinders, eqNames.first},
          eqBinderRefined: true,
        );
      }
      final rewrittenBody = _walk(arm.body, walkState);
      final wrapped = _wrapArmEqs(rewrittenBody, allArmEqNames, allArmEqTypes);
      final recursiveCount =
          ctorDecl.args
              .where((arg) => _isRecursiveCtorArg(data.name, arg.type))
              .length;
      final ihNames = [
        for (var i = 0; i < recursiveCount; i++) fresh.fresh('__wf_ih_m'),
      ];
      var method = wrapped;
      for (var i = ihNames.length - 1; i >= 0; i--) {
        method = SExpr(SLamKind(ihNames[i], null, method), DoxaSpan.synthetic);
      }
      for (var i = assigned.length - 1; i >= 0; i--) {
        method = SExpr(SLamKind(assigned[i], null, method), DoxaSpan.synthetic);
      }
      if (methodsByCtor.containsKey(arm.ctor)) {
        throw _MeasureEncodingUnsupported(
          'duplicate constructor `$arm.ctor` in match on `${data.name}`',
        );
      }
      methodsByCtor[arm.ctor] = method;
    }
    final methods = <SExpr>[];
    for (final ctorDecl in data.ctors) {
      final method = methodsByCtor[ctorDecl.name];
      if (method == null) {
        throw _MeasureEncodingUnsupported(
          'the match on `${data.name}` does not cover constructor '
          '`${ctorDecl.name}`',
        );
      }
      methods.add(method);
    }
    final String recursorName;
    if (data.sort is TProp) {
      final rect = '${data.name}.rect';
      if (topEnv.spanOf(rect) == null) {
        throw const _MeasureEncodingUnsupported(
          'a match on a Prop-sorted data type needs its Type 0 eliminator',
        );
      }
      recursorName = rect;
    } else {
      recursorName = '${data.name}.rec';
    }
    var recursor = _encId(recursorName);
    for (final paramArg in valueParamArgs) {
      recursor = _encApply(recursor, [paramArg]);
    }
    recursor = _encApply(recursor, [motive]);
    for (final actual in indexActuals) {
      recursor = _encApply(recursor, [actual]);
    }
    for (final method in methods) {
      recursor = _encApply(recursor, [method]);
    }
    recursor = _encApply(recursor, [oldScrutinee]);
    var result = recursor;
    if (indexed) {
      for (final actual in indexActuals) {
        result = _encApply(result, [
          _encApply(_encId('refl'), [actual]),
        ]);
      }
    } else {
      result = _encApply(result, [
        _encApply(_encId('refl'), [oldScrutinee]),
      ]);
    }
    return result;
  }

  SExpr _walkMutualApp(
    SExpr head,
    List<SExpr> args,
    _WfState state,
    DoxaSpan span,
  ) {
    final members = mutualMembers!;
    final headName = _mutualHeadName(head, state);
    if (headName == null) {
      return _encApply(_walk(head, state), [
        for (final arg in args) _walk(arg, state),
      ]);
    }
    final callee = members[headName]!;
    for (final comp in components) {
      for (final name in _surfaceNames(comp.measureExpr)) {
        if (state.shadowedParams.contains(name)) {
          throw _MeasureEncodingUnsupported(
            'a binder shadows the measure parameter `$name` inside a '
            'recursive call',
          );
        }
      }
    }

    final explicitTypes = _explicitTypeParamCount(callee.kind);
    final List<SExpr> explicitTypeArgs;
    final List<SExpr> valueArgs;
    if (explicitTypes > 0 &&
        args.length == explicitTypes + callee.kind.params.length) {
      explicitTypeArgs = args.sublist(0, explicitTypes);
      valueArgs = args.sublist(explicitTypes);
    } else if (args.length == callee.kind.params.length) {
      explicitTypeArgs = const <SExpr>[];
      valueArgs = args;
    } else {
      throw _MeasureEncodingUnsupported(
        'the recursive call to `${callee.kind.name}` does not pass every '
        'value parameter',
      );
    }

    _callSites++;
    final callIndex = _callSites;
    final shadowed = <String>{
      ...state.localBound,
      ...state.shadowedParams,
      for (final tp in kind.typeParams) tp.name,
    };
    for (final arg in explicitTypeArgs) {
      if (_hasRecursiveReferenceAt(arg, members.keys.toSet(), shadowed)) {
        throw NonStructuralRecursion(headName, arg.span);
      }
    }
    final rewrittenTypeArgs = [
      for (final arg in explicitTypeArgs) _walk(arg, state),
    ];
    if (mutualTypeParams.isNotEmpty && rewrittenTypeArgs.isNotEmpty) {
      final currentTypeArgs =
          mutualCurrentTypeArgs.isEmpty
              ? [
                for (final tp in kind.typeParams)
                  if (!tp.isImplicit) _encId(tp.name),
              ]
              : mutualCurrentTypeArgs;
      var sameInstantiation =
          rewrittenTypeArgs.length <= currentTypeArgs.length;
      for (var i = 0; i < rewrittenTypeArgs.length; i++) {
        if (i >= currentTypeArgs.length ||
            !_sameSurface(rewrittenTypeArgs[i], currentTypeArgs[i])) {
          sameInstantiation = false;
        }
      }
      if (!sameInstantiation) {
        throw DecreasesUnsupportedMeasure(
          kind.name,
          'a mutual recursive call must use the block’s current type '
          'parameter instantiation in this slice',
          span,
        );
      }
    }
    final rewrittenArgs = [for (final arg in valueArgs) _walk(arg, state)];
    if (components.length > 1) {
      return _walkMutualTupleApp(
        callee,
        rewrittenTypeArgs,
        rewrittenArgs,
        state,
        span,
        callIndex,
      );
    }

    final measureNames = _surfaceNames(callee.component.measureExpr);
    for (final tp in callee.kind.typeParams) {
      if (tp.isImplicit && measureNames.contains(tp.name)) {
        throw DecreasesUnsupportedMeasure(
          kind.name,
          'a mutual measure that depends on an implicit type parameter '
          'of `${callee.kind.name}` is not supported',
          callee.component.measureExpr.span,
        );
      }
    }
    final paramSubst = <String, SExpr>{
      for (var i = 0; i < callee.kind.params.length; i++)
        callee.kind.params[i].$1: rewrittenArgs[i],
    };
    final explicitTypeParams = [
      for (final tp in callee.kind.typeParams)
        if (!tp.isImplicit) tp,
    ];
    for (var i = 0; i < explicitTypeParams.length; i++) {
      paramSubst[explicitTypeParams[i].name] = rewrittenTypeArgs[i];
    }
    final currentSubst = <String, SExpr>{
      for (final p in paramNames) p: state.current[p]!,
    };
    final comp = components.single;
    final callMeasure = _substSurfaceFree(
      callee.component.measureExpr,
      paramSubst,
    );
    final currentMeasure = _substSurfaceFree(comp.measureExpr, currentSubst);
    if (_sameSurface(callMeasure, currentMeasure)) {
      throw DecreasesNotDecreasing(
        kind.name,
        [_measureText(comp.measureExpr)],
        'the call keeps the shared measure equal',
        span,
      );
    }

    final baseObligation = _wfObligationText(comp, callMeasure, currentMeasure);
    final obligationText =
        proofBlock == null || _proofIsLabelled
            ? 'call_$callIndex: $baseObligation'
            : baseObligation;
    final binders = state.availableBinders.toList()..sort();
    final callSpan = _proofSpanForCall(callIndex, span);
    _callObligationsByIndex[callIndex] = _CallObligation(
      obligationText,
      binders,
      callSpan,
    );

    SExpr proofSource;
    if (proofBlock == null) {
      final callerMeasure = comp.measureExpr.kind;
      final ancestorParam =
          callerMeasure is SIdentKind ? callerMeasure.name : null;
      final auto = _autoNatProof(
        comp,
        callMeasure,
        currentMeasure,
        state,
        rewrittenArgs,
        measureExpr: callee.component.measureExpr,
        measureParamNames: [for (final p in callee.kind.params) p.$1],
        ancestorParam: ancestorParam,
      );
      if (auto == null) {
        throw DecreasesProofFailed(kind.name, obligationText, binders, span);
      }
      proofSource = auto;
    } else {
      proofSource = _proofExprForCall(callIndex);
    }
    var proofAtBase = proofSource;
    var baseSubst = <String, SExpr>{
      for (final p in paramNames) p: state.current[p]!,
    };
    if (state.branchEqs.isNotEmpty && !state.eqBinderRefined) {
      final transportedBranch = _transportAcrossBranchEqs(
        comp,
        callMeasure,
        proofAtBase,
        state,
      );
      proofAtBase = transportedBranch.proof;
      baseSubst = transportedBranch.baseMap;
    }
    final baseCurrentMeasure = _substSurfaceFree(comp.measureExpr, baseSubst);
    final transported = _transportRelationProof(
      comp,
      callMeasure,
      proofAtBase,
      baseCurrentMeasure,
      _encId(eqNames[comp.index]),
    );

    var result = _encApply(_encId(ihNames[comp.index]), [
      callMeasure,
      transported,
      _encId(callee.tag),
    ]);
    result = _encApply(result, rewrittenArgs);
    return _encApply(result, [_encId('refl')]);
  }

  SExpr _walkMutualTupleApp(
    _MutualMemberEncoding callee,
    List<SExpr> rewrittenTypeArgs,
    List<SExpr> rewrittenArgs,
    _WfState state,
    DoxaSpan span,
    int callIndex,
  ) {
    for (final component in callee.components) {
      final measureNames = _surfaceNames(component.measureExpr);
      for (final tp in callee.kind.typeParams) {
        if (tp.isImplicit && measureNames.contains(tp.name)) {
          throw DecreasesUnsupportedMeasure(
            kind.name,
            'a mutual measure that depends on an implicit type parameter '
            'of `${callee.kind.name}` is not supported',
            component.measureExpr.span,
          );
        }
      }
    }
    final paramSubst = <String, SExpr>{
      for (var i = 0; i < callee.kind.params.length; i++)
        callee.kind.params[i].$1: rewrittenArgs[i],
    };
    final explicitTypeParams = [
      for (final tp in callee.kind.typeParams)
        if (!tp.isImplicit) tp,
    ];
    for (var i = 0; i < explicitTypeParams.length; i++) {
      paramSubst[explicitTypeParams[i].name] = rewrittenTypeArgs[i];
    }
    final currentSubst = <String, SExpr>{
      for (final p in paramNames) p: state.current[p]!,
    };
    final callMeasures = [
      for (final component in callee.components)
        _substSurfaceFree(component.measureExpr, paramSubst),
    ];
    final currentMeasures = [
      for (final component in components)
        _substSurfaceFree(component.measureExpr, currentSubst),
    ];
    int? decreased;
    for (var i = 0; i < components.length; i++) {
      if (!_sameSurface(callMeasures[i], currentMeasures[i])) {
        decreased = i;
        break;
      }
    }
    if (decreased == null) {
      throw DecreasesNotDecreasing(
        kind.name,
        [
          for (final component in components)
            _measureText(component.measureExpr),
        ],
        'the call keeps every measure component equal',
        span,
      );
    }
    final d = decreased;
    final comp = components[d];
    final baseObligation = _wfObligationText(
      comp,
      callMeasures[d],
      currentMeasures[d],
    );
    final obligationText =
        proofBlock == null || _proofIsLabelled
            ? 'call_$callIndex: $baseObligation'
            : baseObligation;
    final binders = state.availableBinders.toList()..sort();
    final callSpan = _proofSpanForCall(callIndex, span);
    _callObligationsByIndex[callIndex] = _CallObligation(
      obligationText,
      binders,
      callSpan,
    );

    SExpr proofSource;
    if (proofBlock == null) {
      final callerMeasure = comp.measureExpr.kind;
      final ancestorParam =
          callerMeasure is SIdentKind ? callerMeasure.name : null;
      final auto = _autoNatProof(
        comp,
        callMeasures[d],
        currentMeasures[d],
        state,
        rewrittenArgs,
        measureExpr: callee.components[d].measureExpr,
        measureParamNames: [for (final p in callee.kind.params) p.$1],
        ancestorParam: ancestorParam,
      );
      if (auto == null) {
        throw DecreasesProofFailed(kind.name, obligationText, binders, span);
      }
      proofSource = auto;
    } else {
      proofSource = _proofExprForCall(callIndex);
    }
    var proofAtBase = proofSource;
    var baseSubst = <String, SExpr>{
      for (final p in paramNames) p: state.current[p]!,
    };
    if (state.branchEqs.isNotEmpty && !state.eqBinderRefined) {
      final transportedBranch = _transportAcrossBranchEqs(
        comp,
        callMeasures[d],
        proofAtBase,
        state,
      );
      proofAtBase = transportedBranch.proof;
      baseSubst = transportedBranch.baseMap;
    }
    final baseCurrentMeasure = _substSurfaceFree(comp.measureExpr, baseSubst);
    final transported = _transportRelationProof(
      comp,
      callMeasures[d],
      proofAtBase,
      baseCurrentMeasure,
      _encId(eqNames[d]),
    );
    final earlierEqs = [
      for (var l = 0; l < d; l++)
        state.branchEqs.isNotEmpty && !state.eqBinderRefined
            ? _transportEqualityAcrossBranchEqs(
              components[l],
              _encId(eqNames[l]),
              state,
            )
            : _encId(eqNames[l]),
    ];
    var result = _encApply(_encId(ihNames[d]), [callMeasures[d], transported]);
    for (var l = d + 1; l < components.length; l++) {
      result = _encApply(result, [callMeasures[l]]);
    }
    result = _encApply(result, [_encId(callee.tag)]);
    result = _encApply(result, rewrittenArgs);
    result = _encApply(result, [
      ...earlierEqs,
      for (var l = d; l < components.length; l++) _encId('refl'),
    ]);
    return result;
  }

  bool _isSelfHead(SExpr head, _WfState state, [DoxaSpan? callSpan]) {
    var current = head;
    if (current.kind is SLevelAppKind) {
      current = (current.kind as SLevelAppKind).target;
    }
    final spans = instanceSelfSpans;
    if (spans != null) {
      if (!_isInstanceSelfHeadShape(current, kind.name, instanceClassName)) {
        return false;
      }
      final recorded =
          spans.contains(head.span) ||
          spans.contains(current.span) ||
          (callSpan != null && spans.contains(callSpan));
      if (!recorded) return false;
      final bare = current.kind is SIdentKind;
      final name = bare ? (current.kind as SIdentKind).name : kind.name;
      if (bare && state.localBound.contains(name)) return false;
      if (bare && paramNames.contains(name)) return false;
      return true;
    }
    final k = current.kind;
    if (k is! SIdentKind) return false;
    if (k.name != kind.name) return false;
    if (state.localBound.contains(k.name)) return false;
    if (paramNames.contains(k.name)) return false;
    return true;
  }

  SExpr _walk(SExpr expr, _WfState state) {
    switch (expr.kind) {
      case SIdentKind(:final name):
        if (state.localBound.contains(name)) {
          return state.binderCurrent[name] ?? expr;
        }
        if (state.shadowedParams.contains(name)) return expr;
        if (mutualMembers != null &&
            mutualMembers!.containsKey(name) &&
            !paramNames.contains(name)) {
          throw NonStructuralRecursion(name, expr.span);
        }
        final replacement = state.current[name];
        if (replacement != null) return replacement;
        return expr;
      case SLevelAppKind(:final target, :final levels):
        return SExpr(SLevelAppKind(_walk(target, state), levels), expr.span);
      case STypeKind():
      case SPropKind():
      case SSPropKind():
      case SCalcHoleKind():
        return expr;
      case SDotKind(:final qualifier, :final name):
        return SExpr(SDotKind(_walk(qualifier, state), name), expr.span);
      case SAppKind():
        final (head, args) = _flattenApp(expr);
        return _walkApp(head, args, state, expr.span);
      case SEqKind(:final lhs, :final rhs):
        return SExpr(SEqKind(_walk(lhs, state), _walk(rhs, state)), expr.span);
      case SAppendKind(:final lhs, :final rhs):
        return SExpr(
          SAppendKind(_walk(lhs, state), _walk(rhs, state)),
          expr.span,
        );
      case SLamKind(
        :final param,
        :final domain,
        :final body,
        :final icit,
        :final paramSpan,
      ):
        final newDomain = domain == null ? null : _walk(domain, state);
        return SExpr(
          SLamKind(
            param,
            newDomain,
            _walk(body, _bindLocal(state, param)),
            icit: icit,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SPiKind(
        :final param,
        :final domain,
        :final codomain,
        :final icit,
        :final paramSpan,
      ):
        final newDomain = _walk(domain, state);
        final newCodomain =
            param == null
                ? _walk(codomain, state)
                : _walk(codomain, _bindLocal(state, param));
        return SExpr(
          SPiKind(
            param,
            newDomain,
            newCodomain,
            icit: icit,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SLetKind(
        :final param,
        :final domain,
        :final bound,
        :final body,
        :final isRec,
        :final paramSpan,
      ):
        final newDomain = domain == null ? null : _walk(domain, state);
        final boundState = isRec ? _bindLocal(state, param) : state;
        final newBound = _walk(bound, boundState);
        return SExpr(
          SLetKind(
            param,
            newDomain,
            newBound,
            _walk(body, _bindLocal(state, param)),
            isRec: isRec,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        return _walkMatch(scrutinee, motive, cases, state, expr.span);
      case SQuotKind(:final carrier, :final relation):
        return SExpr(
          SQuotKind(_walk(carrier, state), _walk(relation, state)),
          expr.span,
        );
      case SQuotMkKind(:final arg):
        return SExpr(SQuotMkKind(_walk(arg, state)), expr.span);
      case SQuotLiftKind(:final fn, :final proof):
        return SExpr(
          SQuotLiftKind(_walk(fn, state), _walk(proof, state)),
          expr.span,
        );
      case SQuotSoundKind(:final proof):
        return SExpr(SQuotSoundKind(_walk(proof, state)), expr.span);
      case SQuotIndKind(:final proof):
        return SExpr(SQuotIndKind(_walk(proof, state)), expr.span);
      case SCalcKind(:final steps):
        return SExpr(
          SCalcKind([
            for (final step in steps)
              SCalcStep(
                _walk(step.lhs, state),
                _walk(step.rhs, state),
                _walk(step.proof, state),
                step.span,
              ),
          ]),
          expr.span,
        );
      case SIntersectionKind(:final constraints):
        return SExpr(
          SIntersectionKind([
            for (final constraint in constraints) _walk(constraint, state),
          ]),
          expr.span,
        );
      case SByKind(:final steps):
        var found = false;
        _visitTacticExpressions(
          steps,
          shadowed: {
            for (final tp in kind.typeParams) tp.name,
            ...state.localBound,
            ...state.shadowedParams,
          },
          onExpr: (e, scope) {
            final recursiveNames =
                mutualMembers?.keys.toSet() ?? <String>{kind.name};
            if (!found &&
                _hasAnalysisRecursiveReference(e, recursiveNames, scope)) {
              found = true;
            }
          },
        );
        if (found) {
          throw RecursionInTacticBlock(kind.name, expr.span);
        }
        final changedParams = <String>{
          for (final p in paramNames)
            if (!_sameSurfaceIdent(state.current[p] ?? _encId(p), p)) p,
        };
        if (changedParams.isNotEmpty) {
          final hit = _findFreeSurfaceReference(expr, changedParams);
          if (hit != null) {
            throw _MeasureEncodingUnsupported(
              'a `by` block that references refined parameter '
              '`${hit.name}` cannot be preserved in the encoded term',
            );
          }
        }
        return expr;
    }
  }

  SExpr _walkMatch(
    SExpr scrutinee,
    SExpr? motive,
    List<SMatchCaseArm> cases,
    _WfState state,
    DoxaSpan span,
  ) {
    String? scrutineeName;
    String? directParam;
    String? rootParam;
    final sk = scrutinee.kind;
    if (sk is SIdentKind) {
      final name = sk.name;
      if (paramNames.contains(name) && !state.shadowedParams.contains(name)) {
        scrutineeName = name;
        directParam = name;
        rootParam = name;
      } else if (state.binderRoot.containsKey(name) &&
          !state.shadowedParams.contains(name)) {
        scrutineeName = name;
        rootParam = state.binderRoot[name];
      }
    }
    if (scrutineeName == null || rootParam == null) {
      final newScrutinee = _walk(scrutinee, state);
      final newMotive = motive == null ? null : _walk(motive, state);
      final newCases = <SMatchCaseArm>[];
      for (final arm in cases) {
        switch (arm) {
          case SMatchCase(
            :final ctor,
            :final binders,
            :final body,
            span: final armSpan,
          ):
            var armState = state;
            for (final binder in binders) {
              armState = _bindLocal(armState, binder);
            }
            newCases.add(
              SMatchCase(ctor, binders, _walk(body, armState), armSpan),
            );
          case SWildcardCase(:final body, span: final armSpan):
            newCases.add(SWildcardCase(_walk(body, state), armSpan));
        }
      }
      return SExpr(SMatchKind(newScrutinee, newMotive, newCases), span);
    }
    final name = scrutineeName;
    if (state.matched.contains(name)) {
      throw _MeasureEncodingUnsupported(
        'the general encoder cannot refine `$name` more than once',
      );
    }
    if (_shouldLowerMatch(
      scrutinee,
      motive,
      cases,
      state,
      directParam: directParam,
      rootParam: rootParam,
    )) {
      return _lowerMatch(
        scrutinee,
        cases,
        state,
        span,
        directParam: directParam ?? name,
        rootParam: rootParam,
        isDirect: directParam != null,
      );
    }
    final newScrutinee =
        directParam != null ? state.current[directParam]! : scrutinee;
    if (directParam != null && !_sameSurfaceIdent(newScrutinee, directParam)) {
      throw _MeasureEncodingUnsupported(
        'the general encoder cannot rematch the already refined parameter '
        '`$directParam`',
      );
    }
    final newMotive = motive == null ? null : _walk(motive, state);
    final newCases = <SMatchCaseArm>[];
    for (final arm in cases) {
      switch (arm) {
        case SMatchCase(
          :final ctor,
          :final binders,
          :final body,
          span: final armSpan,
        ):
          if (binders.any((b) => b == '_')) {
            throw _MeasureEncodingUnsupported(
              'the general encoder cannot refine the `$ctor` arm of `$name` '
              'with an underscore binder',
            );
          }
          final form = _encApply(_encId(ctor), [
            for (final binder in binders) _encId(binder),
          ]);
          var armState = _bindLegacyMatchBinders(
            state,
            state.dataInfos[name],
            ctor,
            binders,
          );
          final refinedCurrent = <String, SExpr>{
            for (final entry in armState.current.entries)
              entry.key: _substSurfaceFree(entry.value, {name: form}),
          };
          final root = rootParam;
          final oldAncestors = state.ancestors[root] ?? const <String>[];
          final newAncestors =
              directParam != null
                  ? [...binders]
                  : [...oldAncestors, ...binders];
          final newRoots = {...armState.binderRoot};
          for (final binder in binders) {
            newRoots[binder] = root;
          }
          final refinedBinders = {...armState.binderCurrent};
          if (directParam == null) {
            refinedBinders[name] = form;
          }
          armState = armState.copyWith(
            current: refinedCurrent,
            binderCurrent: refinedBinders,
            ancestors: {...armState.ancestors, root: newAncestors},
            binderRoot: newRoots,
            matched: {...armState.matched, name},
          );
          newCases.add(
            SMatchCase(ctor, binders, _walk(body, armState), armSpan),
          );
        case SWildcardCase():
          throw _MeasureEncodingUnsupported(
            'the general encoder does not support a wildcard arm on the '
            'matched parameter `$name`',
          );
      }
    }
    return SExpr(SMatchKind(newScrutinee, newMotive, newCases), span);
  }

  String? _mutualHeadName(SExpr head, _WfState state) {
    final members = mutualMembers;
    if (members == null) return null;
    var current = head;
    if (current.kind is SLevelAppKind) {
      current = (current.kind as SLevelAppKind).target;
    }
    final k = current.kind;
    if (k is! SIdentKind || !members.containsKey(k.name)) return null;
    if (state.localBound.contains(k.name) ||
        state.shadowedParams.contains(k.name) ||
        paramNames.contains(k.name)) {
      return null;
    }
    return k.name;
  }

  SExpr _walkApp(SExpr head, List<SExpr> args, _WfState state, DoxaSpan span) {
    if (mutualMembers != null) {
      return _walkMutualApp(head, args, state, span);
    }
    if (!_isSelfHead(head, state, span)) {
      final flatHead = _flattenDottedIdent(head);
      if (flatHead != null && _isInductiveRecursor(flatHead)) {
        final dot = flatHead.lastIndexOf('.');
        final dataName = dot > 0 ? flatHead.substring(0, dot) : flatHead;
        final data = topEnv.lookupData(dataName);
        if (data != null) {
          final layout =
              data.params.length +
              1 +
              data.indices.length +
              data.ctors.length +
              1;
          if (args.length >= layout) {
            return _rewriteRecursorApp(head, flatHead, data, args, state, span);
          }
        }
      }
      return _encApply(_walk(head, state), [
        for (final arg in args) _walk(arg, state),
      ]);
    }
    for (final comp in components) {
      for (final name in _surfaceNames(comp.measureExpr)) {
        if (state.shadowedParams.contains(name)) {
          throw _MeasureEncodingUnsupported(
            'a binder shadows the measure parameter `$name` inside a '
            'recursive call',
          );
        }
      }
    }
    final explicitTypes = _explicitTypeParamCount(kind);
    List<SExpr> valueArgs;
    if (explicitTypes > 0 &&
        args.length == explicitTypes + kind.params.length) {
      valueArgs = args.sublist(explicitTypes);
    } else if (args.length == kind.params.length) {
      valueArgs = args;
    } else {
      throw const _MeasureEncodingUnsupported(
        'the recursive call does not pass every value parameter',
      );
    }
    _callSites++;
    final callIndex = _callSites;
    final rewrittenArgs = [for (final arg in valueArgs) _walk(arg, state)];
    final paramSubst = <String, SExpr>{
      for (var i = 0; i < kind.params.length; i++)
        kind.params[i].$1: rewrittenArgs[i],
    };
    final currentSubst = <String, SExpr>{
      for (final p in paramNames) p: state.current[p]!,
    };
    final callMeasures = <SExpr>[];
    final currentMeasures = <SExpr>[];
    for (final comp in components) {
      callMeasures.add(_substSurfaceFree(comp.measureExpr, paramSubst));
      currentMeasures.add(_substSurfaceFree(comp.measureExpr, currentSubst));
    }
    int? decreased;
    for (var i = 0; i < components.length; i++) {
      if (!_sameSurface(callMeasures[i], currentMeasures[i])) {
        decreased = i;
        break;
      }
    }
    if (decreased == null) {
      final names = [
        for (final comp in components) _measureText(comp.measureExpr),
      ];
      throw DecreasesNotDecreasing(
        kind.name,
        names,
        'the call keeps every measure component equal',
        span,
      );
    }
    final d = decreased;
    final comp = components[d];
    final baseObligation = _wfObligationText(
      comp,
      callMeasures[d],
      currentMeasures[d],
    );
    final obligationText =
        proofBlock == null || _proofIsLabelled
            ? 'call_$callIndex: $baseObligation'
            : baseObligation;
    final binders = state.availableBinders.toList()..sort();
    final callSpan = _proofSpanForCall(callIndex, span);
    _callObligationsByIndex[callIndex] = _CallObligation(
      obligationText,
      binders,
      callSpan,
    );

    SExpr proofSource;
    if (proofBlock == null) {
      final auto = _autoNatProof(
        comp,
        callMeasures[d],
        currentMeasures[d],
        state,
        rewrittenArgs,
      );
      if (auto == null) {
        throw DecreasesProofFailed(kind.name, obligationText, binders, span);
      }
      proofSource = auto;
    } else {
      proofSource = _proofExprForCall(callIndex);
    }
    var proofAtBase = proofSource;
    var baseSubst = <String, SExpr>{
      for (final p in paramNames) p: state.current[p]!,
    };
    if (state.branchEqs.isNotEmpty && !state.eqBinderRefined) {
      final transportedBranch = _transportAcrossBranchEqs(
        comp,
        callMeasures[d],
        proofAtBase,
        state,
      );
      proofAtBase = transportedBranch.proof;
      baseSubst = transportedBranch.baseMap;
    }
    final baseCurrentMeasure = _substSurfaceFree(comp.measureExpr, baseSubst);
    final transported = _transportRelationProof(
      comp,
      callMeasures[d],
      proofAtBase,
      baseCurrentMeasure,
      _encId(eqNames[d]),
    );
    final earlierEqs = <SExpr>[
      for (var l = 0; l < d; l++)
        state.branchEqs.isNotEmpty && !state.eqBinderRefined
            ? _transportEqualityAcrossBranchEqs(
              components[l],
              _encId(eqNames[l]),
              state,
            )
            : _encId(eqNames[l]),
    ];
    return _encApply(_encId(ihNames[d]), [
      callMeasures[d],
      transported,
      ...rewrittenArgs,
      ...earlierEqs,
      _encId('refl'),
    ]);
  }

  SExpr? _autoNatProof(
    _WfComponent comp,
    SExpr callMeasure,
    SExpr currentMeasure,
    _WfState state,
    List<SExpr> rewrittenArgs, {
    SExpr? measureExpr,
    List<String>? measureParamNames,
    String? ancestorParam,
  }) {
    if (!comp.autoNat) return null;
    final mk = (measureExpr ?? comp.measureExpr).kind;
    if (mk is! SIdentKind) return null;
    final param = mk.name;
    if (state.shadowedParams.contains(param)) return null;
    final names = measureParamNames ?? paramNames;
    final index = names.indexOf(param);
    if (index < 0) return null;
    final arg = rewrittenArgs[index];
    final argKind = arg.kind;
    if (argKind is! SIdentKind) return null;
    final binder = argKind.name;
    final ancestors =
        state.ancestors[ancestorParam ?? param] ?? const <String>[];
    final at = ancestors.indexOf(binder);
    if (at < 0) return null;
    final depth = at + 1;
    var target = _encId(binder);
    for (var i = 0; i < depth; i++) {
      target = _encApply(_encId('succ'), [target]);
    }
    if (!_sameSurface(currentMeasure, target)) return null;
    if (!_sameSurface(callMeasure, _encId(binder))) return null;
    usedNatLemmas.add('ltSucc');
    var proof = _encApply(_encId('ltSucc'), [_encId(binder)]);
    var current = _encApply(_encId('succ'), [_encId(binder)]);
    for (var k = 1; k < depth; k++) {
      final next = _encApply(_encId('succ'), [current]);
      usedNatLemmas.add('ltTrans');
      proof = _encApply(_encId('ltTrans'), [
        _encId(binder),
        current,
        next,
        proof,
        _encApply(_encId('ltSucc'), [current]),
      ]);
      current = next;
    }
    return proof;
  }

  SExpr _transportRelationProof(
    _WfComponent comp,
    SExpr callMeasure,
    SExpr proof,
    SExpr currentMeasure,
    SExpr eqProof,
  ) {
    final aName = fresh.fresh('__wf_tr_a');
    final bName = fresh.fresh('__wf_tr_b');
    final eName = fresh.fresh('__wf_tr_e');
    final zName = fresh.fresh('__wf_tr_z');
    final hName = fresh.fresh('__wf_tr_h');
    final motive = _encLam(
      aName,
      comp.carrier,
      _encLam(
        bName,
        comp.carrier,
        _encLam(
          eName,
          _encEqSurface(comp.carrier, _encId(aName), _encId(bName)),
          _encArrow(
            _wfRelApply(comp, callMeasure, _encId(aName)),
            _wfRelApply(comp, callMeasure, _encId(bName)),
          ),
        ),
      ),
    );
    final reflCase = _encLam(
      zName,
      comp.carrier,
      _encLam(
        hName,
        _wfRelApply(comp, callMeasure, _encId(zName)),
        _encId(hName),
      ),
    );
    return _encApply(_encDot('Eq', 'rec'), [
      comp.carrier,
      motive,
      currentMeasure,
      _encId(xNames[comp.index]),
      reflCase,
      eqProof,
      proof,
    ]);
  }
}

SExpr _encEqSurface(SExpr carrier, SExpr lhs, SExpr rhs) =>
    _encApply(_encId('Eq'), [carrier, lhs, rhs]);

SExpr _wfRelApply(_WfComponent comp, SExpr lhs, SExpr rhs) =>
    _encApply(comp.relation, [lhs, rhs]);

String _wfObligationText(
  _WfComponent comp,
  SExpr callMeasure,
  SExpr currentMeasure,
) {
  final relationText =
      comp.natDefault || _isLtRelIdent(comp.relation)
          ? 'Lt'
          : _measureText(comp.relation);
  return '$relationText ${_measureText(callMeasure)} '
      '${_measureText(currentMeasure)}';
}

bool _isLtRelIdent(SExpr expr) {
  final k = expr.kind;
  return k is SIdentKind && k.name == 'ltRel';
}

bool _sameSurfaceIdent(SExpr expr, String name) {
  final k = expr.kind;
  return k is SIdentKind && k.name == name;
}

bool _sameSurface(SExpr a, SExpr b) =>
    _surfaceCanonical(a) == _surfaceCanonical(b);

String _surfaceCanonical(SExpr expr) {
  final k = expr.kind;
  switch (k) {
    case SIdentKind(:final name):
      return 'id:$name';
    case SLevelAppKind(:final target, :final levels):
      return 'lv:${_surfaceCanonical(target)}:${levels.join(',')}';
    case STypeKind(:final level, :final levelExpr):
      return 'ty:$level:$levelExpr';
    case SPropKind():
      return 'Prop';
    case SSPropKind():
      return 'SProp';
    case SDotKind(:final qualifier, :final name):
      return 'dot:${_surfaceCanonical(qualifier)}.$name';
    case SAppKind(:final fn, :final arg):
      return 'app(${_surfaceCanonical(fn)},${_surfaceCanonical(arg)})';
    case SEqKind(:final lhs, :final rhs):
      return 'eq(${_surfaceCanonical(lhs)},${_surfaceCanonical(rhs)})';
    case SAppendKind(:final lhs, :final rhs):
      return '++(${_surfaceCanonical(lhs)},${_surfaceCanonical(rhs)})';
    case SLamKind(:final param, :final domain, :final body):
      return 'lam($param,${domain == null ? '' : _surfaceCanonical(domain)},'
          '${_surfaceCanonical(body)})';
    case SPiKind(:final param, :final domain, :final codomain):
      return 'pi($param,${_surfaceCanonical(domain)},'
          '${_surfaceCanonical(codomain)})';
    case SLetKind(:final param, :final domain, :final bound, :final body):
      return 'let($param,${domain == null ? '' : _surfaceCanonical(domain)},'
          '${_surfaceCanonical(bound)},${_surfaceCanonical(body)})';
    case SMatchKind(:final scrutinee, :final motive, :final cases):
      final armText = StringBuffer();
      for (final arm in cases) {
        switch (arm) {
          case SMatchCase(:final ctor, :final binders, :final body):
            armText.write(
              '[$ctor:${binders.join(',')}:${_surfaceCanonical(body)}]',
            );
          case SWildcardCase(:final body):
            armText.write('[_:${_surfaceCanonical(body)}]');
        }
      }
      return 'match(${_surfaceCanonical(scrutinee)},'
          '${motive == null ? '' : _surfaceCanonical(motive)},$armText)';
    case SQuotKind(:final carrier, :final relation):
      return 'quot(${_surfaceCanonical(carrier)},'
          '${_surfaceCanonical(relation)})';
    case SQuotMkKind(:final arg):
      return 'mk(${_surfaceCanonical(arg)})';
    case SQuotLiftKind(:final fn, :final proof):
      return 'lift(${_surfaceCanonical(fn)},${_surfaceCanonical(proof)})';
    case SQuotSoundKind(:final proof):
      return 'qs(${_surfaceCanonical(proof)})';
    case SQuotIndKind(:final proof):
      return 'qi(${_surfaceCanonical(proof)})';
    case SCalcHoleKind():
      return 'hole';
    case SCalcKind(:final steps):
      return 'calc(${steps.map((s) => '${_surfaceCanonical(s.lhs)}|'
      '${_surfaceCanonical(s.rhs)}|${_surfaceCanonical(s.proof)}').join(';')})';
    case SIntersectionKind(:final constraints):
      return 'inter(${constraints.map(_surfaceCanonical).join('&')})';
    case SByKind():
      return 'by';
  }
}

/// Substitute free identifiers matching keys of [replacements]. Binders in
/// [expr] shadow matching keys, and the substitution is capture-avoiding:
/// a binder whose name occurs free in an inserted replacement expression is
/// alpha-renamed before insertion.
SExpr _substSurfaceFree(SExpr expr, Map<String, SExpr> replacements) {
  if (replacements.isEmpty) return expr;
  final replacementNames = <String>{
    for (final value in replacements.values) ..._surfaceNames(value),
  };
  final avoid = <String>{
    ..._surfaceNames(expr),
    ...replacementNames,
    ...replacements.keys,
  };
  return _substSurfaceFreeAt(
    expr,
    replacements,
    const <String>{},
    avoid,
    replacementNames,
  );
}

String _freshSurfaceBinder(String base, Set<String> avoid) {
  if (base == '_' || base.isEmpty) return base;
  var name = '${base}_';
  while (avoid.contains(name)) {
    name = '${name}_';
  }
  avoid.add(name);
  return name;
}

bool _binderCapturesReplacement(
  String binder,
  Set<String> bound,
  Map<String, SExpr> replacements,
  Set<String> replacementNames,
) {
  if (binder == '_' || binder.isEmpty) return false;
  if (!replacementNames.contains(binder)) return false;
  for (final entry in replacements.entries) {
    if (entry.key == binder || bound.contains(entry.key)) continue;
    if (_surfaceNames(entry.value).contains(binder)) return true;
  }
  return false;
}

SExpr _renameSurfaceBinder(
  SExpr body,
  String oldName,
  String newName,
  Set<String> avoid,
) {
  final freshReplacementNames = <String>{newName};
  return _substSurfaceFreeAt(
    body,
    {oldName: _encId(newName)},
    const <String>{},
    avoid,
    freshReplacementNames,
  );
}

SExpr _substSurfaceFreeAt(
  SExpr expr,
  Map<String, SExpr> replacements,
  Set<String> bound,
  Set<String> avoid,
  Set<String> replacementNames,
) {
  final k = expr.kind;
  switch (k) {
    case SIdentKind(:final name):
      if (bound.contains(name)) return expr;
      return replacements[name] ?? expr;
    case SLevelAppKind(:final target, :final levels):
      return SExpr(
        SLevelAppKind(
          _substSurfaceFreeAt(
            target,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
          levels,
        ),
        expr.span,
      );
    case STypeKind():
    case SPropKind():
    case SSPropKind():
    case SCalcHoleKind():
      return expr;
    case SDotKind(:final qualifier, :final name):
      return SExpr(
        SDotKind(
          _substSurfaceFreeAt(
            qualifier,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
          name,
        ),
        expr.span,
      );
    case SAppKind(:final fn, :final arg):
      return SExpr(
        SAppKind(
          _substSurfaceFreeAt(fn, replacements, bound, avoid, replacementNames),
          _substSurfaceFreeAt(
            arg,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
        ),
        expr.span,
      );
    case SEqKind(:final lhs, :final rhs):
      return SExpr(
        SEqKind(
          _substSurfaceFreeAt(
            lhs,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
          _substSurfaceFreeAt(
            rhs,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
        ),
        expr.span,
      );
    case SAppendKind(:final lhs, :final rhs):
      return SExpr(
        SAppendKind(
          _substSurfaceFreeAt(
            lhs,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
          _substSurfaceFreeAt(
            rhs,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
        ),
        expr.span,
      );
    case SLamKind(
      :final param,
      :final domain,
      :final body,
      :final icit,
      :final paramSpan,
    ):
      final rename =
          _binderCapturesReplacement(
                param,
                bound,
                replacements,
                replacementNames,
              )
              ? _freshSurfaceBinder(param, avoid)
              : param;
      final newDomain =
          domain == null
              ? null
              : _substSurfaceFreeAt(
                domain,
                replacements,
                bound,
                avoid,
                replacementNames,
              );
      final sourceBody =
          rename == param
              ? body
              : _renameSurfaceBinder(body, param, rename, avoid);
      return SExpr(
        SLamKind(
          rename,
          newDomain,
          _substSurfaceFreeAt(
            sourceBody,
            replacements,
            {...bound, rename},
            avoid,
            replacementNames,
          ),
          icit: icit,
          paramSpan: paramSpan,
        ),
        expr.span,
      );
    case SPiKind(
      :final param,
      :final domain,
      :final codomain,
      :final icit,
      :final paramSpan,
    ):
      final rename =
          param != null &&
                  _binderCapturesReplacement(
                    param,
                    bound,
                    replacements,
                    replacementNames,
                  )
              ? _freshSurfaceBinder(param, avoid)
              : param;
      final newDomain = _substSurfaceFreeAt(
        domain,
        replacements,
        bound,
        avoid,
        replacementNames,
      );
      final sourceCodomain =
          param != null && rename != param
              ? _renameSurfaceBinder(codomain, param, rename!, avoid)
              : codomain;
      final nextBound = rename == null ? bound : {...bound, rename};
      return SExpr(
        SPiKind(
          rename,
          newDomain,
          _substSurfaceFreeAt(
            sourceCodomain,
            replacements,
            nextBound,
            avoid,
            replacementNames,
          ),
          icit: icit,
          paramSpan: paramSpan,
        ),
        expr.span,
      );
    case SLetKind(
      :final param,
      :final domain,
      bound: final letBound,
      :final body,
      :final isRec,
      :final paramSpan,
    ):
      final rename =
          _binderCapturesReplacement(
                param,
                bound,
                replacements,
                replacementNames,
              )
              ? _freshSurfaceBinder(param, avoid)
              : param;
      final newDomain =
          domain == null
              ? null
              : _substSurfaceFreeAt(
                domain,
                replacements,
                bound,
                avoid,
                replacementNames,
              );
      final letBoundState = isRec ? {...bound, rename} : bound;
      final sourceLetBound =
          isRec && rename != param
              ? _renameSurfaceBinder(letBound, param, rename, avoid)
              : letBound;
      final newLetBound = _substSurfaceFreeAt(
        sourceLetBound,
        replacements,
        letBoundState,
        avoid,
        replacementNames,
      );
      final sourceBody =
          rename == param
              ? body
              : _renameSurfaceBinder(body, param, rename, avoid);
      return SExpr(
        SLetKind(
          rename,
          newDomain,
          newLetBound,
          _substSurfaceFreeAt(
            sourceBody,
            replacements,
            {...bound, rename},
            avoid,
            replacementNames,
          ),
          isRec: isRec,
          paramSpan: paramSpan,
        ),
        expr.span,
      );
    case SMatchKind(:final scrutinee, :final motive, :final cases):
      final newCases = <SMatchCaseArm>[];
      for (final arm in cases) {
        switch (arm) {
          case SMatchCase(
            :final ctor,
            :final binders,
            :final body,
            span: final armSpan,
          ):
            final newBinders = <String>[];
            final renames = <String, SExpr>{};
            final renameNames = <String>{};
            for (final binder in binders) {
              final rename =
                  _binderCapturesReplacement(
                        binder,
                        bound,
                        replacements,
                        replacementNames,
                      )
                      ? _freshSurfaceBinder(binder, avoid)
                      : binder;
              newBinders.add(rename);
              if (rename != binder) {
                renames[binder] = _encId(rename);
                renameNames.add(rename);
              }
            }
            var sourceBody = body;
            if (renames.isNotEmpty) {
              sourceBody = _substSurfaceFreeAt(
                body,
                renames,
                const <String>{},
                avoid,
                renameNames,
              );
            }
            final nextBound = {...bound, ...newBinders};
            newCases.add(
              SMatchCase(
                ctor,
                newBinders,
                _substSurfaceFreeAt(
                  sourceBody,
                  replacements,
                  nextBound,
                  avoid,
                  replacementNames,
                ),
                armSpan,
              ),
            );
          case SWildcardCase(:final body, span: final armSpan):
            newCases.add(
              SWildcardCase(
                _substSurfaceFreeAt(
                  body,
                  replacements,
                  bound,
                  avoid,
                  replacementNames,
                ),
                armSpan,
              ),
            );
        }
      }
      return SExpr(
        SMatchKind(
          _substSurfaceFreeAt(
            scrutinee,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
          motive == null
              ? null
              : _substSurfaceFreeAt(
                motive,
                replacements,
                bound,
                avoid,
                replacementNames,
              ),
          newCases,
        ),
        expr.span,
      );
    case SQuotKind(:final carrier, :final relation):
      return SExpr(
        SQuotKind(
          _substSurfaceFreeAt(
            carrier,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
          _substSurfaceFreeAt(
            relation,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
        ),
        expr.span,
      );
    case SQuotMkKind(:final arg):
      return SExpr(
        SQuotMkKind(
          _substSurfaceFreeAt(
            arg,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
        ),
        expr.span,
      );
    case SQuotLiftKind(:final fn, :final proof):
      return SExpr(
        SQuotLiftKind(
          _substSurfaceFreeAt(fn, replacements, bound, avoid, replacementNames),
          _substSurfaceFreeAt(
            proof,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
        ),
        expr.span,
      );
    case SQuotSoundKind(:final proof):
      return SExpr(
        SQuotSoundKind(
          _substSurfaceFreeAt(
            proof,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
        ),
        expr.span,
      );
    case SQuotIndKind(:final proof):
      return SExpr(
        SQuotIndKind(
          _substSurfaceFreeAt(
            proof,
            replacements,
            bound,
            avoid,
            replacementNames,
          ),
        ),
        expr.span,
      );
    case SCalcKind(:final steps):
      return SExpr(
        SCalcKind([
          for (final step in steps)
            SCalcStep(
              _substSurfaceFreeAt(
                step.lhs,
                replacements,
                bound,
                avoid,
                replacementNames,
              ),
              _substSurfaceFreeAt(
                step.rhs,
                replacements,
                bound,
                avoid,
                replacementNames,
              ),
              _substSurfaceFreeAt(
                step.proof,
                replacements,
                bound,
                avoid,
                replacementNames,
              ),
              step.span,
            ),
        ]),
        expr.span,
      );
    case SIntersectionKind(:final constraints):
      return SExpr(
        SIntersectionKind([
          for (final constraint in constraints)
            _substSurfaceFreeAt(
              constraint,
              replacements,
              bound,
              avoid,
              replacementNames,
            ),
        ]),
        expr.span,
      );
    case SByKind():
      return expr;
  }
}

/// Elaborate a general typed measure into nested `Acc.rect` recursors over
/// the component carriers and relations.
///
/// The motive at level j carries the explicit accessibility binder, the full
/// value-parameter telescope, the equality equations for the earlier
/// components, and the equality for component j, and returns the declared
/// result type under the telescope. Recursive calls are rewritten to the
/// induction hypothesis for the first component whose substituted measure
/// differs from the current one; earlier equality proofs are the current
/// step's equations, and the decrease proof is transported along the
/// current component's equation with `Eq.rec`.
_EncodedFun _encodeGeneralWfFun(
  TopEnv topEnv,
  SFunKind kind,
  TypedMeasure typed, {
  _InstanceMethodScope? instanceScope,
}) {
  final instanceSelfSpans = instanceScope?.selfSpans;
  final instanceClassName = instanceScope?.className;
  final outerBinders = <String>{
    for (final b in typed.declarationScope.binders)
      if (b.kind == MeasureBinderKind.localBinder) b.name,
  };
  final proofBlock = kind.decreasingBy;
  final proofByKind =
      proofBlock != null && proofBlock.kind is SByKind
          ? proofBlock.kind as SByKind
          : null;
  if (proofBlock != null && proofByKind != null && proofByKind.hasArmLabels) {
    _validateDecreasingByLabelsBasic(kind.name, proofByKind, proofBlock);
  }
  if (typed.resultSort is! VType ||
      !levelEq(normalizeLevel((typed.resultSort as VType).level), lZero)) {
    throw const _MeasureEncodingUnsupported(
      'the general encoder supports result types that fit the Type 0 '
      'Acc.rect motive',
    );
  }
  final returnType =
      instanceSelfSpans == null
          ? kind.returnType
          : _instanceAnalysisExpr(
            kind.returnType,
            methodName: kind.name,
            className: instanceClassName,
            selfSpans: instanceSelfSpans,
          );
  if (_hasRecursiveReference(returnType, {kind.name})) {
    throw const _MeasureEncodingUnsupported(
      'a recursive call in the return type is not supported',
    );
  }
  final comps = <_WfComponent>[];
  for (final c in typed.components) {
    final carrier = c.carrierExpr;
    if (carrier == null) {
      throw _MeasureEncodingUnsupported(
        'the carrier type of measure component ${c.index + 1} cannot be '
        'encoded: ${c.carrierError ?? 'unsupported carrier type form'}',
      );
    }
    final relation =
        c.natDefault ? _encId(c.relationName ?? 'ltRel') : c.relationExpr!;
    final proof = c.natDefault ? _encId(c.proofName ?? 'natWf') : c.proofExpr!;
    final autoNat =
        c.natDefault ||
        (_isLtRelIdent(relation) && _isNatCarrierSurface(carrier));
    comps.add(
      _WfComponent(
        index: c.index,
        measureExpr: c.measureExpr,
        carrier: carrier,
        relation: relation,
        proof: proof,
        natDefault: c.natDefault,
        autoNat: autoNat,
      ),
    );
  }
  final paramNames = [for (final p in kind.params) p.$1];
  final paramTypes = [for (final p in kind.params) p.$2];
  final used = <String>{
    ..._surfaceNames(kind.body),
    ..._surfaceNames(kind.returnType),
    for (final p in kind.params) ..._surfaceNames(p.$2),
    ...paramNames,
    for (final tp in kind.typeParams) tp.name,
    ...kind.levelParams,
    for (final c in comps) ..._surfaceNames(c.measureExpr),
    for (final c in comps) ..._surfaceNames(c.carrier),
    for (final c in comps) ..._surfaceNames(c.relation),
    for (final c in comps) ..._surfaceNames(c.proof),
    ...outerBinders,
  };
  final fresh = _WfFresh(used);
  final k = comps.length;
  final xNames = [for (var j = 0; j < k; j++) fresh.fresh('__wf_x')];
  final accNames = [for (var j = 0; j < k; j++) fresh.fresh('__wf_acc')];
  final ihNames = [for (var j = 0; j < k; j++) fresh.fresh('__wf_ih')];
  final qNames = [for (var j = 0; j < k; j++) fresh.fresh('__wf_q')];
  final vNames = [for (var j = 0; j < k; j++) fresh.fresh('__wf_v')];
  final yNames = [for (var j = 0; j < k; j++) fresh.fresh('__wf_y')];
  final eqNames = [for (var j = 0; j < k; j++) fresh.fresh('__wf_eq')];

  final rewriter = _GeneralWfEncodingRewriter(
    topEnv: topEnv,
    kind: kind,
    components: comps,
    paramNames: paramNames,
    paramTypes: paramTypes,
    ihNames: ihNames,
    eqNames: eqNames,
    xNames: xNames,
    proofBlock: proofBlock,
    proofByKind: proofByKind,
    fresh: fresh,
    instanceSelfSpans: instanceSelfSpans,
    instanceClassName: instanceClassName,
    outerBinders: outerBinders,
  );
  final rewrittenBody =
      k == 1
          ? rewriter.rewriteWithEqInMatchArms(kind.body)
          : rewriter.rewrite(kind.body);
  if (proofBlock != null) {
    if (proofByKind != null && proofByKind.hasArmLabels) {
      _validateDecreasingByLabelsAgainstCount(
        kind.name,
        proofByKind,
        proofBlock,
        rewriter.callSites,
      );
    } else if (rewriter.callSites != 1) {
      throw _MeasureEncodingUnsupported(
        'the decreasing_by block supports one recursive call site; '
        '${rewriter.callSites} found',
      );
    }
  }
  for (final c in comps) {
    if (c.natDefault) {
      for (final name in const ['ltRel', 'natWf']) {
        if (topEnv.spanOf(name) == null) {
          throw DecreasesLibraryMissing(kind.name, name, c.measureExpr.span);
        }
      }
    }
  }
  for (final lemma in rewriter.usedNatLemmas) {
    if (topEnv.spanOf(lemma) == null) {
      throw DecreasesLibraryMissing(
        kind.name,
        lemma,
        comps.first.measureExpr.span,
      );
    }
  }

  SExpr piParams(SExpr result) {
    var term = result;
    for (var i = paramNames.length - 1; i >= 0; i--) {
      term = _encPi(paramNames[i], paramTypes[i], term);
    }
    return term;
  }

  SExpr arrowChain(List<SExpr> domains, SExpr result) {
    var term = result;
    for (var i = domains.length - 1; i >= 0; i--) {
      term = _encArrow(domains[i], term);
    }
    return term;
  }

  SExpr levelMotive(int level) {
    final comp = comps[level];
    final domains = <SExpr>[
      for (var l = 0; l < level; l++)
        _encEqSurface(
          comps[l].carrier,
          comps[l].measureExpr,
          _encId(xNames[l]),
        ),
      _encEqSurface(comp.carrier, comp.measureExpr, _encId(qNames[level])),
    ];
    return _encLam(
      qNames[level],
      comp.carrier,
      _encLam(
        vNames[level],
        _encApply(_encId('Acc'), [
          comp.carrier,
          comp.relation,
          _encId(qNames[level]),
        ]),
        piParams(arrowChain(domains, kind.returnType)),
      ),
    );
  }

  SExpr levelAccessorType(int level) {
    final comp = comps[level];
    return _encPi(
      yNames[level],
      comp.carrier,
      _encArrow(
        _wfRelApply(comp, _encId(yNames[level]), _encId(xNames[level])),
        _encApply(_encId('Acc'), [
          comp.carrier,
          comp.relation,
          _encId(yNames[level]),
        ]),
      ),
    );
  }

  SExpr levelIhType(int level) {
    final comp = comps[level];
    final domains = <SExpr>[
      for (var l = 0; l < level; l++)
        _encEqSurface(
          comps[l].carrier,
          comps[l].measureExpr,
          _encId(xNames[l]),
        ),
      _encEqSurface(comp.carrier, comp.measureExpr, _encId(yNames[level])),
    ];
    return _encPi(
      yNames[level],
      comp.carrier,
      _encArrow(
        _wfRelApply(comp, _encId(yNames[level]), _encId(xNames[level])),
        piParams(arrowChain(domains, kind.returnType)),
      ),
    );
  }

  SExpr buildLevel(int level) {
    final comp = comps[level];
    SExpr stepBody;
    if (level == k - 1) {
      stepBody = rewrittenBody;
    } else {
      final inner = buildLevel(level + 1);
      stepBody = inner;
    }
    var step = stepBody;
    final eqAlreadyBound =
        k == 1 && rewriter.eqBindersInMatchArms && level == 0;
    if (!eqAlreadyBound) {
      for (var l = level; l >= 0; l--) {
        final eqType = _encEqSurface(
          comps[l].carrier,
          comps[l].measureExpr,
          _encId(xNames[l]),
        );
        step = _encLam(eqNames[l], eqType, step);
      }
    }
    for (var i = paramNames.length - 1; i >= 0; i--) {
      step = _encLam(paramNames[i], paramTypes[i], step);
    }
    step = _encLam(ihNames[level], levelIhType(level), step);
    step = _encLam(accNames[level], levelAccessorType(level), step);
    step = _encLam(xNames[level], comp.carrier, step);

    final index = comp.measureExpr;
    final proofFn = fresh.fresh('__wf_proof');
    final proofX = fresh.fresh('__wf_px');
    final proofType = _encPi(
      proofX,
      comp.carrier,
      _encApply(_encId('Acc'), [comp.carrier, comp.relation, _encId(proofX)]),
    );
    final wfArg = _encApply(
      _encLam(proofFn, proofType, _encApply(_encId(proofFn), [index])),
      [comp.proof],
    );
    final args = <SExpr>[
      for (final name in paramNames) _encId(name),
      for (var l = 0; l < level; l++) _encId(eqNames[l]),
      _encId('refl'),
    ];
    return _encApply(_encDot('Acc', 'rect'), [
      comp.carrier,
      comp.relation,
      levelMotive(level),
      index,
      step,
      wfArg,
      ...args,
    ]);
  }

  final wrapper = buildLevel(0);
  return (
    kind: SFunKind(
      kind.name,
      kind.typeParams,
      kind.params,
      kind.returnType,
      wrapper,
      isOpaque: kind.isOpaque,
      paramSpans: kind.paramSpans,
      levelParams: kind.levelParams,
    ),
    obligations: rewriter.callObligations,
    encoding: 'well-founded',
    nestedMeasuredMatch: false,
  );
}

bool _isNatCarrierSurface(SExpr carrier) {
  final k = carrier.kind;
  return k is SIdentKind && k.name == 'Nat';
}

final class _GeneralLexState {
  final Map<String, SExpr> current;
  final Map<String, List<String>> ancestors;
  final Map<String, String> binderComponent;
  final Set<String> bound;

  const _GeneralLexState({
    required this.current,
    required this.ancestors,
    required this.binderComponent,
    required this.bound,
  });

  _GeneralLexState copyWith({
    Map<String, SExpr>? current,
    Map<String, List<String>>? ancestors,
    Map<String, String>? binderComponent,
    Set<String>? bound,
  }) => _GeneralLexState(
    current: current ?? this.current,
    ancestors: ancestors ?? this.ancestors,
    binderComponent: binderComponent ?? this.binderComponent,
    bound: bound ?? this.bound,
  );
}

/// Rewrites a plain k-ary `Nat` lexicographic body for the static nested
/// `Acc.rect` encoding. Recursive calls select the induction hypothesis for
/// the first component whose argument is a strict sub-term of the current
/// component; earlier components must be passed unchanged.
final class _GeneralLexEncodingRewriter {
  final SFunKind kind;
  final List<String> componentNames;
  final Map<String, int> componentLevel;
  final List<List<String>> levelArgParamNames;
  final List<String> ihNames;
  final Set<String> initialBound;
  final _InstanceMethodScope? instanceScope;

  _GeneralLexEncodingRewriter({
    required this.kind,
    required this.componentNames,
    required this.componentLevel,
    required this.levelArgParamNames,
    required this.ihNames,
    required this.initialBound,
    this.instanceScope,
  });

  SExpr rewrite(SExpr body, Map<String, SExpr> initialCurrent) => _walk(
    body,
    _GeneralLexState(
      current: initialCurrent,
      ancestors: const <String, List<String>>{},
      binderComponent: const <String, String>{},
      bound: initialBound,
    ),
  );

  _GeneralLexState _bind(_GeneralLexState state, String name) {
    if (name == '_') return state;
    final ancestors = <String, List<String>>{
      for (final entry in state.ancestors.entries)
        entry.key: [
          for (final b in entry.value)
            if (b != name) b,
        ],
    };
    final binderComponent = {...state.binderComponent}..remove(name);
    return state.copyWith(
      ancestors: ancestors,
      binderComponent: binderComponent,
      bound: {...state.bound, name},
    );
  }

  SExpr _walk(SExpr expr, _GeneralLexState state) {
    switch (expr.kind) {
      case SIdentKind(:final name):
        if (state.bound.contains(name)) return expr;
        return state.current[name] ?? expr;
      case SLevelAppKind(:final target, :final levels):
        return SExpr(SLevelAppKind(_walk(target, state), levels), expr.span);
      case STypeKind():
      case SPropKind():
      case SSPropKind():
        return expr;
      case SDotKind(:final qualifier, :final name):
        return SExpr(SDotKind(_walk(qualifier, state), name), expr.span);
      case SAppKind():
        final (head, args) = _flattenApp(expr);
        return _walkApp(head, args, state, expr.span);
      case SEqKind(:final lhs, :final rhs):
        return SExpr(SEqKind(_walk(lhs, state), _walk(rhs, state)), expr.span);
      case SAppendKind(:final lhs, :final rhs):
        return SExpr(
          SAppendKind(_walk(lhs, state), _walk(rhs, state)),
          expr.span,
        );
      case SLamKind(
        :final param,
        :final domain,
        :final body,
        :final icit,
        :final paramSpan,
      ):
        final newDomain = domain == null ? null : _walk(domain, state);
        return SExpr(
          SLamKind(
            param,
            newDomain,
            _walk(body, _bind(state, param)),
            icit: icit,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SPiKind(
        :final param,
        :final domain,
        :final codomain,
        :final icit,
        :final paramSpan,
      ):
        final newDomain = _walk(domain, state);
        final newCodomain =
            param == null
                ? _walk(codomain, state)
                : _walk(codomain, _bind(state, param));
        return SExpr(
          SPiKind(
            param,
            newDomain,
            newCodomain,
            icit: icit,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SLetKind(
        :final param,
        :final domain,
        :final bound,
        :final body,
        :final isRec,
        :final paramSpan,
      ):
        final newDomain = domain == null ? null : _walk(domain, state);
        final boundState = isRec ? _bind(state, param) : state;
        final newBound = _walk(bound, boundState);
        return SExpr(
          SLetKind(
            param,
            newDomain,
            newBound,
            _walk(body, _bind(state, param)),
            isRec: isRec,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        return _walkMatch(scrutinee, motive, cases, state, expr.span);
      case SQuotKind(:final carrier, :final relation):
        return SExpr(
          SQuotKind(_walk(carrier, state), _walk(relation, state)),
          expr.span,
        );
      case SQuotMkKind(:final arg):
        return SExpr(SQuotMkKind(_walk(arg, state)), expr.span);
      case SQuotLiftKind(:final fn, :final proof):
        return SExpr(
          SQuotLiftKind(_walk(fn, state), _walk(proof, state)),
          expr.span,
        );
      case SQuotSoundKind(:final proof):
        return SExpr(SQuotSoundKind(_walk(proof, state)), expr.span);
      case SQuotIndKind(:final proof):
        return SExpr(SQuotIndKind(_walk(proof, state)), expr.span);
      case SCalcHoleKind():
        return expr;
      case SCalcKind(:final steps):
        return SExpr(
          SCalcKind([
            for (final step in steps)
              SCalcStep(
                _walk(step.lhs, state),
                _walk(step.rhs, state),
                _walk(step.proof, state),
                step.span,
              ),
          ]),
          expr.span,
        );
      case SIntersectionKind(:final constraints):
        return SExpr(
          SIntersectionKind([
            for (final constraint in constraints) _walk(constraint, state),
          ]),
          expr.span,
        );
      case SByKind():
        throw const _MeasureEncodingUnsupported(
          'the lexicographic encoder does not rewrite a `by` block',
        );
    }
  }

  SExpr _walkMatch(
    SExpr scrutinee,
    SExpr? motive,
    List<SMatchCaseArm> cases,
    _GeneralLexState state,
    DoxaSpan span,
  ) {
    final sk = scrutinee.kind;
    if (sk is SIdentKind) {
      final name = sk.name;
      if (!state.bound.contains(name) && componentLevel.containsKey(name)) {
        return _walkComponentMatch(
          name,
          scrutineeName: name,
          direct: true,
          scrutinee: scrutinee,
          motive: motive,
          cases: cases,
          state: state,
          span: span,
        );
      }
      final target = state.binderComponent[name];
      if (target != null) {
        return _walkComponentMatch(
          target,
          scrutineeName: name,
          direct: false,
          scrutinee: scrutinee,
          motive: motive,
          cases: cases,
          state: state,
          span: span,
        );
      }
    }
    final newScrutinee = _walk(scrutinee, state);
    final newMotive = motive == null ? null : _walk(motive, state);
    final newCases = <SMatchCaseArm>[];
    for (final arm in cases) {
      switch (arm) {
        case SMatchCase(
          :final ctor,
          :final binders,
          :final body,
          span: final armSpan,
        ):
          var armState = state;
          for (final binder in binders) {
            armState = _bind(armState, binder);
          }
          newCases.add(
            SMatchCase(ctor, binders, _walk(body, armState), armSpan),
          );
        case SWildcardCase(:final body, span: final armSpan):
          newCases.add(SWildcardCase(_walk(body, state), armSpan));
      }
    }
    return SExpr(SMatchKind(newScrutinee, newMotive, newCases), span);
  }

  SExpr _walkComponentMatch(
    String component, {
    required String scrutineeName,
    required bool direct,
    required SExpr scrutinee,
    required SExpr? motive,
    required List<SMatchCaseArm> cases,
    required _GeneralLexState state,
    required DoxaSpan span,
  }) {
    final newScrutinee = direct ? state.current[component]! : scrutinee;
    final newMotive = motive == null ? null : _walk(motive, state);
    final newCases = <SMatchCaseArm>[];
    for (final arm in cases) {
      switch (arm) {
        case SMatchCase(
          :final ctor,
          :final binders,
          :final body,
          span: final armSpan,
        ):
          if (ctor == 'zero' && binders.isEmpty) {
            final next = _refineZero(state, component, scrutineeName, direct);
            newCases.add(SMatchCase(ctor, binders, _walk(body, next), armSpan));
          } else if (ctor == 'succ' && binders.length == 1) {
            final binder = binders.single;
            if (binder == '_') {
              newCases.add(
                SMatchCase(ctor, binders, _walk(body, state), armSpan),
              );
            } else {
              final next = _refineSucc(
                state,
                component,
                scrutineeName,
                binder,
                direct,
              );
              newCases.add(
                SMatchCase(ctor, binders, _walk(body, next), armSpan),
              );
            }
          } else if (ctor == 'zero' || ctor == 'succ') {
            throw _MeasureEncodingUnsupported(
              'the lexicographic encoder cannot refine the `$ctor` arm of '
              'component `$component`',
            );
          } else {
            throw _MeasureEncodingUnsupported(
              'the lexicographic encoder supports Nat matches on component '
              '`$component`, not `$ctor`',
            );
          }
        case SWildcardCase(:final body, span: final armSpan):
          newCases.add(SWildcardCase(_walk(body, state), armSpan));
      }
    }
    return SExpr(SMatchKind(newScrutinee, newMotive, newCases), span);
  }

  _GeneralLexState _refineZero(
    _GeneralLexState state,
    String component,
    String scrutineeName,
    bool direct,
  ) {
    final form = _encId('zero');
    if (direct) {
      final oldAncestors = state.ancestors[component] ?? const <String>[];
      final binderComponent = {...state.binderComponent};
      for (final binder in oldAncestors) {
        binderComponent.remove(binder);
      }
      return state.copyWith(
        current: {...state.current, component: form},
        ancestors: {...state.ancestors, component: const <String>[]},
        binderComponent: binderComponent,
      );
    }
    return state.copyWith(
      current: {
        ...state.current,
        component: _substSurfaceIdent(
          state.current[component]!,
          scrutineeName,
          form,
        ),
      },
    );
  }

  _GeneralLexState _refineSucc(
    _GeneralLexState state,
    String component,
    String scrutineeName,
    String binder,
    bool direct,
  ) {
    final form = _encApply(_encId('succ'), [_encId(binder)]);
    final next = _bind(state, binder);
    if (direct) {
      final oldAncestors = next.ancestors[component] ?? const <String>[];
      final binderComponent = {...next.binderComponent};
      for (final old in oldAncestors) {
        binderComponent.remove(old);
      }
      binderComponent[binder] = component;
      return next.copyWith(
        current: {...next.current, component: form},
        ancestors: {
          ...next.ancestors,
          component: [binder],
        },
        binderComponent: binderComponent,
      );
    }
    final current = _substSurfaceIdent(
      next.current[component]!,
      scrutineeName,
      form,
    );
    final ancestors = [
      ...(next.ancestors[component] ?? const <String>[]),
      binder,
    ];
    return next.copyWith(
      current: {...next.current, component: current},
      ancestors: {...next.ancestors, component: ancestors},
      binderComponent: {...next.binderComponent, binder: component},
    );
  }

  bool _isSelfHead(SExpr head, _GeneralLexState state, DoxaSpan callSpan) {
    final scope = instanceScope;
    if (scope == null) {
      final headKind = head.kind;
      return headKind is SIdentKind &&
          headKind.name == kind.name &&
          !state.bound.contains(kind.name);
    }
    var current = head;
    if (current.kind is SLevelAppKind) {
      current = (current.kind as SLevelAppKind).target;
    }
    if (!_isInstanceSelfHeadShape(current, kind.name, scope.className)) {
      return false;
    }
    final recorded =
        scope.selfSpans.contains(head.span) ||
        scope.selfSpans.contains(current.span) ||
        scope.selfSpans.contains(callSpan);
    if (!recorded) return false;
    if (current.kind is SIdentKind &&
        state.bound.contains((current.kind as SIdentKind).name)) {
      return false;
    }
    return true;
  }

  SExpr _walkApp(
    SExpr head,
    List<SExpr> args,
    _GeneralLexState state,
    DoxaSpan callSpan,
  ) {
    final isSelf = _isSelfHead(head, state, callSpan);
    if (!isSelf) {
      return _encApply(_walk(head, state), [
        for (final arg in args) _walk(arg, state),
      ]);
    }
    final explicitTypes = _explicitTypeParamCount(kind);
    if (explicitTypes > 0 &&
        args.length == explicitTypes + kind.params.length) {
      throw const _MeasureEncodingUnsupported(
        'explicit type arguments are not supported in a lexicographic measure',
      );
    }
    if (args.length != kind.params.length) {
      throw const _MeasureEncodingUnsupported(
        'the recursive call does not pass every value parameter',
      );
    }
    final paramArgs = <String, SExpr>{
      for (var i = 0; i < kind.params.length; i++) kind.params[i].$1: args[i],
    };
    int? decreasedLevel;
    for (var j = 0; j < componentNames.length; j++) {
      final component = componentNames[j];
      final arg = paramArgs[component]!;
      final argKind = arg.kind;
      if (argKind is SIdentKind) {
        final name = argKind.name;
        if (name == component && !state.bound.contains(component)) continue;
        final ancestors = state.ancestors[component] ?? const <String>[];
        if (ancestors.contains(name)) {
          decreasedLevel = j;
          break;
        }
      }
      throw _MeasureEncodingUnsupported(
        'the lexicographic encoder cannot classify the `$component` '
        'argument of this recursive call',
      );
    }
    if (decreasedLevel == null) {
      throw const _MeasureEncodingUnsupported(
        'the lexicographic encoder found no decreasing component',
      );
    }
    final rewrittenArgs = [for (final arg in args) _walk(arg, state)];
    final rewrittenByParam = <String, SExpr>{
      for (var i = 0; i < kind.params.length; i++)
        kind.params[i].$1: rewrittenArgs[i],
    };
    final component = componentNames[decreasedLevel];
    final binder = (paramArgs[component]!.kind as SIdentKind).name;
    final ancestors = state.ancestors[component]!;
    final proof = _generalLtProof(binder, ancestors);
    final indexArg = rewrittenByParam[component]!;
    final remaining = [
      for (final p in levelArgParamNames[decreasedLevel]) rewrittenByParam[p]!,
    ];
    return _encApply(_encId(ihNames[decreasedLevel]), [
      indexArg,
      proof,
      ...remaining,
    ]);
  }

  SExpr _generalLtProof(String binder, List<String> ancestors) {
    final index = ancestors.indexOf(binder);
    if (index < 0) {
      throw _MeasureEncodingUnsupported(
        'the lexicographic encoder cannot build a decrease proof for `$binder`',
      );
    }
    final depth = index + 1;
    final call = _encId(binder);
    var proof = _encApply(_encId('ltSucc'), [call]);
    var target = _encApply(_encId('succ'), [call]);
    for (var k = 1; k < depth; k++) {
      final next = _encApply(_encId('succ'), [target]);
      proof = _encApply(_encId('ltTrans'), [
        call,
        target,
        next,
        proof,
        _encApply(_encId('ltSucc'), [target]),
      ]);
      target = next;
    }
    return proof;
  }
}

/// The motive and binder names of the inner recursor over the second measure.
final class _LexInnerParts {
  final SExpr motive;
  final SExpr accessorType;
  final SExpr ihType;
  final String qName;
  final String acc2Name;
  final String ih2Name;

  const _LexInnerParts({
    required this.motive,
    required this.accessorType,
    required this.ihType,
    required this.qName,
    required this.acc2Name,
    required this.ih2Name,
  });
}

/// The rewrite state for a two-measure lexicographic body.
final class _LexState {
  final SExpr first;
  final SExpr second;
  final List<String> firstAncestors;
  final List<String> secondAncestors;
  final SExpr? firstBranchBody;
  final int firstBranchId;
  final bool firstMatched;
  final bool secondMatched;
  final Set<String> bound;

  const _LexState({
    required this.first,
    required this.second,
    required this.firstAncestors,
    required this.secondAncestors,
    required this.firstBranchBody,
    required this.firstBranchId,
    required this.firstMatched,
    required this.secondMatched,
    required this.bound,
  });

  _LexState copyWith({
    SExpr? first,
    SExpr? second,
    List<String>? firstAncestors,
    List<String>? secondAncestors,
    SExpr? firstBranchBody,
    int? firstBranchId,
    bool? firstMatched,
    bool? secondMatched,
    Set<String>? bound,
  }) => _LexState(
    first: first ?? this.first,
    second: second ?? this.second,
    firstAncestors: firstAncestors ?? this.firstAncestors,
    secondAncestors: secondAncestors ?? this.secondAncestors,
    firstBranchBody: firstBranchBody ?? this.firstBranchBody,
    firstBranchId: firstBranchId ?? this.firstBranchId,
    firstMatched: firstMatched ?? this.firstMatched,
    secondMatched: secondMatched ?? this.secondMatched,
    bound: bound ?? this.bound,
  );
}

/// Rewrites a two-measure body into the nested `Acc.rect` scheme.
///
/// The outer context ([innerIh] null) replaces an equal-first call with a
/// fresh inner recursor at the smaller second argument. The inner context
/// ([innerIh] set) uses the inner induction hypothesis.
final class _LexEncodingRewriter {
  final String funName;
  final String firstParam;
  final String secondParam;
  final SExpr firstIndex;
  final SExpr secondIndex;
  final String outerIh;
  final String? innerIh;
  final _LexInnerParts? innerParts;
  final _InstanceMethodScope? instanceScope;

  final Map<int, SExpr> _innerStepCache = <int, SExpr>{};
  int _nextBranchId = 1;

  _LexEncodingRewriter({
    required this.funName,
    required this.firstParam,
    required this.secondParam,
    required this.firstIndex,
    required this.secondIndex,
    required this.outerIh,
    required this.innerIh,
    required this.innerParts,
    this.instanceScope,
  });

  SExpr rewrite(SExpr body) => _walk(
    body,
    _LexState(
      first: firstIndex,
      second: secondIndex,
      firstAncestors: const <String>[],
      secondAncestors: const <String>[],
      firstBranchBody: null,
      firstBranchId: 0,
      firstMatched: false,
      secondMatched: false,
      bound: const <String>{},
    ),
  );

  _LexState _bind(_LexState state, String name) {
    if (name == '_') return state;
    return state.copyWith(bound: {...state.bound, name});
  }

  bool _isSelfHead(SExpr head, _LexState state, DoxaSpan callSpan) {
    final scope = instanceScope;
    if (scope == null) {
      final kind = head.kind;
      return kind is SIdentKind &&
          kind.name == funName &&
          !state.bound.contains(funName);
    }
    var current = head;
    if (current.kind is SLevelAppKind) {
      current = (current.kind as SLevelAppKind).target;
    }
    if (!_isInstanceSelfHeadShape(current, funName, scope.className)) {
      return false;
    }
    final recorded =
        scope.selfSpans.contains(head.span) ||
        scope.selfSpans.contains(current.span) ||
        scope.selfSpans.contains(callSpan);
    if (!recorded) return false;
    if (current.kind is SIdentKind &&
        state.bound.contains((current.kind as SIdentKind).name)) {
      return false;
    }
    return true;
  }

  SExpr _walk(SExpr expr, _LexState state) {
    switch (expr.kind) {
      case SIdentKind(:final name):
        if (state.bound.contains(name)) return expr;
        if (name == firstParam) return state.first;
        if (name == secondParam) return state.second;
        return expr;
      case SLevelAppKind(:final target, :final levels):
        return SExpr(SLevelAppKind(_walk(target, state), levels), expr.span);
      case STypeKind():
      case SPropKind():
      case SSPropKind():
        return expr;
      case SDotKind(:final qualifier, :final name):
        return SExpr(SDotKind(_walk(qualifier, state), name), expr.span);
      case SAppKind():
        final (head, args) = _flattenApp(expr);
        if (_isSelfHead(head, state, expr.span)) {
          return _walkCall(args, state);
        }
        return _encApply(_walk(head, state), [
          for (final arg in args) _walk(arg, state),
        ]);
      case SEqKind(:final lhs, :final rhs):
        return SExpr(SEqKind(_walk(lhs, state), _walk(rhs, state)), expr.span);
      case SAppendKind(:final lhs, :final rhs):
        return SExpr(
          SAppendKind(_walk(lhs, state), _walk(rhs, state)),
          expr.span,
        );
      case SLamKind(
        :final param,
        :final domain,
        :final body,
        :final icit,
        :final paramSpan,
      ):
        final newDomain = domain == null ? null : _walk(domain, state);
        return SExpr(
          SLamKind(
            param,
            newDomain,
            _walk(body, _bind(state, param)),
            icit: icit,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SPiKind(
        :final param,
        :final domain,
        :final codomain,
        :final icit,
        :final paramSpan,
      ):
        final newDomain = _walk(domain, state);
        final newCodomain =
            param == null
                ? _walk(codomain, state)
                : _walk(codomain, _bind(state, param));
        return SExpr(
          SPiKind(
            param,
            newDomain,
            newCodomain,
            icit: icit,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SLetKind(
        :final param,
        :final domain,
        :final bound,
        :final body,
        :final isRec,
        :final paramSpan,
      ):
        final newDomain = domain == null ? null : _walk(domain, state);
        final boundState = isRec ? _bind(state, param) : state;
        final newBound = _walk(bound, boundState);
        return SExpr(
          SLetKind(
            param,
            newDomain,
            newBound,
            _walk(body, _bind(state, param)),
            isRec: isRec,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        return _walkMatch(scrutinee, motive, cases, state, expr.span);
      case SQuotKind(:final carrier, :final relation):
        return SExpr(
          SQuotKind(_walk(carrier, state), _walk(relation, state)),
          expr.span,
        );
      case SQuotMkKind(:final arg):
        return SExpr(SQuotMkKind(_walk(arg, state)), expr.span);
      case SQuotLiftKind(:final fn, :final proof):
        return SExpr(
          SQuotLiftKind(_walk(fn, state), _walk(proof, state)),
          expr.span,
        );
      case SQuotSoundKind(:final proof):
        return SExpr(SQuotSoundKind(_walk(proof, state)), expr.span);
      case SQuotIndKind(:final proof):
        return SExpr(SQuotIndKind(_walk(proof, state)), expr.span);
      case SCalcHoleKind():
        return expr;
      case SCalcKind(:final steps):
        return SExpr(
          SCalcKind([
            for (final step in steps)
              SCalcStep(
                _walk(step.lhs, state),
                _walk(step.rhs, state),
                _walk(step.proof, state),
                step.span,
              ),
          ]),
          expr.span,
        );
      case SIntersectionKind(:final constraints):
        return SExpr(
          SIntersectionKind([
            for (final constraint in constraints) _walk(constraint, state),
          ]),
          expr.span,
        );
      case SByKind():
        throw const _MeasureEncodingUnsupported(
          'the lexicographic encoder does not rewrite a `by` block',
        );
    }
  }

  SExpr _walkMatch(
    SExpr scrutinee,
    SExpr? motive,
    List<SMatchCaseArm> cases,
    _LexState state,
    DoxaSpan span,
  ) {
    final sKind = scrutinee.kind;
    if (sKind is SIdentKind && !state.bound.contains(sKind.name)) {
      if (sKind.name == firstParam) {
        if (state.firstMatched) {
          throw const _MeasureEncodingUnsupported(
            'the lexicographic encoder supports one first-measure match',
          );
        }
        return _walkMeasureMatch(
          scrutinee: state.first,
          motive: motive,
          cases: cases,
          state: state,
          span: span,
          first: true,
        );
      }
      if (sKind.name == secondParam) {
        if (state.secondMatched) {
          throw const _MeasureEncodingUnsupported(
            'the lexicographic encoder supports one second-measure match',
          );
        }
        return _walkMeasureMatch(
          scrutinee: state.second,
          motive: motive,
          cases: cases,
          state: state,
          span: span,
          first: false,
        );
      }
      if (state.firstAncestors.contains(sKind.name) ||
          state.secondAncestors.contains(sKind.name)) {
        throw const _MeasureEncodingUnsupported(
          'the lexicographic encoder supports one match per measure component',
        );
      }
    }
    final newScrutinee = _walk(scrutinee, state);
    final newMotive = motive == null ? null : _walk(motive, state);
    final newCases = <SMatchCaseArm>[];
    for (final arm in cases) {
      switch (arm) {
        case SMatchCase(:final ctor, :final binders, :final body, :final span):
          var armState = state;
          for (final binder in binders) {
            armState = _bind(armState, binder);
          }
          newCases.add(SMatchCase(ctor, binders, _walk(body, armState), span));
        case SWildcardCase(:final body, :final span):
          newCases.add(SWildcardCase(_walk(body, state), span));
      }
    }
    return SExpr(SMatchKind(newScrutinee, newMotive, newCases), span);
  }

  SExpr _walkMeasureMatch({
    required SExpr scrutinee,
    required SExpr? motive,
    required List<SMatchCaseArm> cases,
    required _LexState state,
    required DoxaSpan span,
    required bool first,
  }) {
    final newMotive = motive == null ? null : _walk(motive, state);
    final newCases = <SMatchCaseArm>[];
    for (final arm in cases) {
      switch (arm) {
        case SMatchCase(:final ctor, :final binders, :final body, :final span):
          if (ctor == 'zero' && binders.isEmpty) {
            final next =
                first
                    ? state.copyWith(
                      first: _encId('zero'),
                      firstAncestors: const <String>[],
                      firstBranchBody: body,
                      firstBranchId: _nextBranchId++,
                      firstMatched: true,
                    )
                    : state.copyWith(
                      second: _encId('zero'),
                      secondAncestors: const <String>[],
                      secondMatched: true,
                    );
            newCases.add(SMatchCase(ctor, binders, _walk(body, next), span));
          } else if (ctor == 'succ' && binders.length == 1) {
            final binder = binders.single;
            if (binder == '_') {
              throw const _MeasureEncodingUnsupported(
                'the lexicographic encoder needs a named match binder',
              );
            }
            final next =
                first
                    ? state.copyWith(
                      first: _encApply(_encId('succ'), [_encId(binder)]),
                      firstAncestors: [...state.firstAncestors, binder],
                      firstBranchBody: body,
                      firstBranchId: _nextBranchId++,
                      firstMatched: true,
                      bound: {...state.bound, binder},
                    )
                    : state.copyWith(
                      second: _encApply(_encId('succ'), [_encId(binder)]),
                      secondAncestors: [...state.secondAncestors, binder],
                      secondMatched: true,
                      bound: {...state.bound, binder},
                    );
            newCases.add(SMatchCase(ctor, binders, _walk(body, next), span));
          } else {
            throw _MeasureEncodingUnsupported(
              'the lexicographic encoder supports the `zero` and `succ` arms '
              'of a Nat measure, not `$ctor`',
            );
          }
        case SWildcardCase():
          throw const _MeasureEncodingUnsupported(
            'the lexicographic encoder does not support a wildcard measure arm',
          );
      }
    }
    return SExpr(SMatchKind(scrutinee, newMotive, newCases), span);
  }

  SExpr _walkCall(List<SExpr> args, _LexState state) {
    if (args.length != 2) {
      throw const _MeasureEncodingUnsupported(
        'the lexicographic encoder supports calls with two arguments',
      );
    }
    final firstArg = args[0];
    final secondArg = args[1];
    final firstKind = firstArg.kind;
    if (firstKind is SIdentKind) {
      final name = firstKind.name;
      if (name == firstParam && !state.bound.contains(name)) {
        final secondKind = secondArg.kind;
        if (secondKind is! SIdentKind ||
            state.secondAncestors.isEmpty ||
            state.secondAncestors.last != secondKind.name) {
          throw const _MeasureEncodingUnsupported(
            'the second component of an equal-first call must be the deepest '
            'matched second-measure binder',
          );
        }
        if (innerIh != null) {
          return _encApply(_encId(innerIh!), [
            secondArg,
            _ltProof(secondKind.name, state.secondAncestors),
          ]);
        }
        final body = state.firstBranchBody;
        if (body == null) {
          throw const _MeasureEncodingUnsupported(
            'the equal-first call is not inside a first-measure branch',
          );
        }
        final innerStep = _innerStepFor(
          branchId: state.firstBranchId,
          body: body,
          firstValue: state.first,
          firstAncestors: state.firstAncestors,
          bound: state.bound,
        );
        return _innerWrapper(innerStep, secondArg);
      }
      if (state.firstAncestors.isNotEmpty &&
          state.firstAncestors.last == name) {
        return _encApply(_encId(outerIh), [
          firstArg,
          _ltProof(name, state.firstAncestors),
          _walk(secondArg, state),
        ]);
      }
    }
    throw _MeasureEncodingUnsupported(
      'the lexicographic encoder cannot classify this recursive call '
      '(${_measureText(firstArg)}; ${_measureText(secondArg)}; '
      'first ancestors ${state.firstAncestors.join(', ')}; '
      'second ancestors ${state.secondAncestors.join(', ')})',
    );
  }

  SExpr _ltProof(String binder, List<String> ancestors) {
    final depth = ancestors.indexOf(binder) + 1;
    if (depth <= 0 || depth != ancestors.length) {
      throw const _MeasureEncodingUnsupported(
        'the lexicographic encoder supports the deepest measured binder only',
      );
    }
    final call = _encId(binder);
    var proof = _encApply(_encId('ltSucc'), [call]);
    var target = _encApply(_encId('succ'), [call]);
    for (var k = 1; k < depth; k++) {
      final next = _encApply(_encId('succ'), [target]);
      proof = _encApply(_encId('ltTrans'), [
        call,
        target,
        next,
        proof,
        _encApply(_encId('ltSucc'), [target]),
      ]);
      target = next;
    }
    return proof;
  }

  SExpr _innerStepFor({
    required int branchId,
    required SExpr body,
    required SExpr firstValue,
    required List<String> firstAncestors,
    required Set<String> bound,
  }) {
    final cached = _innerStepCache[branchId];
    if (cached != null) return cached;
    final parts = innerParts;
    if (parts == null) {
      throw const _MeasureEncodingUnsupported(
        'the inner recursor is not available in this context',
      );
    }
    final inner = _LexEncodingRewriter(
      funName: funName,
      firstParam: firstParam,
      secondParam: secondParam,
      firstIndex: firstValue,
      secondIndex: _encId(parts.qName),
      outerIh: outerIh,
      innerIh: parts.ih2Name,
      innerParts: null,
      instanceScope: instanceScope,
    );
    final innerBody = inner._walk(
      body,
      _LexState(
        first: firstValue,
        second: _encId(parts.qName),
        firstAncestors: firstAncestors,
        secondAncestors: const <String>[],
        firstBranchBody: null,
        firstBranchId: 0,
        firstMatched: true,
        secondMatched: false,
        bound: {...bound, ...firstAncestors},
      ),
    );
    final step = _encLam(
      parts.qName,
      _encId('Nat'),
      _encLam(
        parts.acc2Name,
        parts.accessorType,
        _encLam(parts.ih2Name, parts.ihType, innerBody),
      ),
    );
    _innerStepCache[branchId] = step;
    return step;
  }

  SExpr _innerWrapper(SExpr innerStep, SExpr secondArg) {
    final parts = innerParts!;
    return _encApply(_encDot('Acc', 'rect'), [
      _encId('Nat'),
      _encId('ltRel'),
      parts.motive,
      secondArg,
      innerStep,
      _encApply(_encId('natWf'), [secondArg]),
    ]);
  }
}

/// A fresh identifier derived from [base], avoiding every name in [used].
String _freshSurfaceName(String base, Set<String> used) {
  var name = base;
  while (used.contains(name)) {
    name = '${name}_';
  }
  return name;
}

/// Collect every identifier occurrence and binder name in [expr].
Set<String> _surfaceNames(SExpr expr) {
  final names = <String>{};
  void walk(SExpr e) {
    switch (e.kind) {
      case SIdentKind(:final name):
        names.add(name);
      case SLevelAppKind(:final target):
        walk(target);
      case SDotKind(:final qualifier, :final name):
        names.add(name);
        walk(qualifier);
      case STypeKind():
      case SPropKind():
      case SSPropKind():
        return;
      case SAppKind(:final fn, :final arg):
        walk(fn);
        walk(arg);
      case SEqKind(:final lhs, :final rhs) ||
          SAppendKind(:final lhs, :final rhs):
        walk(lhs);
        walk(rhs);
      case SLamKind(:final param, :final domain, :final body):
        names.add(param);
        if (domain != null) walk(domain);
        walk(body);
      case SLetKind(:final param, :final domain, :final bound, :final body):
        names.add(param);
        if (domain != null) walk(domain);
        walk(bound);
        walk(body);
      case SPiKind(:final param, :final domain, :final codomain):
        if (param != null) names.add(param);
        walk(domain);
        walk(codomain);
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        walk(scrutinee);
        if (motive != null) walk(motive);
        for (final arm in cases) {
          switch (arm) {
            case SMatchCase(:final binders, :final body):
              names.addAll(binders);
              walk(body);
            case SWildcardCase(:final body):
              walk(body);
          }
        }
      case SQuotKind(:final carrier, :final relation):
        walk(carrier);
        walk(relation);
      case SQuotMkKind(:final arg):
        walk(arg);
      case SQuotLiftKind(:final fn, :final proof):
        walk(fn);
        walk(proof);
      case SQuotSoundKind(:final proof):
        walk(proof);
      case SQuotIndKind(:final proof):
        walk(proof);
      case SCalcHoleKind():
        return;
      case SCalcKind(:final steps):
        for (final step in steps) {
          walk(step.lhs);
          walk(step.rhs);
          walk(step.proof);
        }
      case SIntersectionKind(:final constraints):
        for (final constraint in constraints) {
          walk(constraint);
        }
      case SByKind():
        return;
    }
  }

  walk(expr);
  return names;
}

/// The rewrite state for a measured body: the current measure term, the
/// named pattern binders that are strict ancestors of it, and the names
/// currently bound (so a shadowed function name is not rewritten).
final class _MatchEqualityRefinement {
  final String scrutinee;
  final SExpr armForm;
  final String eqBinder;
  final SExpr beforeMeasure;

  const _MatchEqualityRefinement({
    required this.scrutinee,
    required this.armForm,
    required this.eqBinder,
    required this.beforeMeasure,
  });
}

final class _MeasureRewriteState {
  final SExpr measure;
  final List<String> ancestors;
  final Map<String, int> depths;
  final Map<String, SExpr> currentForms;
  final Map<String, SExpr> refinements;
  final List<_MatchEqualityRefinement> matchEqualities;
  final Set<String> bound;
  final bool masked;

  const _MeasureRewriteState({
    required this.measure,
    required this.ancestors,
    required this.depths,
    required this.currentForms,
    required this.refinements,
    required this.matchEqualities,
    required this.bound,
    required this.masked,
  });
}

/// Rewrites recursive calls in a single measured function into applications
/// of the induction hypothesis with the measure, the transported decrease
/// proof, the original value parameters, and the reflexive index equation.
final class _MeasureEncodingRewriter {
  final SFunKind kind;
  final SExpr measureExpr;
  final String? measureName;
  final int? measureIndex;
  final Set<String> measureParams;
  final SExpr? plusSecond;
  final int? plusSecondIndex;
  final SExpr? proofBlock;
  final String ihName;
  final String xName;
  final String eqName;
  final _InstanceMethodScope? instanceScope;

  int _callSites = 0;

  /// The obligation shown when the `decreasing_by` block fails.
  String? obligationText;

  /// The binders in scope at the block's call site.
  List<String> obligationBinders = const [];

  /// One obligation per recursive call site, in source order.
  final List<_CallObligation> callObligations = <_CallObligation>[];

  /// Whether `_recursorMatch` lowered a nested match on the measured
  /// parameter to a dependent `Nat.rec` or `Nat.ind`.
  bool nestedMeasuredMatch = false;

  /// The number of recursive call sites the rewriter lowered.
  int get callSites => _callSites;

  SByKind? get _proofByKind =>
      proofBlock != null && proofBlock!.kind is SByKind
          ? proofBlock!.kind as SByKind
          : null;

  bool get _proofIsLabelled => _proofByKind?.hasArmLabels ?? false;

  int? _armIndexForCall(int callIndex) {
    if (!_proofIsLabelled) return null;
    final labels = _proofByKind!.armLabels!;
    for (var i = 0; i < labels.length; i++) {
      if (labels[i] == 'call_$callIndex') return i;
    }
    return null;
  }

  DoxaSpan _proofSpanForCall(int callIndex) {
    final armIndex = _armIndexForCall(callIndex);
    final byKind = _proofByKind;
    if (armIndex != null &&
        byKind != null &&
        byKind.armSpans != null &&
        armIndex < byKind.armSpans!.length) {
      return byKind.armSpans![armIndex];
    }
    return proofBlock!.span;
  }

  SExpr _proofExprForCall(int callIndex) {
    if (!_proofIsLabelled) return proofBlock!;
    final armIndex = _armIndexForCall(callIndex);
    if (armIndex == null) return proofBlock!;
    final byKind = _proofByKind!;
    final armSpan =
        byKind.armSpans != null && armIndex < byKind.armSpans!.length
            ? byKind.armSpans![armIndex]
            : proofBlock!.span;
    return SExpr(SByKind([byKind.steps[armIndex]]), armSpan);
  }

  _MeasureEncodingRewriter({
    required this.kind,
    required this.measureExpr,
    required this.measureName,
    required this.measureIndex,
    required this.measureParams,
    required this.plusSecond,
    required this.plusSecondIndex,
    required this.proofBlock,
    required this.ihName,
    required this.xName,
    required this.eqName,
    this.instanceScope,
  });

  SExpr rewrite(SExpr body) {
    final initial = _MeasureRewriteState(
      measure: measureExpr,
      ancestors: const <String>[],
      depths: const <String, int>{},
      currentForms: {for (final p in kind.params) p.$1: _encId(p.$1)},
      refinements: const <String, SExpr>{},
      matchEqualities: const <_MatchEqualityRefinement>[],
      bound: {
        for (final tp in kind.typeParams) tp.name,
        for (final p in kind.params) p.$1,
      },
      masked: false,
    );
    return _walk(body, initial);
  }

  SExpr _walk(SExpr expr, _MeasureRewriteState state) {
    switch (expr.kind) {
      case SIdentKind():
      case STypeKind():
      case SPropKind():
      case SSPropKind():
        return expr;
      case SLevelAppKind(:final target, :final levels):
        return SExpr(SLevelAppKind(_walk(target, state), levels), expr.span);
      case SDotKind(:final qualifier, :final name):
        return SExpr(SDotKind(_walk(qualifier, state), name), expr.span);
      case SAppKind():
        final (head, args) = _flattenApp(expr);
        return _walkApp(head, args, state, expr.span);
      case SEqKind(:final lhs, :final rhs):
        return SExpr(SEqKind(_walk(lhs, state), _walk(rhs, state)), expr.span);
      case SAppendKind(:final lhs, :final rhs):
        return SExpr(
          SAppendKind(_walk(lhs, state), _walk(rhs, state)),
          expr.span,
        );
      case SLamKind(
        :final param,
        :final domain,
        :final body,
        :final icit,
        :final paramSpan,
      ):
        final newDomain = domain == null ? null : _walk(domain, state);
        return SExpr(
          SLamKind(
            param,
            newDomain,
            _walk(body, _bind(state, param)),
            icit: icit,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SPiKind(
        :final param,
        :final domain,
        :final codomain,
        :final icit,
        :final paramSpan,
      ):
        final newDomain = _walk(domain, state);
        final newCodomain =
            param == null
                ? _walk(codomain, state)
                : _walk(codomain, _bind(state, param));
        return SExpr(
          SPiKind(
            param,
            newDomain,
            newCodomain,
            icit: icit,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SLetKind(
        :final param,
        :final domain,
        :final bound,
        :final body,
        :final isRec,
        :final paramSpan,
      ):
        final newDomain = domain == null ? null : _walk(domain, state);
        final boundState = isRec ? _bind(state, param) : state;
        final newBound = _walk(bound, boundState);
        return SExpr(
          SLetKind(
            param,
            newDomain,
            newBound,
            _walk(body, _bind(state, param)),
            isRec: isRec,
            paramSpan: paramSpan,
          ),
          expr.span,
        );
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        final newScrutinee = _walk(scrutinee, state);
        final newMotive = motive == null ? null : _walk(motive, state);
        if (proofBlock != null && scrutinee.kind is SIdentKind) {
          return _rewriteArbitraryMeasureMatch(
            scrutinee,
            newScrutinee,
            newMotive,
            cases,
            state,
            expr.span,
          );
        }
        if (_isMeasureMatch(scrutinee, state)) {
          final scrutineeName = (scrutinee.kind as SIdentKind).name;
          final depth =
              scrutineeName == measureName ? 0 : state.depths[scrutineeName]!;
          // One match on the measure parameter is the supported shape. A
          // nested match needs the equality between the outer and inner
          // binders, which the elaborator does not expose; the caller tries
          // the general typed encoder for that shape.
          if (depth != 0) {
            throw const _MeasureEncodingUnsupported(
              'the encoding supports a single match on the measure parameter',
            );
          }
          final newCases = <SMatchCaseArm>[];
          for (final arm in cases) {
            switch (arm) {
              case SMatchCase(
                :final ctor,
                :final binders,
                :final body,
                :final span,
              ):
                if (ctor == 'zero' && binders.isEmpty) {
                  final next = _MeasureRewriteState(
                    measure: _substSurfaceIdent(
                      state.measure,
                      scrutineeName,
                      _encId('zero'),
                    ),
                    ancestors: state.ancestors,
                    depths: state.depths,
                    currentForms: state.currentForms,
                    refinements: state.refinements,
                    matchEqualities: state.matchEqualities,
                    bound: state.bound,
                    masked: state.masked,
                  );
                  newCases.add(
                    SMatchCase(ctor, binders, _walk(body, next), span),
                  );
                } else if (ctor == 'succ' && binders.length == 1) {
                  final binder = binders.single;
                  if (binder == '_') {
                    throw const _MeasureEncodingUnsupported(
                      'the measure match uses an underscore binder; name it '
                      'to state the decrease',
                    );
                  }
                  final ancestors = [...state.ancestors, binder];
                  final next = _MeasureRewriteState(
                    measure: _substSurfaceIdent(
                      state.measure,
                      scrutineeName,
                      _encApply(_encId('succ'), [_encId(binder)]),
                    ),
                    ancestors: ancestors,
                    depths: {...state.depths, binder: ancestors.length},
                    currentForms: state.currentForms,
                    refinements: state.refinements,
                    matchEqualities: state.matchEqualities,
                    bound: {...state.bound, binder},
                    masked: state.masked,
                  );
                  newCases.add(
                    SMatchCase(ctor, binders, _walk(body, next), span),
                  );
                } else {
                  throw _MeasureEncodingUnsupported(
                    'the measure match uses constructor `$ctor`; only `zero` '
                    'and `succ` refine a Nat measure',
                  );
                }
              case SWildcardCase():
                throw const _MeasureEncodingUnsupported(
                  'a wildcard arm does not refine the measure',
                );
            }
          }
          return SExpr(
            SMatchKind(newScrutinee, newMotive, newCases),
            expr.span,
          );
        }
        final newCases = <SMatchCaseArm>[];
        for (final arm in cases) {
          switch (arm) {
            case SMatchCase(
              :final ctor,
              :final binders,
              :final body,
              :final span,
            ):
              var armState = state;
              for (final binder in binders) {
                armState = _bind(armState, binder);
              }
              newCases.add(
                SMatchCase(ctor, binders, _walk(body, armState), span),
              );
            case SWildcardCase(:final body, :final span):
              newCases.add(SWildcardCase(_walk(body, state), span));
          }
        }
        return SExpr(SMatchKind(newScrutinee, newMotive, newCases), expr.span);
      case SQuotKind(:final carrier, :final relation):
        return SExpr(
          SQuotKind(_walk(carrier, state), _walk(relation, state)),
          expr.span,
        );
      case SQuotMkKind(:final arg):
        return SExpr(SQuotMkKind(_walk(arg, state)), expr.span);
      case SQuotLiftKind(:final fn, :final proof):
        return SExpr(
          SQuotLiftKind(_walk(fn, state), _walk(proof, state)),
          expr.span,
        );
      case SQuotSoundKind(:final proof):
        return SExpr(SQuotSoundKind(_walk(proof, state)), expr.span);
      case SQuotIndKind(:final proof):
        return SExpr(SQuotIndKind(_walk(proof, state)), expr.span);
      case SCalcHoleKind():
        return expr;
      case SCalcKind(:final steps):
        return SExpr(
          SCalcKind([
            for (final step in steps)
              SCalcStep(
                _walk(step.lhs, state),
                _walk(step.rhs, state),
                _walk(step.proof, state),
                step.span,
              ),
          ]),
          expr.span,
        );
      case SIntersectionKind(:final constraints):
        return SExpr(
          SIntersectionKind([
            for (final constraint in constraints) _walk(constraint, state),
          ]),
          expr.span,
        );
      case SByKind(:final steps):
        var found = false;
        _visitTacticExpressions(
          steps,
          shadowed: state.bound,
          onExpr: (e, scope) {
            if (!found && _hasAnalysisRecursiveReference(e, scope)) {
              found = true;
            }
          },
        );
        if (found) {
          throw RecursionInTacticBlock(kind.name, expr.span);
        }
        return expr;
    }
  }

  bool _hasAnalysisRecursiveReference(SExpr expr, Set<String> bound) {
    final spans = instanceScope?.selfSpans;
    if (spans == null) {
      return _hasRecursiveReferenceAt(expr, {kind.name}, bound);
    }
    return _hasRecursiveReferenceAt(
      _instanceAnalysisExpr(
        expr,
        methodName: kind.name,
        className: instanceScope!.className,
        selfSpans: spans,
      ),
      {kind.name},
      bound,
    );
  }

  SExpr _rewriteArbitraryMeasureMatch(
    SExpr scrutinee,
    SExpr newScrutinee,
    SExpr? newMotive,
    List<SMatchCaseArm> cases,
    _MeasureRewriteState state,
    DoxaSpan matchSpan,
  ) {
    final scrutineeName = (scrutinee.kind as SIdentKind).name;
    final isParameter = kind.params.any((p) => p.$1 == scrutineeName);
    final measuredBinder =
        !isParameter && _surfaceNames(state.measure).contains(scrutineeName);
    if (state.refinements.containsKey(scrutineeName)) {
      throw _MeasureEncodingUnsupported(
        'the match on `$scrutineeName` re-refines the measured parameter; '
        'that shape is not supported (binders: ${_bindersText(state)})',
      );
    }
    if (measuredBinder) {
      return _recursorMatch(
        scrutineeName,
        newScrutinee,
        cases,
        state,
        matchSpan,
      );
    }
    final newCases = <SMatchCaseArm>[];
    for (final arm in cases) {
      switch (arm) {
        case SMatchCase(:final ctor, :final binders, :final body, :final span):
          if (ctor == 'zero' && binders.isEmpty) {
            final next = _refineMeasure(state, scrutineeName, _encId('zero'));
            newCases.add(SMatchCase(ctor, binders, _walk(body, next), span));
          } else if (ctor == 'succ' && binders.length == 1) {
            final binder = binders.single;
            if (binder == '_') {
              throw _MeasureEncodingUnsupported(
                'the match on `$scrutineeName` uses an underscore binder; '
                'name it to compose the measure refinement '
                '(binders: ${_bindersText(state)})',
              );
            }
            final next = _refineMeasure(
              state,
              scrutineeName,
              _encApply(_encId('succ'), [_encId(binder)]),
              extraBound: binder,
            );
            newCases.add(SMatchCase(ctor, binders, _walk(body, next), span));
          } else {
            var armState = state;
            for (final binder in binders) {
              armState = _bind(armState, binder);
            }
            newCases.add(
              SMatchCase(ctor, binders, _walk(body, armState), span),
            );
          }
        case SWildcardCase(:final body, :final span):
          newCases.add(SWildcardCase(_walk(body, state), span));
      }
    }
    return SExpr(SMatchKind(newScrutinee, newMotive, newCases), matchSpan);
  }

  /// Lower a match on a pattern binder of the measured parameter to a
  /// dependent `Nat.rec`/`Nat.ind`. The motive is `(k) => Eq Nat scrutinee k
  /// -> R`, so each arm receives the equation from the original scrutinee to
  /// the constructor. Applying the recursor to `eqSelf scrutinee` supplies
  /// the reflexive index; the call site transports the step equation along
  /// the arm equation.
  SExpr _recursorMatch(
    String scrutineeName,
    SExpr newScrutinee,
    List<SMatchCaseArm> cases,
    _MeasureRewriteState state,
    DoxaSpan matchSpan,
  ) {
    final recursor = _resultIsProp(kind.returnType) ? 'Nat.ind' : 'Nat.rec';
    const kName = '__wf_k';
    final motive = _encLam(
      kName,
      _encId('Nat'),
      _encArrow(
        _encEqNat(_encId(scrutineeName), _encId(kName)),
        kind.returnType,
      ),
    );
    SExpr? zeroCase;
    SExpr? succCase;
    for (final arm in cases) {
      switch (arm) {
        case SMatchCase(:final ctor, :final binders, :final body):
          if (ctor == 'zero' && binders.isEmpty) {
            final used = {...state.bound, ..._surfaceNames(body)};
            final eqBinder = _freshSurfaceName('__wf_h', used);
            final refined = _refineMeasure(
              state,
              scrutineeName,
              _encId('zero'),
            );
            final withEq = _withMatchEquality(
              refined,
              scrutineeName,
              _encId('zero'),
              eqBinder,
              state.measure,
            );
            zeroCase = _encLam(
              eqBinder,
              _encEqNat(_encId(scrutineeName), _encId('zero')),
              _walk(body, withEq),
            );
          } else if (ctor == 'succ' && binders.length == 1) {
            final binder = binders.single;
            if (binder == '_') {
              throw _MeasureEncodingUnsupported(
                'the nested match on `$scrutineeName` uses an underscore '
                'binder; name it to compose the measure refinement '
                '(binders: ${_bindersText(state)})',
              );
            }
            final armForm = _encApply(_encId('succ'), [_encId(binder)]);
            final used = {...state.bound, binder, ..._surfaceNames(body)};
            final ihName = _freshSurfaceName('__wf_rih', used);
            final eqBinder = _freshSurfaceName('__wf_h', {...used, ihName});
            final refined = _refineMeasure(
              state,
              scrutineeName,
              armForm,
              extraBound: binder,
            );
            final withEq = _withMatchEquality(
              refined,
              scrutineeName,
              armForm,
              eqBinder,
              state.measure,
            );
            final ihType = _encArrow(
              _encEqNat(_encId(scrutineeName), _encId(binder)),
              kind.returnType,
            );
            final succBody = _encLam(
              eqBinder,
              _encEqNat(_encId(scrutineeName), armForm),
              _walk(body, withEq),
            );
            succCase = _encLam(
              binder,
              _encId('Nat'),
              _encLam(ihName, ihType, succBody),
            );
          } else {
            throw _MeasureEncodingUnsupported(
              'the nested match on `$scrutineeName` uses constructor '
              '`$ctor`; only `zero` and `succ` lower to a Nat recursor '
              '(binders: ${_bindersText(state)})',
            );
          }
        case SWildcardCase():
          throw _MeasureEncodingUnsupported(
            'the nested match on `$scrutineeName` has a wildcard arm; '
            'only `zero` and `succ` lower to a Nat recursor '
            '(binders: ${_bindersText(state)})',
          );
      }
    }
    if (zeroCase == null || succCase == null) {
      throw _MeasureEncodingUnsupported(
        'the nested match on `$scrutineeName` must have `zero` and `succ` '
        'arms to lower to a Nat recursor (binders: ${_bindersText(state)})',
      );
    }
    final recursorTerm = _encApply(_encId(recursor), [
      motive,
      zeroCase,
      succCase,
      newScrutinee,
    ]);
    nestedMeasuredMatch = true;
    return _encApply(recursorTerm, [
      _encApply(_encId('eqSelf'), [_encId(scrutineeName)]),
    ]);
  }

  _MeasureRewriteState _withMatchEquality(
    _MeasureRewriteState state,
    String scrutinee,
    SExpr armForm,
    String eqBinder,
    SExpr beforeMeasure,
  ) => _MeasureRewriteState(
    measure: state.measure,
    ancestors: state.ancestors,
    depths: state.depths,
    currentForms: state.currentForms,
    refinements: state.refinements,
    matchEqualities: [
      ...state.matchEqualities,
      _MatchEqualityRefinement(
        scrutinee: scrutinee,
        armForm: armForm,
        eqBinder: eqBinder,
        beforeMeasure: beforeMeasure,
      ),
    ],
    bound: {...state.bound, eqBinder},
    masked: state.masked,
  );

  bool _resultIsProp(SExpr type) {
    final kind = type.kind;
    if (kind is SPropKind || kind is SSPropKind) return true;
    if (kind is SIdentKind) {
      return kind.name == 'Prop' ||
          kind.name == 'SProp' ||
          kind.name == 'False';
    }
    if (kind is SAppKind) {
      final (head, _) = _flattenApp(type);
      final headKind = head.kind;
      if (headKind is SIdentKind) {
        return headKind.name == 'Eq' || headKind.name == 'Lt';
      }
    }
    return false;
  }

  String _bindersText(_MeasureRewriteState state) {
    final names = state.bound.toList()..sort();
    return names.isEmpty ? '(none)' : names.join(', ');
  }

  _MeasureRewriteState _refineMeasure(
    _MeasureRewriteState state,
    String name,
    SExpr form, {
    String? extraBound,
  }) => _MeasureRewriteState(
    measure: _substSurfaceMany(state.measure, {name: form}),
    ancestors: state.ancestors,
    depths: state.depths,
    currentForms: {...state.currentForms, name: form},
    refinements: {...state.refinements, name: form},
    matchEqualities: state.matchEqualities,
    bound: extraBound == null ? state.bound : {...state.bound, extraBound},
    masked: state.masked,
  );

  bool _isSelfHead(SExpr head, _MeasureRewriteState state, DoxaSpan callSpan) {
    final scope = instanceScope;
    if (scope == null) {
      final headKind = head.kind;
      return headKind is SIdentKind &&
          headKind.name == kind.name &&
          !state.bound.contains(kind.name);
    }
    var current = head;
    if (current.kind is SLevelAppKind) {
      current = (current.kind as SLevelAppKind).target;
    }
    if (!_isInstanceSelfHeadShape(current, kind.name, scope.className)) {
      return false;
    }
    final recorded =
        scope.selfSpans.contains(head.span) ||
        scope.selfSpans.contains(current.span) ||
        scope.selfSpans.contains(callSpan);
    if (!recorded) return false;
    if (current.kind is SIdentKind &&
        state.bound.contains((current.kind as SIdentKind).name)) {
      return false;
    }
    return true;
  }

  SExpr _walkApp(
    SExpr head,
    List<SExpr> args,
    _MeasureRewriteState state,
    DoxaSpan callSpan,
  ) {
    final isSelf = _isSelfHead(head, state, callSpan);
    if (!isSelf) {
      return _encApply(_walk(head, state), [
        for (final arg in args) _walk(arg, state),
      ]);
    }
    if (state.masked) {
      throw const _MeasureEncodingUnsupported(
        'a binder shadows the measure parameter inside the recursive call',
      );
    }
    final explicitTypes = _explicitTypeParamCount(kind);
    if (explicitTypes > 0 &&
        args.length == explicitTypes + kind.params.length) {
      throw const _MeasureEncodingUnsupported(
        'explicit type arguments are not supported in an automated measure',
      );
    }
    if (args.length != kind.params.length) {
      throw const _MeasureEncodingUnsupported(
        'the recursive call does not pass every value parameter',
      );
    }
    if (proofBlock != null) {
      _callSites++;
      final callIndex = _callSites;
      final paramSubst = {
        for (var i = 0; i < kind.params.length; i++) kind.params[i].$1: args[i],
      };
      final callMeasure = _substSurfaceDeep(
        _substSurfaceMany(measureExpr, paramSubst),
        state.refinements,
      );
      final currentMeasure = _substSurfaceDeep(measureExpr, state.refinements);
      final baseObligation =
          'Lt ${_measureText(callMeasure)} ${_measureText(currentMeasure)}';
      obligationText = baseObligation;
      obligationBinders = state.bound.toList()..sort();
      callObligations.add(
        _CallObligation(
          _proofIsLabelled
              ? 'call_$callIndex: $baseObligation'
              : baseObligation,
          obligationBinders,
          _proofSpanForCall(callIndex),
        ),
      );
      final proofExpr = _proofExprForCall(callIndex);
      final rewrittenArgs = [for (final arg in args) _walk(arg, state)];
      final proof = _transport(
        callMeasure,
        proofExpr,
        currentMeasure,
        eqExpr: _refinedEq(state),
      );
      final callEquation = _recursiveCallEquation(
        state,
        paramSubst,
        callMeasure,
      );
      return _encApply(_encId(ihName), [
        callMeasure,
        proof,
        ...rewrittenArgs,
        callEquation,
      ]);
    }
    final measureArg = args[measureIndex!];
    final measureArgKind = measureArg.kind;
    if (measureArgKind is! SIdentKind ||
        !state.depths.containsKey(measureArgKind.name)) {
      throw const _MeasureEncodingUnsupported(
        'the recursive call must pass a named pattern binder of the measure '
        'parameter',
      );
    }
    final callBinder = measureArgKind.name;
    final depth = state.depths[callBinder]!;
    final rewrittenArgs = [for (final arg in args) _walk(arg, state)];
    if (plusSecondIndex != null) {
      final secondName = (plusSecond!.kind as SIdentKind).name;
      final secondArg = args[plusSecondIndex!].kind;
      if (secondArg is! SIdentKind || secondArg.name != secondName) {
        throw const _MeasureEncodingUnsupported(
          'the sum measure needs the second summand unchanged at the '
          'recursive call',
        );
      }
      final rewrittenFirst = rewrittenArgs[measureIndex!];
      final rewrittenSecond = rewrittenArgs[plusSecondIndex!];
      final callMeasure = _encApply(_encId('plus'), [
        rewrittenFirst,
        rewrittenSecond,
      ]);
      final proof = _transportProof(callBinder, depth, callMeasure, state);
      return _encApply(_encId(ihName), [
        callMeasure,
        proof,
        ...rewrittenArgs,
        _encApply(_encId('eqSelf'), [callMeasure]),
      ]);
    }
    final rewrittenMeasureArg = rewrittenArgs[measureIndex!];
    final proof = _transportProof(
      callBinder,
      depth,
      rewrittenMeasureArg,
      state,
    );
    return _encApply(_encId(ihName), [
      rewrittenMeasureArg,
      proof,
      ...rewrittenArgs,
      _encApply(_encId('eqSelf'), [rewrittenMeasureArg]),
    ]);
  }

  _MeasureRewriteState _bind(_MeasureRewriteState state, String name) {
    if (name == '_') return state;
    final masks =
        measureParams.contains(name) ||
        state.depths.containsKey(name) ||
        state.ancestors.contains(name);
    return _MeasureRewriteState(
      measure: state.measure,
      ancestors: state.ancestors,
      depths: state.depths,
      currentForms: state.currentForms,
      refinements: state.refinements,
      matchEqualities: state.matchEqualities,
      bound: {...state.bound, name},
      masked: state.masked || masks,
    );
  }

  bool _isMeasureMatch(SExpr scrutinee, _MeasureRewriteState state) {
    if (state.masked) return false;
    final kind = scrutinee.kind;
    if (kind is! SIdentKind) return false;
    if (proofBlock != null) return measureParams.contains(kind.name);
    return kind.name == measureName || state.depths.containsKey(kind.name);
  }

  /// The proof that the call's measure [callMeasure] is below the current
  /// measure. For a parameter measure the proof is a tower of `ltSucc` steps
  /// over `succ` applied to the deepest binder. For a sum measure it is
  /// `plusLtSucc binder second`. A call passing an outer ancestor needs the
  /// nested-match equalities the elaborator does not expose, so this encoder
  /// rejects the shape and the caller tries another shared encoder.
  SExpr _transportProof(
    String callBinder,
    int depth,
    SExpr callMeasure,
    _MeasureRewriteState state,
  ) {
    if (depth != state.ancestors.length) {
      throw const _MeasureEncodingUnsupported(
        'the recursive call passes an outer measure binder; the encoding '
        'supports the deepest matched binder',
      );
    }
    if (plusSecond != null) {
      if (depth != 1) {
        throw const _MeasureEncodingUnsupported(
          'a sum measure supports one match on its first summand',
        );
      }
      final base = _encApply(_encId('plusLtSucc'), [
        _encId(callBinder),
        plusSecond!,
      ]);
      return _transport(callMeasure, base, state.measure);
    }
    final call = _encId(callBinder);
    var proof = _encApply(_encId('ltSucc'), [call]);
    var target = _encApply(_encId('succ'), [call]);
    for (var k = 1; k < depth; k++) {
      final next = _encApply(_encId('succ'), [target]);
      proof = _encApply(_encId('ltTrans'), [
        call,
        target,
        next,
        proof,
        _encApply(_encId('ltSucc'), [target]),
      ]);
      target = next;
    }
    return _transport(callMeasure, proof, target);
  }

  /// Transport [base] : `Lt callMeasure currentMeasure` across
  /// `eq : Eq Nat currentMeasure x`.
  /// The IH's index equation: `Eq Nat M(raw call args) M(call args)`.
  /// With no dependent refinements this is `eqSelf` of the call measure; with
  /// refinements it is transported along the match equalities.
  SExpr _recursiveCallEquation(
    _MeasureRewriteState state,
    Map<String, SExpr> paramSubst,
    SExpr callMeasure,
  ) {
    final start = _substSurfaceMany(measureExpr, paramSubst);
    var eq = _encApply(_encId('eqSelf'), [start]);
    var prior = const <String, SExpr>{};
    var index = 0;
    for (final refinement in state.matchEqualities) {
      final before = _substSurfaceDeep(start, prior);
      final aVar = '__wf_ca$index';
      final bVar = '__wf_cb$index';
      final eVar = '__wf_ce$index';
      final zVar = '__wf_cz$index';
      final hzVar = '__wf_ch$index';
      final abstractA = _abstractIdent(before, refinement.scrutinee, aVar);
      final abstractB = _abstractIdent(before, refinement.scrutinee, bVar);
      final abstractZ = _abstractIdent(before, refinement.scrutinee, zVar);
      final motive = _encLam(
        aVar,
        _encId('Nat'),
        _encLam(
          bVar,
          _encId('Nat'),
          _encLam(
            eVar,
            _encEqNat(_encId(aVar), _encId(bVar)),
            _encArrow(_encEqNat(start, abstractA), _encEqNat(start, abstractB)),
          ),
        ),
      );
      final caseFn = _encLam(
        zVar,
        _encId('Nat'),
        _encLam(hzVar, _encEqNat(start, abstractZ), _encId(hzVar)),
      );
      eq = _encApply(_encDot('Eq', 'rec'), [
        _encId('Nat'),
        motive,
        _encId(refinement.scrutinee),
        refinement.armForm,
        caseFn,
        _encId(refinement.eqBinder),
        eq,
      ]);
      prior = {...prior, refinement.scrutinee: refinement.armForm};
      index++;
    }
    return eq;
  }

  /// Build the step equation refined through the match equalities.
  SExpr _refinedEq(_MeasureRewriteState state) {
    var eq = _encId(eqName);
    var index = 0;
    for (final refinement in state.matchEqualities) {
      final aVar = '__wf_a$index';
      final bVar = '__wf_b$index';
      final eVar = '__wf_e$index';
      final zVar = '__wf_z$index';
      final hzVar = '__wf_hz$index';
      final abstractA = _abstractIdent(
        refinement.beforeMeasure,
        refinement.scrutinee,
        aVar,
      );
      final abstractB = _abstractIdent(
        refinement.beforeMeasure,
        refinement.scrutinee,
        bVar,
      );
      final abstractZ = _abstractIdent(
        refinement.beforeMeasure,
        refinement.scrutinee,
        zVar,
      );
      final motive = _encLam(
        aVar,
        _encId('Nat'),
        _encLam(
          bVar,
          _encId('Nat'),
          _encLam(
            eVar,
            _encEqNat(_encId(aVar), _encId(bVar)),
            _encArrow(
              _encEqNat(abstractA, _encId(xName)),
              _encEqNat(abstractB, _encId(xName)),
            ),
          ),
        ),
      );
      final caseFn = _encLam(
        zVar,
        _encId('Nat'),
        _encLam(hzVar, _encEqNat(abstractZ, _encId(xName)), _encId(hzVar)),
      );
      eq = _encApply(_encDot('Eq', 'rec'), [
        _encId('Nat'),
        motive,
        _encId(refinement.scrutinee),
        refinement.armForm,
        caseFn,
        _encId(refinement.eqBinder),
        eq,
      ]);
      index++;
    }
    return eq;
  }

  SExpr _transport(
    SExpr callMeasure,
    SExpr base,
    SExpr currentMeasure, {
    SExpr? eqExpr,
  }) {
    final motive = _encLam(
      'a',
      _encId('Nat'),
      _encLam(
        'b',
        _encId('Nat'),
        _encLam(
          '_',
          _encEqNat(_encId('a'), _encId('b')),
          _encPi(
            '_',
            _encLt(callMeasure, _encId('a')),
            _encLt(callMeasure, _encId('b')),
          ),
        ),
      ),
    );
    final reflCase = _encLam(
      'z',
      _encId('Nat'),
      _encLam('h', _encLt(callMeasure, _encId('z')), _encId('h')),
    );
    return _encApply(_encDot('Eq', 'rec'), [
      _encId('Nat'),
      motive,
      currentMeasure,
      _encId(xName),
      reflCase,
      eqExpr ?? _encId(eqName),
      base,
    ]);
  }
}

/// Replace free occurrences of [name] in a measure expression with
/// [replacement]. The expression is a Nat term built from identifiers and
/// `succ`, so it has no binders to capture.
SExpr _substSurfaceIdent(SExpr expr, String name, SExpr replacement) {
  final kind = expr.kind;
  if (kind is SIdentKind) {
    return kind.name == name ? replacement : expr;
  }
  if (kind is SAppKind) {
    return SExpr(
      SAppKind(
        _substSurfaceIdent(kind.fn, name, replacement),
        _substSurfaceIdent(kind.arg, name, replacement),
      ),
      expr.span,
    );
  }
  return expr;
}

/// Simultaneous substitution of parameter names in a measure expression.
/// The expression is a Nat term, so it has no binders to capture.
SExpr _substSurfaceMany(SExpr expr, Map<String, SExpr> replacements) {
  final kind = expr.kind;
  if (kind is SIdentKind) {
    return replacements[kind.name] ?? expr;
  }
  if (kind is SAppKind) {
    return SExpr(
      SAppKind(
        _substSurfaceMany(kind.fn, replacements),
        _substSurfaceMany(kind.arg, replacements),
      ),
      expr.span,
    );
  }
  if (kind is SDotKind) {
    return SExpr(
      SDotKind(_substSurfaceMany(kind.qualifier, replacements), kind.name),
      expr.span,
    );
  }
  return expr;
}

/// Render a surface level expression for obligation diagnostics.
String _measureLevelText(SLevel level) {
  switch (level) {
    case SLevelConst(:final value):
      return '$value';
    case SLevelVar(:final name):
      return name;
    case SLevelSucc(:final of):
      final atom = _measureLevelText(of);
      return of is SLevelConst || of is SLevelVar
          ? 'succ $atom'
          : 'succ ($atom)';
    case SLevelMax(:final lhs, :final rhs):
      return 'max ${_measureLevelText(lhs)} ${_measureLevelText(rhs)}';
    case SLevelImax(:final lhs, :final rhs):
      return 'imax ${_measureLevelText(lhs)} ${_measureLevelText(rhs)}';
  }
}

/// A compact rendering of a surface expression for measure and obligation
/// diagnostics. Every surface form renders as source-like text, never as
/// internal AST or span debug output.
String _measureText(SExpr expr) {
  final kind = expr.kind;
  switch (kind) {
    case SIdentKind(:final name):
      return name;
    case SDotKind(:final qualifier, :final name):
      return '${_measureText(qualifier)}.$name';
    case SLevelAppKind(:final target, :final levels):
      return '${_measureText(target)}.{'
          '${levels.map(_measureLevelText).join(', ')}}';
    case STypeKind(:final level, :final levelExpr):
      if (levelExpr != null) return 'Type (${_measureLevelText(levelExpr)})';
      if (level != null && level != 0) return 'Type $level';
      return 'Type';
    case SPropKind():
      return 'Prop';
    case SSPropKind():
      return 'SProp';
    case SAppKind():
      final (head, args) = _flattenApp(expr);
      return '(${[_measureText(head), ...args.map(_measureText)].join(' ')})';
    case SEqKind(:final lhs, :final rhs):
      return '(${_measureText(lhs)} = ${_measureText(rhs)})';
    case SAppendKind(:final lhs, :final rhs):
      return '(${_measureText(lhs)} ++ ${_measureText(rhs)})';
    case SLamKind(:final param, :final domain, :final body, :final icit):
      final open = icit == Icit.implicit ? '{' : '(';
      final close = icit == Icit.implicit ? '}' : ')';
      final binder =
          domain == null
              ? '$open$param$close'
              : '$open$param: ${_measureText(domain)}$close';
      return '($binder => ${_measureText(body)})';
    case SPiKind(:final param, :final domain, :final codomain, :final icit):
      if (param == null || param == '_') {
        return '(${_measureText(domain)} -> ${_measureText(codomain)})';
      }
      final open = icit == Icit.implicit ? '{' : '(';
      final close = icit == Icit.implicit ? '}' : ')';
      return '($open$param: ${_measureText(domain)}$close -> '
          '${_measureText(codomain)})';
    case SLetKind(
      :final param,
      :final domain,
      bound: final letBound,
      :final body,
      :final isRec,
    ):
      final domainText = domain == null ? '' : ': ${_measureText(domain)}';
      return '({ val ${isRec ? 'rec ' : ''}$param$domainText := '
          '${_measureText(letBound)}; ${_measureText(body)} })';
    case SMatchKind(:final scrutinee, :final motive, :final cases):
      final motiveText =
          motive == null ? '' : ' returning ${_measureText(motive)}';
      final armText = StringBuffer();
      for (final arm in cases) {
        if (armText.isNotEmpty) armText.write(' ');
        switch (arm) {
          case SMatchCase(:final ctor, :final binders, :final body):
            final binderText = binders.isEmpty ? '' : ' ${binders.join(' ')}';
            armText.write('case $ctor$binderText => ${_measureText(body)}');
          case SWildcardCase(:final body):
            armText.write('case _ => ${_measureText(body)}');
        }
      }
      return '(match ${_measureText(scrutinee)}$motiveText { $armText })';
    case SQuotKind(:final carrier, :final relation):
      return 'Quot(${_measureText(carrier)}, ${_measureText(relation)})';
    case SQuotMkKind(:final arg):
      return '(mk ${_measureText(arg)})';
    case SQuotLiftKind(:final fn, :final proof):
      return 'lift(${_measureText(fn)}, ${_measureText(proof)})';
    case SQuotSoundKind(:final proof):
      return '(Quot.sound ${_measureText(proof)})';
    case SQuotIndKind(:final proof):
      return '(Quot.ind ${_measureText(proof)})';
    case SCalcHoleKind():
      return '_';
    case SCalcKind(:final steps):
      final parts = [
        for (final step in steps)
          '${_measureText(step.lhs)} = ${_measureText(step.rhs)} := '
              '${_measureText(step.proof)}',
      ];
      return 'calc(${parts.join('; ')})';
    case SIntersectionKind(:final constraints):
      return constraints.map(_measureText).join(' & ');
    case SByKind():
      return 'by { ... }';
  }
}

/// Apply a refinement map transitively, so `m -> succ m_` followed by
/// `m_ -> succ m__` composes to `succ (succ m__)`.
SExpr _substSurfaceDeep(SExpr expr, Map<String, SExpr> replacements) =>
    _substSurfaceDeepAt(expr, replacements, <String>{});

/// Abstract [name] in a measure expression to [variable], for the
/// dependent-match equation motive.
SExpr _abstractIdent(SExpr expr, String name, String variable) {
  final kind = expr.kind;
  if (kind is SIdentKind) {
    return kind.name == name ? _encId(variable) : expr;
  }
  if (kind is SAppKind) {
    return SExpr(
      SAppKind(
        _abstractIdent(kind.fn, name, variable),
        _abstractIdent(kind.arg, name, variable),
      ),
      expr.span,
    );
  }
  if (kind is SDotKind) {
    return SExpr(
      SDotKind(_abstractIdent(kind.qualifier, name, variable), kind.name),
      expr.span,
    );
  }
  return expr;
}

SExpr _substSurfaceDeepAt(
  SExpr expr,
  Map<String, SExpr> replacements,
  Set<String> expanding,
) {
  final kind = expr.kind;
  if (kind is SIdentKind) {
    final replacement = replacements[kind.name];
    if (replacement == null || expanding.contains(kind.name)) return expr;
    expanding.add(kind.name);
    final result = _substSurfaceDeepAt(replacement, replacements, expanding);
    expanding.remove(kind.name);
    return result;
  }
  if (kind is SAppKind) {
    return SExpr(
      SAppKind(
        _substSurfaceDeepAt(kind.fn, replacements, expanding),
        _substSurfaceDeepAt(kind.arg, replacements, expanding),
      ),
      expr.span,
    );
  }
  if (kind is SDotKind) {
    return SExpr(
      SDotKind(
        _substSurfaceDeepAt(kind.qualifier, replacements, expanding),
        kind.name,
      ),
      expr.span,
    );
  }
  return expr;
}

SExpr _encId(String name) => SExpr(SIdentKind(name), DoxaSpan.synthetic);

SExpr _encDot(String qualifier, String name) =>
    SExpr(SDotKind(_encId(qualifier), name), DoxaSpan.synthetic);

SExpr _encApply(SExpr head, List<SExpr> args) =>
    args.fold(head, (fn, arg) => SExpr(SAppKind(fn, arg), DoxaSpan.synthetic));

SExpr _encLam(String param, SExpr? domain, SExpr body) =>
    SExpr(SLamKind(param, domain, body), DoxaSpan.synthetic);

SExpr _encPi(String param, SExpr domain, SExpr codomain) =>
    SExpr(SPiKind(param, domain, codomain), DoxaSpan.synthetic);

SExpr _encArrow(SExpr domain, SExpr codomain) => _encPi('_', domain, codomain);

SExpr _encEqNat(SExpr left, SExpr right) =>
    _encApply(_encId('Eq'), [_encId('Nat'), left, right]);

SExpr _encLt(SExpr left, SExpr right) => _encApply(_encId('Lt'), [left, right]);

/// Compute the position of the designated argument among the value params.
/// Returns null when there is no designated argument. The returned index
/// is relative to the value-param list only (not including type params).
/// The walker applies the callee's explicit type-argument count as an
/// offset when indexing the call's argument list.
int? _designatedArgIndex(SFunKind kind) {
  if (kind.params.isEmpty) return null;
  if (kind.structAnn != null) {
    for (var i = 0; i < kind.params.length; i++) {
      if (kind.params[i].$1 == kind.structAnn) return i;
    }
    // Should not reach here if structAnn was validated earlier.
    return null;
  }
  return 0; // first value param
}

/// Whether [expr] is a bare or current-class-qualified reference named
/// [methodName].
bool _isInstanceSelfHeadShape(
  SExpr expr,
  String methodName,
  String? className,
) {
  final kind = expr.kind;
  if (kind is SIdentKind) return kind.name == methodName;
  if (kind is SDotKind && kind.name == methodName && className != null) {
    return _isCurrentClassQualifier(kind.qualifier, className);
  }
  return false;
}

bool _isCurrentClassQualifier(SExpr qualifier, String? className) {
  if (className == null) return false;
  final kind = qualifier.kind;
  if (kind is SIdentKind) return kind.name == className;
  if (kind is SLevelAppKind && kind.target.kind is SIdentKind) {
    return (kind.target.kind as SIdentKind).name == className;
  }
  return false;
}

SExpr _instanceAnalysisExpr(
  SExpr expr, {
  required String methodName,
  required String? className,
  required Set<DoxaSpan> selfSpans,
}) => _normalizeInstanceSelfExpr(
  expr,
  methodName: methodName,
  className: className,
  selfSpans: selfSpans,
  freshName: '__instance_nonself_$methodName',
);

/// Rewrite a surface expression for an instance method termination check.
///
/// Occurrences that resolved to the current method keep (or normalize to)
/// the method name; every other occurrence of that name is renamed to
/// [freshName] so the existing structural and measure walkers ignore it.
SExpr _normalizeInstanceSelfExpr(
  SExpr expr, {
  required String methodName,
  required String? className,
  required Set<DoxaSpan> selfSpans,
  required String freshName,
}) {
  SExpr walk(SExpr e) {
    switch (e.kind) {
      case SIdentKind(:final name):
        if (name == methodName && !selfSpans.contains(e.span)) {
          return SExpr(SIdentKind(freshName), e.span);
        }
        return e;
      case STypeKind() || SPropKind() || SSPropKind() || SCalcHoleKind():
        return e;
      case SLevelAppKind(:final target, :final levels):
        return SExpr(SLevelAppKind(walk(target), levels), e.span);
      case SDotKind(:final qualifier, :final name):
        if (name == methodName &&
            _isCurrentClassQualifier(qualifier, className)) {
          if (selfSpans.contains(e.span)) {
            return SExpr(SIdentKind(methodName), e.span);
          }
          return SExpr(SIdentKind(freshName), e.span);
        }
        return SExpr(SDotKind(walk(qualifier), name), e.span);
      case SAppKind():
        final (head, args) = _flattenApp(e);
        final selfHead = _isInstanceSelfHeadShape(head, methodName, className);
        final selfCall =
            selfHead &&
            (selfSpans.contains(e.span) || selfSpans.contains(head.span));
        final newHead =
            selfCall ? SExpr(SIdentKind(methodName), head.span) : walk(head);
        var result = newHead;
        for (final arg in args) {
          result = SExpr(SAppKind(result, walk(arg)), e.span);
        }
        return result;
      case SEqKind(:final lhs, :final rhs):
        return SExpr(SEqKind(walk(lhs), walk(rhs)), e.span);
      case SAppendKind(:final lhs, :final rhs):
        return SExpr(SAppendKind(walk(lhs), walk(rhs)), e.span);
      case SLamKind(
        :final param,
        :final domain,
        :final body,
        :final icit,
        :final paramSpan,
      ):
        return SExpr(
          SLamKind(
            param,
            domain == null ? null : walk(domain),
            walk(body),
            icit: icit,
            paramSpan: paramSpan,
          ),
          e.span,
        );
      case SPiKind(
        :final param,
        :final domain,
        :final codomain,
        :final icit,
        :final paramSpan,
      ):
        return SExpr(
          SPiKind(
            param,
            walk(domain),
            walk(codomain),
            icit: icit,
            paramSpan: paramSpan,
          ),
          e.span,
        );
      case SLetKind(
        :final param,
        :final domain,
        :final bound,
        :final body,
        :final isRec,
        :final paramSpan,
      ):
        return SExpr(
          SLetKind(
            param,
            domain == null ? null : walk(domain),
            walk(bound),
            walk(body),
            isRec: isRec,
            paramSpan: paramSpan,
          ),
          e.span,
        );
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        return SExpr(
          SMatchKind(walk(scrutinee), motive == null ? null : walk(motive), [
            for (final arm in cases)
              switch (arm) {
                SMatchCase(
                  :final ctor,
                  :final binders,
                  :final body,
                  :final span,
                ) =>
                  SMatchCase(ctor, binders, walk(body), span),
                SWildcardCase(:final body, :final span) => SWildcardCase(
                  walk(body),
                  span,
                ),
              },
          ]),
          e.span,
        );
      case SQuotKind(:final carrier, :final relation):
        return SExpr(SQuotKind(walk(carrier), walk(relation)), e.span);
      case SQuotMkKind(:final arg):
        return SExpr(SQuotMkKind(walk(arg)), e.span);
      case SQuotLiftKind(:final fn, :final proof):
        return SExpr(SQuotLiftKind(walk(fn), walk(proof)), e.span);
      case SQuotSoundKind(:final proof):
        return SExpr(SQuotSoundKind(walk(proof)), e.span);
      case SQuotIndKind(:final proof):
        return SExpr(SQuotIndKind(walk(proof)), e.span);
      case SCalcKind(:final steps):
        return SExpr(
          SCalcKind([
            for (final step in steps)
              SCalcStep(
                walk(step.lhs),
                walk(step.rhs),
                walk(step.proof),
                step.span,
              ),
          ]),
          e.span,
        );
      case SIntersectionKind(:final constraints):
        return SExpr(
          SIntersectionKind([
            for (final constraint in constraints) walk(constraint),
          ]),
          e.span,
        );
      case SByKind(:final steps):
        return SExpr(
          SByKind([
            for (final alternative in steps)
              [
                for (final step in alternative)
                  switch (step) {
                    STacticExact(:final expr) => STacticExact(walk(expr)),
                    STacticApply(:final expr) => STacticApply(walk(expr)),
                    STacticRewrite(:final expr) => STacticRewrite(walk(expr)),
                    STacticSimp(:final lemmas) => STacticSimp([
                      for (final lemma in lemmas) walk(lemma),
                    ]),
                    STacticHave(:final name, :final type, :final proof) =>
                      STacticHave(
                        name,
                        walk(type),
                        proof == null ? null : walk(proof),
                      ),
                    STacticIntro() ||
                    STacticRefl() ||
                    STacticTrivial() ||
                    STacticConstructor() ||
                    STacticAuto() ||
                    STacticOmega() ||
                    STacticCases() ||
                    STacticInduction() ||
                    STacticRevert() => step,
                  },
              ],
          ]),
          e.span,
        );
    }
  }

  return walk(expr);
}

/// Return a copy of [kind] with instance-method self references normalized
/// for the standard termination walkers.
SFunKind _normalizeInstanceMethodKind(
  SFunKind kind, {
  required String? className,
  required Set<DoxaSpan> selfSpans,
}) {
  final used = <String>{
    for (final p in kind.params) p.$1,
    for (final tp in kind.typeParams) tp.name,
  };
  _collectAllSurfaceNames(kind.body, used);
  _collectAllSurfaceNames(kind.returnType, used);
  for (final expr in kind.decreases ?? const <SExpr>[]) {
    _collectAllSurfaceNames(expr, used);
  }
  for (final pair in kind.usingPairs ?? const <SUsingPair>[]) {
    _collectAllSurfaceNames(pair.relation, used);
    _collectAllSurfaceNames(pair.proof, used);
  }
  if (kind.decreasingBy != null) {
    _collectAllSurfaceNames(kind.decreasingBy!, used);
  }
  for (final p in kind.params) {
    _collectAllSurfaceNames(p.$2, used);
  }
  final fresh = _freshSurfaceName('__instance_nonself_${kind.name}', used);
  SExpr norm(SExpr e) => _normalizeInstanceSelfExpr(
    e,
    methodName: kind.name,
    className: className,
    selfSpans: selfSpans,
    freshName: fresh,
  );
  return SFunKind(
    kind.name,
    [
      for (final tp in kind.typeParams)
        SFunTypeParam(
          tp.name,
          tp.kind == null ? null : norm(tp.kind!),
          isImplicit: tp.isImplicit,
          constraints: [for (final c in tp.constraints) norm(c)],
          span: tp.span,
        ),
    ],
    [for (final p in kind.params) (p.$1, norm(p.$2))],
    norm(kind.returnType),
    norm(kind.body),
    isOpaque: kind.isOpaque,
    structAnn: kind.structAnn,
    decreases:
        kind.decreases == null
            ? null
            : [for (final expr in kind.decreases!) norm(expr)],
    usingPairs:
        kind.usingPairs == null
            ? null
            : [
              for (final pair in kind.usingPairs!)
                SUsingPair(norm(pair.relation), norm(pair.proof), pair.span),
            ],
    usingSpan: kind.usingSpan,
    decreasingBy: kind.decreasingBy == null ? null : norm(kind.decreasingBy!),
    paramSpans: kind.paramSpans,
    levelParams: kind.levelParams,
  );
}

void _checkStructuralRecursion(
  SFunKind kind,
  Set<String> blockMembers,
  Map<String, int> memberDeclIdxs, {
  required Map<String, int> memberTypeParamCounts,
  required Map<String, int> memberValueParamCounts,
  required String callerName,
  required List<_CrossCall> unguardedCrossCalls,
  List<DataDecl> dataDecls = const <DataDecl>[],
}) {
  final designated =
      kind.structAnn ?? (kind.params.isNotEmpty ? kind.params.first.$1 : null);
  final walker = _StructuralRecursionWalker(
    kind: kind,
    blockMembers: blockMembers,
    memberDeclIdxs: memberDeclIdxs,
    memberTypeParamCounts: memberTypeParamCounts,
    memberValueParamCounts: memberValueParamCounts,
    callerName: callerName,
    unguardedCrossCalls: unguardedCrossCalls,
    dataDecls: dataDecls,
    designated: designated,
  );
  walker.run();
}

/// Run a DFS on the unguarded-cross-call graph. If a cycle exists, throw
/// [NonStructuralRecursion] for the first cross-call participating in a
/// cycle. A DAG of unguarded edges is accepted (mutual recursion where
/// each path through the call graph eventually reaches a guarded call).
///
/// Self-loops (caller == callee) are already rejected as immediate
/// [NonStructuralRecursion] by the walker, so they never reach here.
void _analyzeCrossCallCycles(
  List<_CrossCall> unguardedCrossCalls,
  Set<String> blockMembers,
) {
  if (unguardedCrossCalls.isEmpty) return;
  // Build adjacency list.
  final graph = <String, List<_CrossCall>>{};
  for (final c in unguardedCrossCalls) {
    (graph[c.caller] ??= []).add(c);
  }
  // DFS state.
  final white = <String>{...blockMembers};
  final grey = <String>{};
  final black = <String>{};
  void dfs(String node) {
    white.remove(node);
    grey.add(node);
    final edges = graph[node];
    if (edges != null) {
      for (final e in edges) {
        if (grey.contains(e.callee)) {
          throw NonStructuralRecursion(e.callee, e.span);
        }
        if (white.contains(e.callee)) {
          dfs(e.callee);
        }
      }
    }
    grey.remove(node);
    black.add(node);
  }

  for (final n in white.toList()) {
    dfs(n);
  }
}

/// Returns true if [name] is a dotted inductively-generated recursor
/// name (e.g. `Nat.ind`, `Bool.rec`, `Eq.rect`).
bool _isInductiveRecursor(String name) {
  final dot = name.indexOf('.');
  if (dot < 0) return false;
  final suffix = name.substring(dot + 1);
  return suffix == 'ind' || suffix == 'rec' || suffix == 'rect';
}

/// Check an annotated member's recursion against its lexicographic
/// termination measure.
///
/// The measure names value parameters `(p1, ..., pn)`. At every
/// recursive call, the first position `i` whose argument is not
/// syntactically the caller's unshadowed parameter `pi` must pass a
/// strict sub-term of `pi`. Every earlier position must pass that same
/// parameter. A strict sub-term is a pattern binder from a match on
/// `pi`, a pattern binder of a match on such a binder (transitively),
/// or a step binder of a data recursor whose scrutinee is such a
/// sub-term. An unapplied self-reference is rejected.
///
/// The body and the return type are walked with no sub-terms in scope,
/// so a call there cannot decrease the measure. Parameter types and
/// type-parameter bounds are walked with no parameter in scope either.
void _checkMeasuredRecursion(SFunKind kind, List<String> measure) {
  final paramIndex = <String, int>{
    for (var i = 0; i < kind.params.length; i++) kind.params[i].$1: i,
  };
  final explicitTypeParamCount = _explicitTypeParamCount(kind);
  final valueParamCount = kind.params.length;
  final emptySubTerms = <String, Set<String>>{
    for (final p in measure) p: <String>{},
  };
  final initialShadowed = <String>{
    for (final tp in kind.typeParams) tp.name,
    for (final p in kind.params) p.$1,
  };
  const initialMasked = <String>{};

  /// Enter a binder named [name]: it masks any same-named parameter and
  /// rebinds any same-named sub-term entry.
  ({
    Map<String, Set<String>> subTerms,
    Set<String> shadowed,
    Set<String> masked,
  })
  bind(
    String name,
    Map<String, Set<String>> subTerms,
    Set<String> shadowed,
    Set<String> masked,
  ) {
    if (name == '_') {
      return (subTerms: subTerms, shadowed: shadowed, masked: masked);
    }
    return (
      subTerms: {
        for (final e in subTerms.entries) e.key: {...e.value}..remove(name),
      },
      shadowed: {...shadowed, name},
      masked: subTerms.containsKey(name) ? {...masked, name} : masked,
    );
  }

  /// Record that [binders] are pattern binders of a match on a term that
  /// descends from each parameter in [sources].
  Map<String, Set<String>> addSubTerms(
    Map<String, Set<String>> subTerms,
    Iterable<String> binders,
    Set<String> sources,
  ) => {
    for (final e in subTerms.entries)
      e.key:
          sources.contains(e.key)
              ? {...e.value, ...binders.where((b) => b != '_')}
              : e.value,
  };

  /// The parameters a scrutinee descends from: the parameter itself, or
  /// the parameter whose sub-term set contains the scrutinee's name.
  Set<String> sourcesOf(
    SExpr scrutinee,
    Map<String, Set<String>> subTerms,
    Set<String> masked,
  ) {
    final k = scrutinee.kind;
    if (k is! SIdentKind) return const <String>{};
    final n = k.name;
    final sources = <String>{};
    if (!masked.contains(n) && subTerms.containsKey(n)) sources.add(n);
    for (final e in subTerms.entries) {
      if (e.value.contains(n)) sources.add(e.key);
    }
    return sources;
  }

  String describeArg(SExpr arg) {
    final k = arg.kind;
    return k is SIdentKind ? '`${k.name}`' : 'a compound term';
  }

  void checkCall(
    String callee,
    List<SExpr> args,
    DoxaSpan span,
    Map<String, Set<String>> subTerms,
    Set<String> masked,
  ) {
    var offset = 0;
    if (explicitTypeParamCount > 0 &&
        args.length == explicitTypeParamCount + valueParamCount) {
      offset = explicitTypeParamCount;
    } else if (args.length != valueParamCount) {
      throw DecreasesNotDecreasing(
        callee,
        measure,
        'the call passes ${args.length} argument(s); `${kind.name}` takes '
        '$valueParamCount value parameter(s)'
        '${explicitTypeParamCount > 0 ? ' plus $explicitTypeParamCount explicit type argument(s)' : ''}',
        span,
      );
    }
    var firstDifference = -1;
    for (var k = 0; k < measure.length; k++) {
      if (firstDifference >= 0) break;
      final p = measure[k];
      final arg = args[offset + paramIndex[p]!];
      final argKind = arg.kind;
      final argName = argKind is SIdentKind ? argKind.name : null;
      if (argName == p && !masked.contains(p)) continue;
      if (argName != null && subTerms[p]!.contains(argName)) {
        firstDifference = k;
        continue;
      }
      throw DecreasesNotDecreasing(
        callee,
        measure,
        'position $k must pass a strict sub-term of `$p`, '
        'but the call passes ${describeArg(arg)}',
        span,
      );
    }
    if (firstDifference < 0) {
      final passed = [
        for (final p in measure) describeArg(args[offset + paramIndex[p]!]),
      ];
      throw DecreasesNotDecreasing(
        callee,
        measure,
        'the call passes (${passed.join(', ')}); no position decreases',
        span,
      );
    }
  }

  late final void Function(
    SExpr,
    Map<String, Set<String>>,
    Set<String>,
    Set<String>,
  )
  walk;
  late final void Function(
    SExpr,
    Set<String>,
    Map<String, Set<String>>,
    Set<String>,
    Set<String>,
  )
  walkStep;
  walkStep = (step, sources, subTerms, shadowed, masked) {
    if (step.kind is! SLamKind) return;
    final lam = step.kind as SLamKind;
    if (lam.domain != null) {
      walk(lam.domain!, subTerms, shadowed, masked);
    }
    final next = bind(lam.param, subTerms, shadowed, masked);
    walk(
      lam.body,
      addSubTerms(next.subTerms, [lam.param], sources),
      next.shadowed,
      next.masked,
    );
  };

  walk = (expr, subTerms, shadowed, masked) {
    switch (expr.kind) {
      case SIdentKind(:final name):
        if (name == kind.name && !shadowed.contains(name)) {
          throw DecreasesNotDecreasing(
            kind.name,
            measure,
            '`$name` is referenced without its arguments; '
            'the call cannot be checked',
            expr.span,
          );
        }
      case SLevelAppKind(:final target):
        walk(target, subTerms, shadowed, masked);
      case STypeKind():
      case SPropKind():
      case SSPropKind():
        return;
      case SDotKind(:final qualifier):
        walk(qualifier, subTerms, shadowed, masked);
      case SAppKind():
        final (head, args) = _flattenApp(expr);
        final callName = _plainIdentName(head);
        if (callName != null &&
            callName == kind.name &&
            !shadowed.contains(callName)) {
          checkCall(callName, args, expr.span, subTerms, masked);
          for (final arg in args) {
            walk(arg, subTerms, shadowed, masked);
          }
          return;
        }
        final headName = _flattenDottedIdent(head);
        final isInd = headName != null && _isInductiveRecursor(headName);
        if (isInd && args.length >= 4) {
          final sources = sourcesOf(args[3], subTerms, masked);
          walk(args[0], subTerms, shadowed, masked);
          walk(args[1], subTerms, shadowed, masked);
          walkStep(args[2], sources, subTerms, shadowed, masked);
          walk(args[3], subTerms, shadowed, masked);
          for (var i = 4; i < args.length; i++) {
            walk(args[i], subTerms, shadowed, masked);
          }
          return;
        }
        walk(head, subTerms, shadowed, masked);
        for (final arg in args) {
          walk(arg, subTerms, shadowed, masked);
        }
      case SEqKind(:final lhs, :final rhs) ||
          SAppendKind(:final lhs, :final rhs):
        walk(lhs, subTerms, shadowed, masked);
        walk(rhs, subTerms, shadowed, masked);
      case SLamKind(:final param, :final domain, :final body):
        if (domain != null) walk(domain, subTerms, shadowed, masked);
        final next = bind(param, subTerms, shadowed, masked);
        walk(body, next.subTerms, next.shadowed, next.masked);
      case SPiKind(:final param, :final domain, :final codomain):
        walk(domain, subTerms, shadowed, masked);
        if (param == null) {
          walk(codomain, subTerms, shadowed, masked);
        } else {
          final next = bind(param, subTerms, shadowed, masked);
          walk(codomain, next.subTerms, next.shadowed, next.masked);
        }
      case SLetKind(:final param, :final domain, :final bound, :final body):
        if (domain != null) walk(domain, subTerms, shadowed, masked);
        walk(bound, subTerms, shadowed, masked);
        final next = bind(param, subTerms, shadowed, masked);
        walk(body, next.subTerms, next.shadowed, next.masked);
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        walk(scrutinee, subTerms, shadowed, masked);
        if (motive != null) walk(motive, subTerms, shadowed, masked);
        final sources = sourcesOf(scrutinee, subTerms, masked);
        for (final arm in cases) {
          switch (arm) {
            case SMatchCase(:final binders, :final body):
              var st = subTerms;
              var sh = shadowed;
              var mk = masked;
              for (final b in binders) {
                final next = bind(b, st, sh, mk);
                st = next.subTerms;
                sh = next.shadowed;
                mk = next.masked;
              }
              walk(body, addSubTerms(st, binders, sources), sh, mk);
            case SWildcardCase(:final body):
              walk(body, subTerms, shadowed, masked);
          }
        }
      case SQuotKind(:final carrier, :final relation):
        walk(carrier, subTerms, shadowed, masked);
        walk(relation, subTerms, shadowed, masked);
      case SQuotMkKind(:final arg):
        walk(arg, subTerms, shadowed, masked);
      case SQuotLiftKind(:final fn, :final proof):
        walk(fn, subTerms, shadowed, masked);
        walk(proof, subTerms, shadowed, masked);
      case SQuotSoundKind(:final proof):
        walk(proof, subTerms, shadowed, masked);
      case SQuotIndKind(:final proof):
        walk(proof, subTerms, shadowed, masked);
      case SCalcHoleKind():
        break;
      case SCalcKind(:final steps):
        for (final step in steps) {
          walk(step.lhs, subTerms, shadowed, masked);
          walk(step.rhs, subTerms, shadowed, masked);
          walk(step.proof, subTerms, shadowed, masked);
        }
      case SIntersectionKind(:final constraints):
        for (final constraint in constraints) {
          walk(constraint, subTerms, shadowed, masked);
        }
      case SByKind(:final steps):
        var found = false;
        _visitTacticExpressions(
          steps,
          shadowed: shadowed,
          onExpr: (expr, scope) {
            if (!found && _hasRecursiveReferenceAt(expr, {kind.name}, scope)) {
              found = true;
            }
          },
        );
        if (found) {
          throw RecursionInTacticBlock(kind.name, expr.span);
        }
        return;
    }
  };

  walk(kind.body, emptySubTerms, initialShadowed, initialMasked);
  walk(kind.returnType, emptySubTerms, initialShadowed, initialMasked);
  for (final p in kind.params) {
    walk(p.$2, emptySubTerms, const <String>{}, const <String>{});
  }
  for (final tp in kind.typeParams) {
    final bound = tp.kind;
    if (bound != null) {
      walk(bound, emptySubTerms, const <String>{}, const <String>{});
    }
  }
}

/// What a local identifier currently resolves to in the structural walker.
enum _StructuralRef {
  /// The caller's unshadowed designated parameter.
  designated,

  /// A strict syntactic subterm of the designated parameter.
  subterm,

  /// Any other local binding (ordinary lambda, let, Pi, IH, or non-source
  /// match or recursor binder).
  other,
}

/// Scope-aware walker for the structural-recursion rule.
final class _StructuralRecursionWalker {
  final SFunKind kind;
  final Set<String> blockMembers;
  final Map<String, int> memberDeclIdxs;
  final Map<String, int> memberTypeParamCounts;
  final Map<String, int> memberValueParamCounts;
  final String callerName;
  final List<_CrossCall> unguardedCrossCalls;
  final Map<String, DataDecl> dataByName;
  final String? designated;

  _StructuralRecursionWalker({
    required this.kind,
    required this.blockMembers,
    required this.memberDeclIdxs,
    required this.memberTypeParamCounts,
    required this.memberValueParamCounts,
    required this.callerName,
    required this.unguardedCrossCalls,
    required List<DataDecl> dataDecls,
    required this.designated,
  }) : dataByName = {for (final d in dataDecls) d.name: d};

  void run() {
    final initial = <String, _StructuralRef>{
      for (final tp in kind.typeParams) tp.name: _StructuralRef.other,
      for (final p in kind.params) p.$1: _StructuralRef.other,
    };
    final designatedName = designated;
    if (designatedName != null) {
      initial[designatedName] = _StructuralRef.designated;
    }
    walk(kind.body, initial);
    walk(kind.returnType, initial);

    var typeScope = <String, _StructuralRef>{};
    for (final tp in kind.typeParams) {
      final bound = tp.kind;
      if (bound != null) walk(bound, typeScope);
      typeScope = _bind(typeScope, tp.name, _StructuralRef.other);
    }
    var paramScope = typeScope;
    for (final p in kind.params) {
      walk(p.$2, paramScope);
      paramScope = _bind(paramScope, p.$1, _StructuralRef.other);
    }
  }

  Map<String, _StructuralRef> _bind(
    Map<String, _StructuralRef> scope,
    String name,
    _StructuralRef ref,
  ) {
    if (name == '_') return scope;
    return {...scope, name: ref};
  }

  _StructuralRef? _refOfIdent(SExpr expr, Map<String, _StructuralRef> scope) {
    final k = expr.kind;
    if (k is! SIdentKind) return null;
    return scope[k.name];
  }

  bool _isSourceIdent(SExpr expr, Map<String, _StructuralRef> scope) {
    final ref = _refOfIdent(expr, scope);
    return ref == _StructuralRef.designated || ref == _StructuralRef.subterm;
  }

  void _checkBlockCall(
    String calleeName,
    List<SExpr> args,
    DoxaSpan callSpan,
    Map<String, _StructuralRef> scope,
  ) {
    final typeArgs = memberTypeParamCounts[calleeName];
    final valueArgs = memberValueParamCounts[calleeName];
    var offset = 0;
    if (typeArgs != null && valueArgs != null) {
      if (typeArgs > 0 && args.length == typeArgs + valueArgs) {
        offset = typeArgs;
      } else if (args.length != valueArgs) {
        throw NonStructuralRecursion(calleeName, callSpan);
      }
    }
    if (args.isEmpty) {
      throw NonStructuralRecursion(calleeName, callSpan);
    }
    final calleeIdx = memberDeclIdxs[calleeName] ?? 0;
    if (valueArgs != null && calleeIdx >= valueArgs) {
      throw NonStructuralRecursion(calleeName, callSpan);
    }
    final argIndex = offset + calleeIdx;
    if (argIndex < 0 || argIndex >= args.length) {
      throw NonStructuralRecursion(calleeName, callSpan);
    }
    final designatedArg = args[argIndex];
    final ref = _refOfIdent(designatedArg, scope);
    if (ref == _StructuralRef.subterm) return;
    if (ref == _StructuralRef.designated) {
      if (calleeName == callerName || callerName.isEmpty) {
        throw NonStructuralRecursion(calleeName, callSpan);
      }
      unguardedCrossCalls.add(_CrossCall(callerName, calleeName, callSpan));
      return;
    }
    throw NonStructuralRecursion(calleeName, callSpan);
  }

  void _walkRecursorMethod(
    SExpr method,
    Map<String, _StructuralRef> scope,
    int ctorArgCount,
    bool source,
  ) {
    var probe = method;
    for (var i = 0; i < ctorArgCount; i++) {
      final k = probe.kind;
      if (k is! SLamKind) {
        // The method does not bind all constructor arguments; walk it with
        // no added subterms.
        walk(method, scope);
        return;
      }
      probe = k.body;
    }
    var current = method;
    var currentScope = scope;
    for (var i = 0; i < ctorArgCount; i++) {
      final lam = current.kind as SLamKind;
      final domain = lam.domain;
      if (domain != null) walk(domain, currentScope);
      currentScope = _bind(
        currentScope,
        lam.param,
        source ? _StructuralRef.subterm : _StructuralRef.other,
      );
      current = lam.body;
    }
    // Remaining binders (induction hypotheses and other lambdas) are
    // ordinary binders and are not strict subterms.
    walk(current, currentScope);
  }

  bool _walkRecursorApp(
    String headName,
    List<SExpr> args,
    Map<String, _StructuralRef> scope,
  ) {
    final dot = headName.lastIndexOf('.');
    if (dot <= 0) return false;
    final dataName = headName.substring(0, dot);
    final data = dataByName[dataName];
    if (data == null) return false;
    final paramCount = data.params.length;
    final motiveIndex = paramCount;
    final indexStart = motiveIndex + 1;
    final indexCount = data.indices.length;
    final methodStart = indexStart + indexCount;
    final methodCount = data.ctors.length;
    final scrutineeIndex = methodStart + methodCount;
    final required = scrutineeIndex + 1;
    if (args.length < required) return false;

    for (var i = 0; i < methodStart; i++) {
      walk(args[i], scope);
    }
    final scrutinee = args[scrutineeIndex];
    final source = _isSourceIdent(scrutinee, scope);
    for (var i = 0; i < methodCount; i++) {
      _walkRecursorMethod(
        args[methodStart + i],
        scope,
        data.ctors[i].args.length,
        source,
      );
    }
    walk(scrutinee, scope);
    for (var i = scrutineeIndex + 1; i < args.length; i++) {
      walk(args[i], scope);
    }
    return true;
  }

  void walk(SExpr expr, Map<String, _StructuralRef> scope) {
    switch (expr.kind) {
      case SIdentKind(:final name):
        if (blockMembers.contains(name) && !scope.containsKey(name)) {
          // Unapplied block-member reference, e.g. `f` used as a value.
          // Reject: we can't verify the eventual call site.
          throw NonStructuralRecursion(name, expr.span);
        }
        return;
      case SLevelAppKind(:final target):
        walk(target, scope);
        return;
      case STypeKind() || SPropKind() || SSPropKind() || SCalcHoleKind():
        return;
      case SDotKind(:final qualifier):
        // Walk the qualifier for shadowing purposes, but don't flag a bare
        // dotted reference like `Foo.bar` against block names.
        walk(qualifier, scope);
        return;
      case SEqKind(:final lhs, :final rhs) ||
          SAppendKind(:final lhs, :final rhs):
        walk(lhs, scope);
        walk(rhs, scope);
        return;
      case SAppKind():
        final (head, args) = _flattenApp(expr);
        final headName = _plainIdentName(head);
        if (headName != null &&
            blockMembers.contains(headName) &&
            !scope.containsKey(headName)) {
          _checkBlockCall(headName, args, expr.span, scope);
          // Walk every argument, including argument zero, so nested
          // recursive calls cannot escape the check.
          for (final arg in args) {
            walk(arg, scope);
          }
          return;
        }
        final flatHeadName = _flattenDottedIdent(head);
        if (flatHeadName != null &&
            _isInductiveRecursor(flatHeadName) &&
            _walkRecursorApp(flatHeadName, args, scope)) {
          return;
        }
        walk(head, scope);
        for (final arg in args) {
          walk(arg, scope);
        }
        return;
      case SLamKind(:final param, :final domain, :final body):
        if (domain != null) walk(domain, scope);
        walk(body, _bind(scope, param, _StructuralRef.other));
        return;
      case SPiKind(:final param, :final domain, :final codomain):
        walk(domain, scope);
        walk(
          codomain,
          param == null ? scope : _bind(scope, param, _StructuralRef.other),
        );
        return;
      case SLetKind(:final param, :final domain, :final bound, :final body):
        if (domain != null) walk(domain, scope);
        walk(bound, scope);
        walk(body, _bind(scope, param, _StructuralRef.other));
        return;
      case SMatchKind(:final scrutinee, :final motive, :final cases):
        walk(scrutinee, scope);
        if (motive != null) walk(motive, scope);
        final source = _isSourceIdent(scrutinee, scope);
        for (final arm in cases) {
          switch (arm) {
            case SMatchCase(:final binders, :final body):
              var armScope = scope;
              for (final binder in binders) {
                armScope = _bind(
                  armScope,
                  binder,
                  source ? _StructuralRef.subterm : _StructuralRef.other,
                );
              }
              walk(body, armScope);
            case SWildcardCase(:final body):
              walk(body, scope);
          }
        }
        return;
      case SQuotKind(:final carrier, :final relation):
        walk(carrier, scope);
        walk(relation, scope);
        return;
      case SQuotMkKind(:final arg):
        walk(arg, scope);
        return;
      case SQuotLiftKind(:final fn, :final proof):
        walk(fn, scope);
        walk(proof, scope);
        return;
      case SQuotSoundKind(:final proof):
        walk(proof, scope);
        return;
      case SQuotIndKind(:final proof):
        walk(proof, scope);
        return;
      case SCalcKind(:final steps):
        for (final step in steps) {
          walk(step.lhs, scope);
          walk(step.rhs, scope);
          walk(step.proof, scope);
        }
        return;
      case SIntersectionKind(:final constraints):
        for (final constraint in constraints) {
          walk(constraint, scope);
        }
        return;
      case SByKind(:final steps):
        var found = false;
        _visitTacticExpressions(
          steps,
          shadowed: scope.keys.toSet(),
          onExpr: (expr, shadowedScope) {
            if (!found &&
                _hasRecursiveReferenceAt(expr, blockMembers, shadowedScope)) {
              found = true;
            }
          },
        );
        if (found) {
          throw RecursionInTacticBlock(callerName, expr.span);
        }
        return;
    }
  }
}

/// Visit the expressions embedded in a `by` block's tactic steps,
/// threading the names the steps introduce.
///
/// [SByKind.steps] holds alternatives; each is a sequence of steps.
/// Every alternative starts from [shadowed] and runs its steps in
/// order. [onExpr] sees every embedded expression together with the
/// shadow set in effect at that step: a name introduced by an earlier
/// step (`intro`, `cases`, `induction`, `have`) masks a same-named
/// local or top-level binding from that point on.
///
/// This traversal answers which explicit expressions the block mentions
/// and which names are in scope for each. Generated proof terms are
/// scanned separately after elaboration.
void _visitTacticExpressions(
  List<List<STacticStep>> alternatives, {
  required Set<String> shadowed,
  required void Function(SExpr expr, Set<String> shadowed) onExpr,
}) {
  for (final steps in alternatives) {
    var scope = shadowed;
    for (final step in steps) {
      switch (step) {
        case STacticExact(:final expr):
          onExpr(expr, scope);
        case STacticApply(:final expr):
          onExpr(expr, scope);
        case STacticRewrite(:final expr):
          onExpr(expr, scope);
        case STacticSimp(:final lemmas):
          for (final lemma in lemmas) {
            onExpr(lemma, scope);
          }
        case STacticHave(:final name, :final type, :final proof):
          // The fact is not in scope in its own type or proof.
          if (proof != null) onExpr(proof, scope);
          onExpr(type, scope);
          scope = {...scope, name};
        case STacticIntro(:final name):
          if (name != null) scope = {...scope, name};
        case STacticCases(:final name):
          scope = {...scope, name};
        case STacticInduction(:final name):
          scope = {...scope, name};
        case STacticAuto():
        case STacticOmega():
          // Generated proof terms are scanned after elaboration.
          break;
        case STacticRefl():
        case STacticRevert():
        case STacticTrivial():
        case STacticConstructor():
          // No embedded expression and no introduced name.
          break;
      }
    }
  }
}

/// True iff [expr] contains any unshadowed reference to a name in
/// [blockMembers]. Used by [_elabDecl] to decide whether a single
/// `fun` is self-recursive and therefore needs co-recursive pre-
/// registration at check-time. Non-recursive funs don't need any
/// pre-scoping (doing so over-extends Ctx and breaks the body's
/// TBound indices), so emitting a [CorecursiveGroup] for them is
/// wrong.
///
/// This scan is pure-existential: returns `true` on the first hit
/// without structural checking. Structural validity is the
/// [_checkStructuralRecursion] walker's job; this helper just
/// decides "is there recursion at all?"
bool _hasRecursiveReference(SExpr expr, Set<String> blockMembers) =>
    _hasRecursiveReferenceAt(expr, blockMembers, const <String>{});

bool _hasRecursiveReferenceAt(
  SExpr expr,
  Set<String> blockMembers,
  Set<String> shadowed,
) {
  switch (expr.kind) {
    case SIdentKind(:final name):
      return blockMembers.contains(name) && !shadowed.contains(name);
    case SLevelAppKind(:final target):
      return _hasRecursiveReferenceAt(target, blockMembers, shadowed);
    case STypeKind():
    case SPropKind():
    case SSPropKind():
      return false;
    case SDotKind(:final qualifier):
      final dotted = _flattenDottedIdent(expr);
      final qualifierName = _plainIdentName(qualifier);
      if (dotted != null &&
          blockMembers.contains(dotted) &&
          (qualifierName == null || !shadowed.contains(qualifierName))) {
        return true;
      }
      return _hasRecursiveReferenceAt(qualifier, blockMembers, shadowed);
    case SAppKind(:final fn, :final arg):
      return _hasRecursiveReferenceAt(fn, blockMembers, shadowed) ||
          _hasRecursiveReferenceAt(arg, blockMembers, shadowed);
    case SEqKind(:final lhs, :final rhs) || SAppendKind(:final lhs, :final rhs):
      return _hasRecursiveReferenceAt(lhs, blockMembers, shadowed) ||
          _hasRecursiveReferenceAt(rhs, blockMembers, shadowed);
    case SLamKind(:final param, :final domain, :final body):
      return (domain != null &&
              _hasRecursiveReferenceAt(domain, blockMembers, shadowed)) ||
          _hasRecursiveReferenceAt(body, blockMembers, {...shadowed, param});
    case SPiKind(:final param, :final domain, :final codomain):
      return _hasRecursiveReferenceAt(domain, blockMembers, shadowed) ||
          _hasRecursiveReferenceAt(
            codomain,
            blockMembers,
            param == null ? shadowed : {...shadowed, param},
          );
    case SLetKind(:final param, :final domain, :final bound, :final body):
      if (domain != null &&
          _hasRecursiveReferenceAt(domain, blockMembers, shadowed)) {
        return true;
      }
      return _hasRecursiveReferenceAt(bound, blockMembers, shadowed) ||
          _hasRecursiveReferenceAt(body, blockMembers, {...shadowed, param});
    case SMatchKind(:final scrutinee, :final motive, :final cases):
      if (_hasRecursiveReferenceAt(scrutinee, blockMembers, shadowed)) {
        return true;
      }
      if (motive != null &&
          _hasRecursiveReferenceAt(motive, blockMembers, shadowed)) {
        return true;
      }
      for (final arm in cases) {
        switch (arm) {
          case SMatchCase(:final binders, :final body):
            final extended = <String>{...shadowed};
            for (final b in binders) {
              if (b != '_') extended.add(b);
            }
            if (_hasRecursiveReferenceAt(body, blockMembers, extended)) {
              return true;
            }
          case SWildcardCase(:final body):
            if (_hasRecursiveReferenceAt(body, blockMembers, shadowed)) {
              return true;
            }
        }
      }
      return false;
    case SQuotKind(:final carrier, :final relation):
      return _hasRecursiveReferenceAt(carrier, blockMembers, shadowed) ||
          _hasRecursiveReferenceAt(relation, blockMembers, shadowed);
    case SQuotMkKind(:final arg):
      return _hasRecursiveReferenceAt(arg, blockMembers, shadowed);
    case SQuotLiftKind(:final fn, :final proof):
      return _hasRecursiveReferenceAt(fn, blockMembers, shadowed) ||
          _hasRecursiveReferenceAt(proof, blockMembers, shadowed);
    case SQuotSoundKind(:final proof):
      return _hasRecursiveReferenceAt(proof, blockMembers, shadowed);
    case SQuotIndKind(:final proof):
      return _hasRecursiveReferenceAt(proof, blockMembers, shadowed);
    case SCalcHoleKind():
      return false;
    case SCalcKind(:final steps):
      for (final step in steps) {
        if (_hasRecursiveReferenceAt(step.lhs, blockMembers, shadowed) ||
            _hasRecursiveReferenceAt(step.rhs, blockMembers, shadowed) ||
            _hasRecursiveReferenceAt(step.proof, blockMembers, shadowed)) {
          return true;
        }
      }
      return false;
    case SIntersectionKind(:final constraints):
      return constraints.any(
        (c) => _hasRecursiveReferenceAt(c, blockMembers, shadowed),
      );
    case SByKind(:final steps):
      var found = false;
      _visitTacticExpressions(
        steps,
        shadowed: shadowed,
        onExpr: (expr, scope) {
          if (!found && _hasRecursiveReferenceAt(expr, blockMembers, scope)) {
            found = true;
          }
        },
      );
      return found;
  }
}

/// Flatten a left-associated `SApp` chain into `(head, [arg1, arg2, …])`.
///
/// The parser produces `f x y z` as
/// `SApp(SApp(SApp(f, x), y), z)`: head innermost, args growing to
/// the right. This helper walks `fn` repeatedly collecting args,
/// then reverses so the returned list is in left-to-right source
/// order.
(SExpr, List<SExpr>) _flattenApp(SExpr expr) {
  final args = <SExpr>[];
  var cur = expr;
  while (cur.kind is SAppKind) {
    final app = cur.kind as SAppKind;
    args.add(app.arg);
    cur = app.fn;
  }
  return (cur, args.reversed.toList());
}

// ---------------------------------------------------------------------------
// `data` elaboration
// ---------------------------------------------------------------------------

/// Elaborate a `data` declaration into a [DataDecl].
///
/// Three passes internally:
///   1. Build the parameter telescope under a local scope.
///   2. Elaborate the signature under params scope; decompose its Pi
///      chain into indices (domains) and the target sort (final
///      codomain). Reject non-sort codomains.
///   3. Install a scratch [TopEnv] that has the data name registered
///      (so constructor signatures can reference it), then elaborate
///      each constructor type. Decompose each ctor type's Pi chain
///      into its arg telescope and result, and verify the result is
///      `TData(name, args)` with matching arity. Reject other shapes.
///
/// Intra-block ctor-name uniqueness is checked against a scratch set
/// here as well, because constructors don't go into [TopEnv.bindings],
/// so the spanOf check in [_checkDuplicate] wouldn't catch
/// ctor-vs-ctor duplicates.
/// A skeletal data declaration produced by the first-pass header
/// elaboration. Carries enough structure to be registered in a
/// scratch registry so sibling (mutual) ctors can reference it.
class _DataHeader {
  final SDataKind kind;
  final DoxaSpan span;
  final List<TelescopeEntry> params;
  final List<TelescopeEntry> indices;
  final Term sort;
  final _LocalScope paramScope;
  const _DataHeader({
    required this.kind,
    required this.span,
    required this.params,
    required this.indices,
    required this.sort,
    required this.paramScope,
  });

  /// The "partial" DataDecl used to stage this header into a scratch
  /// TopEnv while mutual ctors are being elaborated.
  ///
  /// [paramsCovariant] defaults to "every param not-covariant",
  /// safe because no ctor types have been elaborated yet, so no
  /// nested-positivity queries can succeed through this partial.
  /// The final DataDecl overrides this with the true computed
  /// covariance.
  DataDecl partial() => DataDecl(
    name: kind.name,
    params: List.unmodifiable(params),
    indices: List.unmodifiable(indices),
    sort: sort,
    ctors: const <CtorDecl>[],
    paramsCovariant: List<bool>.filled(params.length, false),
    source: kind,
    span: span,
    levelParams: kind.levelParams,
  );
}

/// Elaborate a `data` declaration's header, its params, signature
/// decomposition (indices + sort), without touching its ctors.
///
/// Returns a [_DataHeader] that can be registered as a partial
/// [DataDecl] in a scratch TopEnv. Used by both the single-data
/// elaborator ([_elabData]) and the mutual-block elaborator
/// ([_elabDataBlock]).
_DataHeader _elabDataHeader(
  TopEnv topEnv,
  DoxaSpan span,
  SDataKind kind, {
  MetaContext? metas,
}) {
  // Pass 1: parameter telescope.
  final params = <TelescopeEntry>[];
  var paramScope = const _LocalNil() as _LocalScope;
  for (final tp in kind.typeParams) {
    final paramName = tp.$1;
    final paramKind = tp.$2 ?? const SExpr(STypeKind(null), DoxaSpan.synthetic);
    final kindTerm = _elabExpr(topEnv, paramScope, paramKind, metas: metas);
    params.add(TelescopeEntry(paramName, kindTerm, paramKind.span));
    paramScope = paramScope.push(paramName);
  }

  // Pass 2: signature under params scope; peel the Pi chain into
  // indices + target sort.
  final signatureTerm = _elabExpr(
    topEnv,
    paramScope,
    kind.signature,
    metas: metas,
  );
  final indices = <TelescopeEntry>[];
  Term cursor = signatureTerm;
  var indexScope = paramScope;
  while (cursor is TPi) {
    final pi = cursor;
    final hint = pi.name;
    indices.add(TelescopeEntry(hint, pi.domain, kind.signature.span));
    indexScope = indexScope.push(hint ?? ' _idx${indices.length}');
    cursor = pi.codomain;
  }
  final sort = cursor;
  if (sort is! TType && sort is! TProp && sort is! TSProp) {
    throw DataSortNotASort(kind.name, kind.signature.span);
  }

  return _DataHeader(
    kind: kind,
    span: span,
    params: params,
    indices: indices,
    sort: sort,
    paramScope: paramScope,
  );
}

/// True iff [t] is an SProp-sorted type term, i.e., its sort is
/// [TSProp]. Used by SProp-inductive field validation.
bool _termIsSPropSorted(Term t, List<DataDecl> dataDecls) {
  while (true) {
    switch (t) {
      case TPi(:final codomain):
        t = codomain;
        continue;
      case TData(:final name):
        for (final d in dataDecls) {
          if (d.name == name) return d.sort is TSProp;
        }
        return false;
      case TQuot(:final sort):
        return sort is TSProp;
      default:
        return false;
    }
  }
}

/// True iff an argument sort is admitted by the declaration's sort.
///
/// `Type n` admits `Type m` when `subtype` proves `m <= n` under the
/// context's level constraints; symbolic and compound levels are checked
/// by that entailment. `Type n` also admits `Prop` and `SProp` arguments.
/// `Prop` and `SProp` admit arguments of any sort: `Prop` keeps the
/// large-elimination restriction and `SProp` keeps the constructor-field
/// check in `_elabDataCtors`.
bool _ctorArgSortAllowed(
  Term dataSort,
  Value argSort,
  Ctx ctx,
  DoxaSpan origin,
) {
  if (dataSort is TProp || dataSort is TSProp) return true;
  if (dataSort is! TType) return true;
  if (argSort is VProp || argSort is VSProp) return true;
  if (argSort is VType) {
    final result = subtype(
      ctx.level,
      argSort,
      VType(dataSort.level),
      dataDecls: ctx.dataDecls,
      metas: ctx.metas,
      topBindings: ctx.env.topBindings,
      span: origin,
    );
    return result is! ConvMismatch;
  }
  return false;
}

/// Elaborate the ctors of a single data declaration.
///
/// [scratchEnv] must already include all mutually-declared data
/// decls as partial [DataDecl]s (so sibling names resolve during
/// ctor-type elaboration). [mutualNames] is the full set of
/// mutually-declared names, used for strict-positivity checking
/// across the block.
List<CtorDecl> _elabDataCtors(
  _DataHeader header,
  TopEnv scratchEnv,
  Set<String> mutualNames, {
  MetaContext? metas,
}) {
  final ctors = <CtorDecl>[];
  final kind = header.kind;
  final params = header.params;
  final indices = header.indices;
  // Build an `_ElabState` with params pushed under their real Value-
  // level types (evaluated from the elaborated kindTerms). This
  // matches the lazy-motive discipline in `_buildFunBody` /
  // `_buildFunType`: SApp's check-mode arg elab requires correct
  // binder types, so we can't use the `_shimState` unknown marker
  // for params.
  var ctorState = _shimState(scratchEnv, const _LocalNil(), metas: metas);
  var teleEnv = ctorState.ctx.env;
  for (final p in params) {
    final paramTypeV = eval(p.type, teleEnv);
    ctorState = ctorState.push(p.name ?? '_', paramTypeV);
    teleEnv = ctorState.ctx.env;
  }
  for (final sctor in kind.ctors) {
    final (ctorType, _) = _inferExpr(ctorState, sctor.type);
    // Walk the Pi chain: each domain is an arg-telescope entry; the
    // final codomain must be the saturated data type.
    final args = <TelescopeEntry>[];
    Term cc = ctorType;
    var argScope = header.paramScope;
    while (cc is TPi) {
      final pi = cc;
      final hint = pi.name;
      args.add(TelescopeEntry(hint, pi.domain, sctor.type.span));
      argScope = argScope.push(hint ?? ' _arg${args.length}');
      cc = pi.codomain;
    }
    // Final codomain: must be TData(kind.name, args) with exactly
    // params.length + indices.length arguments.
    if (cc is! TData) {
      throw CtorResultShapeMismatch(
        kind.name,
        sctor.name,
        sctor.span,
        'constructor result must be the inductive type \'${kind.name}\' '
        'applied to its parameters and indices; got '
        '${cc.runtimeType}',
      );
    }
    final ccData = cc;
    if (ccData.name != kind.name) {
      throw CtorResultShapeMismatch(
        kind.name,
        sctor.name,
        sctor.span,
        'constructor result is \'${ccData.name}\' but this declaration '
        'is for \'${kind.name}\'',
      );
    }
    final expectedArity = params.length + indices.length;
    if (ccData.args.length != expectedArity) {
      throw CtorResultShapeMismatch(
        kind.name,
        sctor.name,
        sctor.span,
        'constructor result applied to ${ccData.args.length} argument'
        '${ccData.args.length == 1 ? '' : 's'}, expected $expectedArity '
        '(${params.length} parameter${params.length == 1 ? '' : 's'} + '
        '${indices.length} ind'
        '${indices.length == 1 ? 'ex' : 'ices'})',
      );
    }
    // SProp field validation: all constructor fields must be SProp-sorted.
    if (header.sort is TSProp) {
      for (final arg in args) {
        if (!_termIsSPropSorted(arg.type, scratchEnv.dataDecls)) {
          throw SPropFieldNotProofIrrelevant(arg.name ?? '_', arg.span);
        }
      }
    }

    // Argument-sort check. The sort is computed by the kernel's `infer`
    // under the parameters and preceding arguments, not by a second
    // sort implementation.
    var sortCtx = ctorState.ctx;
    for (var i = 0; i < args.length; i++) {
      final argSort = infer(sortCtx, args[i].type);
      if (!_ctorArgSortAllowed(header.sort, argSort, sortCtx, args[i].span)) {
        throw DataCtorArgSortMismatch(
          kind.name,
          sctor.name,
          i,
          header.sort,
          argSort,
          args[i].span,
        );
      }
      sortCtx = sortCtx.extend(eval(args[i].type, sortCtx.env));
    }

    // Result-parameter check: the result must apply the declared
    // parameters as bound variables, in order. Under the full
    // constructor telescope, parameter i (outermost first) is at
    // TBound(args.length + (params.length - 1 - i)).
    for (var i = 0; i < params.length; i++) {
      final expected = TBound(args.length + (params.length - 1 - i));
      final actual = ccData.args[i];
      if (actual != expected) {
        throw DataResultParamMismatch(
          kind.name,
          sctor.name,
          i,
          expected,
          actual,
          sctor.span,
        );
      }
    }

    // Strict positivity: each ctor arg type must have every name in
    // [mutualNames] only in strictly-positive positions (or not at all).
    // For a single-data decl, mutualNames = {kind.name}. For a mutual
    // block, mutualNames is the full set so negative occurrences of
    // ANY block member are rejected.
    for (var i = 0; i < args.length; i++) {
      if (!_strictlyPositiveInAny(
        mutualNames,
        args[i].type,
        registry: scratchEnv.dataDecls,
      )) {
        throw PositivityViolation(kind.name, sctor.name, i, args[i].span);
      }
    }

    // The result's index args start after the params.
    final resultIndices = ccData.args.sublist(params.length);
    final resultParams = ccData.args.sublist(0, params.length);

    // Close the constructor type under the data parameters. `ctorType` is
    // elaborated in the parameter context; wrapping the actual parameter
    // telescope yields the closed Pi telescope the export carries.
    Term fullType = ctorType;
    for (var i = params.length - 1; i >= 0; i--) {
      final p = params[i];
      fullType = TPi(p.type, fullType, name: p.name, icit: Icit.implicit);
    }

    ctors.add(
      CtorDecl(
        dataName: kind.name,
        name: sctor.name,
        args: List.unmodifiable(args),
        resultIndices: List.unmodifiable(resultIndices),
        resultParams: List.unmodifiable(resultParams),
        type: fullType,
        source: sctor,
        span: sctor.span,
      ),
    );
  }

  return ctors;
}

/// Build the `T.rec` TopBinding for a fully-elaborated [DataDecl].
///
/// Shared between the single-data and mutual-block paths. The binding
/// Build the `T.rec` TopBinding(s) for a fully-elaborated [DataDecl].
///
/// Recursor binding structure (the multi-recursor bridge, full
/// universe polymorphism would collapse these into a single
/// sort-polymorphic recursor):
///
///   * `T.rec`, emitted for every inductive. Motive target sort = data's declared
///     sort. For Prop data this is the J-rule-shape recursor; for
///     Type data this is the induction-over-values recursor.
///   * `T.ind`, emitted for Type-sorted data. Motive target sort =
///     `Prop`. The "Prop-motive" variant: sound for every inductive (Type → Prop
///     elimination has no singleton restriction), used for proving
///     Prop-sorted properties by induction on values. Needed for
///     `plus_zero`/`plus_succ`/`plus_comm` style proofs.
///   * `T.rect`, emitted for Prop-sorted data that admits SPEC §8.2
///     singleton elimination. Motive target sort = `Type 0`. The
///     "large-elim" variant, used for Eq.rec-style transport. Only
///     emitted when [admitsSingletonElim] holds.
///
/// Matches Coq's `_rec` / `_ind` / `_rect` naming conventions.
List<TopBinding> _makeRecBindings(
  TopEnv env,
  DataDecl dataDecl,
  DoxaSpan span, {
  List<DataDecl>? block,
}) {
  // SProp-sorted data: only the default .rec (no .ind/.rect).
  // The motive sort stays as SProp; elimination into Type is forbidden.
  final dataLevels = <Level>[
    for (var i = 0; i < dataDecl.levelParams.length; i++) LVar(i),
  ];
  final recLevelParams = dataDecl.levelParams;
  if (dataDecl.sort is TSProp) {
    return [
      TopBinding(
        name: '${dataDecl.name}.rec',
        type: synthRecursorType(dataDecl, motiveSort: const TSProp()),
        term: TRec(
          dataDecl.name,
          motiveSort: const TSProp(),
          levels: dataLevels,
        ),
        span: span,
        levelParams: recLevelParams,
      ),
    ];
  }

  final bindings = <TopBinding>[
    TopBinding(
      name: '${dataDecl.name}.rec',
      type: synthRecursorType(dataDecl),
      term: TRec(dataDecl.name, levels: dataLevels),
      span: span,
      levelParams: recLevelParams,
    ),
  ];
  // Auto-emit T.ind (Prop motive) for Type-sorted data. Always valid,
  // Type → Prop has no restriction, and required for proof-
  // producing induction (e.g. plus_zero/plus_comm-style proofs).
  if (dataDecl.sort is! TProp) {
    bindings.add(
      TopBinding(
        name: '${dataDecl.name}.ind',
        type: synthRecursorType(dataDecl, motiveSort: const TProp()),
        term: TRec(
          dataDecl.name,
          motiveSort: const TProp(),
          levels: dataLevels,
        ),
        span: span,
        levelParams: recLevelParams,
      ),
    );
  }
  // Auto-emit T.rect for Prop-sorted singleton-admitting inductives.
  // admitsSingletonElim runs on the elab-time Ctx, at this point the
  // data decl has already been registered (by _elabData, which calls
  // this helper after the DataDecl is built and added in the
  // decl-result path). A mutual block passes every member as [block] so
  // singleton elimination sees sibling-typed constructor arguments; the
  // single-data path registers only [dataDecl].
  if (dataDecl.sort is TProp) {
    final members = block ?? <DataDecl>[dataDecl];
    final ctx =
        TopEnv(
          env.bindings,
          [...env.dataDecls, ...members],
          env.classRegistry,
          env.namespaceBindings,
          env.importState,
        ).toCtx();
    if (admitsSingletonElim(dataDecl, ctx)) {
      bindings.add(
        TopBinding(
          name: '${dataDecl.name}.rect',
          type: synthRecursorType(dataDecl, motiveSort: const TType(_l0)),
          term: TRec(
            dataDecl.name,
            motiveSort: const TType(_l0),
            levels: dataLevels,
          ),
          span: span,
          levelParams: recLevelParams,
        ),
      );
    }
  }
  return bindings;
}

/// Build the combined block-recursor bindings for a mutual data block.
///
/// Supported shape: two or more members sharing one parameter telescope,
/// with a per-member index telescope. A block whose members have different
/// parameter telescopes gets no combined heads; its per-member
/// `T.rec`/`T.ind`/`T.rect` bindings remain. That shape is a surface
/// decision for the owner, not a per-member parameter form. See
/// `docs/MUTUAL_RECURSOR_DESIGN.md`.
///
/// For each member, with `<suffix>` the member name followed by the
/// other member names in block order:
///
///   * `<suffix>.rec`, always. Motive sorts are each member's declared
///     sort.
///   * `<suffix>.ind`, when every member is Type-sorted. Motive sort is
///     `Prop` for every member.
///   * `<suffix>.rect`, when every member is Prop-sorted and admits
///     SPEC §8.2 singleton elimination in the block context. Motive
///     sort is `Type 0` for every member.
///
/// The bindings are ordinary flat top-level names. Resolution goes
/// through the dotted-name flatten and the flat `TopEnv` lookup, not
/// through a namespace entry. The type is [synthMutualRecursorType];
/// the term is [TMutualRec] with the block member names in declaration
/// order and every constructor in block order. Each binding carries the
/// eliminated member's span.
List<TopBinding> _makeBlockRecBindings(TopEnv env, List<DataDecl> block) {
  if (block.length < 2) return const <TopBinding>[];
  final shared = block.first;
  for (final d in block.skip(1)) {
    if (d.params.length != shared.params.length) {
      return const <TopBinding>[];
    }
    for (var i = 0; i < shared.params.length; i++) {
      if (d.params[i].type != shared.params[i].type) {
        return const <TopBinding>[];
      }
    }
  }

  final members = <String>[for (final d in block) d.name];
  final branches = <String>[
    for (final d in block)
      for (final c in d.ctors) c.name,
  ];
  final everyType = block.every((d) => d.sort is TType);
  final everyProp = block.every((d) => d.sort is TProp);
  var everySingletonElim = everyProp;
  if (everySingletonElim) {
    // Singleton elimination runs in a context where every block member
    // is registered, matching the per-member binding site that adds its
    // own decl to the registry.
    final ctx =
        TopEnv(
          env.bindings,
          [...env.dataDecls, ...block],
          env.classRegistry,
          env.namespaceBindings,
          env.importState,
        ).toCtx();
    everySingletonElim = block.every((d) => admitsSingletonElim(d, ctx));
  }

  final combinedLevelParams = <String>[for (final d in block) ...d.levelParams];
  final combinedLevels = <Level>[
    for (var i = 0; i < combinedLevelParams.length; i++) LVar(i),
  ];
  final bindings = <TopBinding>[];
  for (var i = 0; i < block.length; i++) {
    final member = block[i];
    final prefix = <String>[
      member.name,
      for (var j = 0; j < block.length; j++)
        if (j != i) block[j].name,
    ].join('.');
    void emit(String suffix, List<Term?> motiveSorts) {
      bindings.add(
        TopBinding(
          name: '$prefix.$suffix',
          type: synthMutualRecursorType(block, member.name, motiveSorts),
          term: TMutualRec(
            members,
            member.name,
            motiveSorts,
            branches,
            levels: combinedLevels,
          ),
          span: member.span,
          levelParams: combinedLevelParams,
        ),
      );
    }

    emit('rec', <Term?>[for (final _ in block) null]);
    if (everyType) {
      emit('ind', <Term?>[for (final _ in block) const TProp()]);
    }
    if (everySingletonElim) {
      emit('rect', <Term?>[for (final _ in block) const TType(_l0)]);
    }
  }
  return bindings;
}

/// Elaborate a single `data` declaration into a full [DataDecl].
///
/// Orchestrates [_elabDataHeader] and [_elabDataCtors] with a
/// self-only mutual-names set. See [_elabDataBlock] for the mutual
/// case.
DataDecl _elabData(
  TopEnv topEnv,
  DoxaSpan span,
  SDataKind kind, {
  MetaContext? metas,
}) {
  // Check ctor names don't collide with each other or with existing
  // top-level names.
  //
  // A product-form record's single constructor is generated by the parser
  // and is reached only as `Record.mk`. Its name is scoped to the record,
  // so it does not join the module-wide constructor namespace: each
  // product-form record may generate its own `mk`. The exemption is
  // narrowed to a prior generated constructor: `_desugarProduct`
  // (parse.dart) gives that constructor `DoxaSpan.synthetic`, so
  // `isSynthetic` distinguishes it from a user-declared `mk` (a `val`,
  // `fun`, or sum-form constructor), which still collides. A sum-form
  // constructor keeps the module-wide check.
  final generatedProduct = kind.productFields != null;
  final ctorSeen = <String, DoxaSpan>{};
  for (final c in kind.ctors) {
    final prev = ctorSeen[c.name];
    if (prev != null) {
      throw DuplicateDeclaration(c.name, prev, c.span);
    }
    final existing = topEnv.spanOf(c.name);
    if (existing != null && !(generatedProduct && existing.isSynthetic)) {
      throw DuplicateDeclaration(
        c.name,
        existing,
        c.span,
        previousSource: _previousSource(topEnv, c.name),
      );
    }
    ctorSeen[c.name] = c.span;
  }

  _validateLevelParams(metas, kind.levelParams, span);
  final header = _elabDataHeader(topEnv, span, kind, metas: metas);
  // Scratch env with this data registered as a partial so its ctors'
  // signatures can reference the data name.
  final scratchEnv = TopEnv(
    topEnv.bindings,
    [...topEnv.dataDecls, header.partial()],
    topEnv.classRegistry,
    topEnv.namespaceBindings,
    topEnv.importState,
  );
  final ctors = _elabDataCtors(header, scratchEnv, {kind.name}, metas: metas);
  final paramsCovariant = _computeParamsCovariant(header.params, ctors);
  return DataDecl(
    name: kind.name,
    params: List.unmodifiable(header.params),
    indices: List.unmodifiable(header.indices),
    sort: header.sort,
    ctors: List.unmodifiable(ctors),
    paramsCovariant: List.unmodifiable(paramsCovariant),
    source: kind,
    span: span,
    levelParams: kind.levelParams,
  );
}

/// Elaborate a mutual `data ... and data ...` block.
///
/// Two-pass discipline:
///   1. Elaborate each member's header (params, indices, sort)
///      against the outer [topEnv], producing a [_DataHeader]. Also
///      validates each name's uniqueness against the outer env and
///      against sibling names in the same block.
///   2. Register ALL headers as partials in a single scratch env,
///      then elaborate each member's ctors against that scratch env
///      with `mutualNames = {all block member names}` so cross-
///      references resolve and positivity spans the whole block.
///
/// Returns the fully-formed [DataDecl]s in the block's declaration
/// order.
///
/// Span caveat (shared with `SFunBlockKind`): each member's produced
/// [DataDecl] carries the *block's* span, not the individual member's,
/// because the parser's `_dataBody` production does not capture
/// per-member positions. Per-member spans would need either a span
/// field on [SDataKind] (which breaks the "kind has no span"
/// invariant) or `(SDataKind, DoxaSpan)` pairs threaded through the
/// block.
List<DataDecl> _elabDataBlock(
  TopEnv topEnv,
  DoxaSpan blockSpan,
  List<SDataBlockMember> members, {
  MetaContext? metas,
}) {
  // Uniqueness: data names must be distinct within the block and not
  // collide with anything in the outer topEnv. Ctor names across all
  // block members must be distinct too. Each collision diagnostic
  // cites the per-member span (not the block span) so users see the
  // actual offending declaration (SPEC §6).
  final blockDataNames = <String, DoxaSpan>{};
  final blockCtorNames = <String, DoxaSpan>{};
  for (final m in members) {
    final d = m.data;
    final prevData = blockDataNames[d.name];
    if (prevData != null) {
      throw DuplicateDeclaration(d.name, prevData, m.span);
    }
    final existingData = topEnv.spanOf(d.name);
    if (existingData != null) {
      throw DuplicateDeclaration(
        d.name,
        existingData,
        m.span,
        previousSource: _previousSource(topEnv, d.name),
      );
    }
    blockDataNames[d.name] = m.span;
    // A product-form member's generated `mk` is scoped to its own record,
    // like the single-data path, so it does not join the block-wide
    // constructor namespace. Only a prior generated constructor (its
    // span is `DoxaSpan.synthetic`, from `_desugarProduct`) is allowed to
    // collide; a user-declared `mk` still reports a duplicate.
    final generatedProduct = d.productFields != null;
    for (final c in d.ctors) {
      final prevCtor = blockCtorNames[c.name];
      if (prevCtor != null && !(generatedProduct && prevCtor.isSynthetic)) {
        throw DuplicateDeclaration(c.name, prevCtor, c.span);
      }
      final existingCtor = topEnv.spanOf(c.name);
      if (existingCtor != null &&
          !(generatedProduct && existingCtor.isSynthetic)) {
        throw DuplicateDeclaration(
          c.name,
          existingCtor,
          c.span,
          previousSource: _previousSource(topEnv, c.name),
        );
      }
      // Ctor names also can't collide with any data name in the
      // block (unusual but check for completeness).
      final dataCollide = blockDataNames[c.name];
      if (dataCollide != null) {
        throw DuplicateDeclaration(c.name, dataCollide, c.span);
      }
      blockCtorNames[c.name] = c.span;
    }
  }

  // Pass 1: headers, elaborated in topological order so a header
  // that references a sibling (e.g. `data A : B -> Type and data B
  // : Type`) elaborates AFTER the sibling's partial is registered.
  //
  // Headers may mention siblings. Dependency detection walks each
  // member's param-kinds and signature for SIdentKind / SDotKind
  // references that match a sibling name; topological sort then drives
  // the pass-1 order. Strict cycles (e.g. `data A : B -> Type and data
  // B : A -> Type`) are rejected with a dedicated error: ordering the
  // headers cannot resolve a genuine cycle.
  final blockMemberNames = {for (final m in members) m.data.name};
  final headerDeps = <String, Set<String>>{
    for (final m in members)
      m.data.name: _collectHeaderDependencies(m.data, blockMemberNames),
  };
  final orderedIndices = _topoSortHeaders(members, headerDeps);

  final partials = <DataDecl>[];
  final elaboratedHeaders = List<_DataHeader?>.filled(members.length, null);
  for (final idx in orderedIndices) {
    final m = members[idx];
    // Each header sees `topEnv` extended with the partials of
    // already-elaborated siblings.
    final headerEnv =
        partials.isEmpty
            ? topEnv
            : TopEnv(
              topEnv.bindings,
              [...topEnv.dataDecls, ...partials],
              topEnv.classRegistry,
              topEnv.namespaceBindings,
              topEnv.importState,
            );
    _validateLevelParams(metas, m.data.levelParams, m.span);
    final h = _elabDataHeader(headerEnv, m.span, m.data, metas: metas);
    elaboratedHeaders[idx] = h;
    partials.add(h.partial());
  }
  final headers = [for (final h in elaboratedHeaders) h!];

  // Pass 2: scratch env with all partials (built by pass 1 in
  // topo order) registered, then elaborate each member's ctors
  // with mutualNames = all block member names.
  final scratchEnv = TopEnv(
    topEnv.bindings,
    [...topEnv.dataDecls, ...partials],
    topEnv.classRegistry,
    topEnv.namespaceBindings,
    topEnv.importState,
  );
  final mutualNames = blockMemberNames;

  final results = <DataDecl>[];
  for (final header in headers) {
    _validateLevelParams(metas, header.kind.levelParams, header.span);
    final ctors = _elabDataCtors(header, scratchEnv, mutualNames, metas: metas);
    final paramsCovariant = _computeParamsCovariant(header.params, ctors);
    results.add(
      DataDecl(
        name: header.kind.name,
        params: List.unmodifiable(header.params),
        indices: List.unmodifiable(header.indices),
        sort: header.sort,
        ctors: List.unmodifiable(ctors),
        paramsCovariant: List.unmodifiable(paramsCovariant),
        source: header.kind,
        span: header.span,
        levelParams: header.kind.levelParams,
      ),
    );
  }
  return results;
}

/// Walk a data member's header (param kinds + signature) collecting
/// sibling-member names referenced.
/// Used to build the dependency graph for topological ordering of
/// pass-1 header elaboration.
///
/// Shadowing is tracked the same way `_hasRecursiveReference` does:
/// a lambda/Pi/let binder shadows a matching identifier within its
/// body. (In practice, data headers don't use these shapes much,
/// but handling them correctly is cheap and matches the existing
/// walker.)
Set<String> _collectHeaderDependencies(
  SDataKind kind,
  Set<String> blockMembers,
) {
  final deps = <String>{};
  // Walk each param's kind expression.
  for (final tp in kind.typeParams) {
    final paramKind = tp.$2;
    if (paramKind != null) {
      _collectRefs(paramKind, blockMembers, const <String>{}, deps);
    }
  }
  // Walk the signature (indices + target sort).
  _collectRefs(kind.signature, blockMembers, const <String>{}, deps);
  // Self-reference doesn't count as a dependency, a header may
  // legitimately recur on its own name in indices (though this is
  // unusual and elab's positivity check fires on actual usage).
  deps.remove(kind.name);
  return deps;
}

void _collectRefs(
  SExpr expr,
  Set<String> blockMembers,
  Set<String> shadowed,
  Set<String> acc,
) {
  switch (expr.kind) {
    case SIdentKind(:final name):
      if (blockMembers.contains(name) && !shadowed.contains(name)) {
        acc.add(name);
      }
    case SLevelAppKind(:final target):
      _collectRefs(target, blockMembers, shadowed, acc);
    case STypeKind():
    case SPropKind():
    case SSPropKind():
      break;
    case SDotKind(:final qualifier):
      _collectRefs(qualifier, blockMembers, shadowed, acc);
    case SAppKind(:final fn, :final arg):
      _collectRefs(fn, blockMembers, shadowed, acc);
      _collectRefs(arg, blockMembers, shadowed, acc);
    case SEqKind(:final lhs, :final rhs) || SAppendKind(:final lhs, :final rhs):
      _collectRefs(lhs, blockMembers, shadowed, acc);
      _collectRefs(rhs, blockMembers, shadowed, acc);
    case SLamKind(:final param, :final domain, :final body):
      if (domain != null) {
        _collectRefs(domain, blockMembers, shadowed, acc);
      }
      _collectRefs(body, blockMembers, {...shadowed, param}, acc);
    case SPiKind(:final param, :final domain, :final codomain):
      _collectRefs(domain, blockMembers, shadowed, acc);
      _collectRefs(
        codomain,
        blockMembers,
        param == null ? shadowed : {...shadowed, param},
        acc,
      );
    case SLetKind(:final param, :final domain, :final bound, :final body):
      if (domain != null) {
        _collectRefs(domain, blockMembers, shadowed, acc);
      }
      _collectRefs(bound, blockMembers, shadowed, acc);
      _collectRefs(body, blockMembers, {...shadowed, param}, acc);
    case SMatchKind(:final scrutinee, :final motive, :final cases):
      _collectRefs(scrutinee, blockMembers, shadowed, acc);
      if (motive != null) {
        _collectRefs(motive, blockMembers, shadowed, acc);
      }
      for (final arm in cases) {
        switch (arm) {
          case SMatchCase(:final binders, :final body):
            final extended = <String>{...shadowed};
            for (final b in binders) {
              if (b != '_') extended.add(b);
            }
            _collectRefs(body, blockMembers, extended, acc);
          case SWildcardCase(:final body):
            _collectRefs(body, blockMembers, shadowed, acc);
        }
      }
    case SQuotKind(:final carrier, :final relation):
      _collectRefs(carrier, blockMembers, shadowed, acc);
      _collectRefs(relation, blockMembers, shadowed, acc);
    case SQuotMkKind(:final arg):
      _collectRefs(arg, blockMembers, shadowed, acc);
    case SQuotLiftKind(:final fn, :final proof):
      _collectRefs(fn, blockMembers, shadowed, acc);
      _collectRefs(proof, blockMembers, shadowed, acc);
    case SQuotSoundKind(:final proof):
      _collectRefs(proof, blockMembers, shadowed, acc);
    case SQuotIndKind(:final proof):
      _collectRefs(proof, blockMembers, shadowed, acc);
    case SCalcHoleKind():
      break;
    case SCalcKind(:final steps):
      for (final step in steps) {
        _collectRefs(step.lhs, blockMembers, shadowed, acc);
        _collectRefs(step.rhs, blockMembers, shadowed, acc);
        _collectRefs(step.proof, blockMembers, shadowed, acc);
      }
    case SIntersectionKind():
    case SByKind():
      break;
  }
}

/// Topologically sort data-block members by their header
/// dependencies. Returns the member indices in an order where each
/// member's dependencies precede it. Raises [MutualHeaderCycle] if
/// the dependency graph contains a cycle.
///
/// Uses Kahn's algorithm, simple, O(V+E), produces a deterministic
/// order for independent members (preserves source order within
/// groups of equal-depth members).
List<int> _topoSortHeaders(
  List<SDataBlockMember> members,
  Map<String, Set<String>> deps,
) {
  // indegree[i] = number of deps[members[i].name] still unresolved.
  final indegree = List<int>.filled(members.length, 0);
  final nameToIndex = <String, int>{
    for (var i = 0; i < members.length; i++) members[i].data.name: i,
  };
  // Forward edges: for each name N, `dependents[N]` = members whose
  // header depends on N.
  final dependents = <String, List<int>>{};
  for (var i = 0; i < members.length; i++) {
    final name = members[i].data.name;
    final ds = deps[name] ?? const <String>{};
    indegree[i] = ds.length;
    for (final d in ds) {
      dependents.putIfAbsent(d, () => <int>[]).add(i);
    }
  }
  // Kahn: queue all zero-indegree members in source order.
  final order = <int>[];
  final queue = <int>[
    for (var i = 0; i < members.length; i++)
      if (indegree[i] == 0) i,
  ];
  while (queue.isNotEmpty) {
    final i = queue.removeAt(0);
    order.add(i);
    final name = members[i].data.name;
    for (final dependent in dependents[name] ?? const <int>[]) {
      indegree[dependent] -= 1;
      if (indegree[dependent] == 0) queue.add(dependent);
    }
  }
  if (order.length != members.length) {
    // Cycle: every member not in `order` is part of some SCC.
    final cycleMembers = <String>[];
    for (var i = 0; i < members.length; i++) {
      if (!order.contains(i)) cycleMembers.add(members[i].data.name);
    }
    throw MutualHeaderCycle(
      cycleMembers,
      members[nameToIndex[cycleMembers.first]!].span,
    );
  }
  return order;
}

// ---------------------------------------------------------------------------
// Strict-positivity check
// ---------------------------------------------------------------------------

/// True if any name in [dataNames] appears somewhere in [term].
///
/// Used as the first-gate test: the positivity check only runs the
/// deeper analysis when forbidden names actually occur. Walks the
/// term literally without consulting the registry, a literal
/// occurrence anywhere (including inside another inductive's args)
/// counts. Nested covariance is resolved by
/// [_strictlyPositiveInAny], not by this predicate.
bool _occursInAny(Set<String> dataNames, Term term) => switch (term) {
  TType() ||
  TUnknown() ||
  TSProp() ||
  TProp() ||
  TFree() ||
  TBound() ||
  TTop() ||
  TMeta() => false,
  TData(:final name, :final args) =>
    dataNames.contains(name) || args.any((a) => _occursInAny(dataNames, a)),
  TConstr(:final args) => args.any((a) => _occursInAny(dataNames, a)),
  TRec(dataName: final recName) => dataNames.contains(recName),
  TMutualRec(:final members) => members.any(dataNames.contains),
  TApp(:final fn, :final arg) =>
    _occursInAny(dataNames, fn) || _occursInAny(dataNames, arg),
  TLam(:final domain, :final body) =>
    _occursInAny(dataNames, domain) || _occursInAny(dataNames, body),
  TLet(:final domain, :final bound, :final body) =>
    _occursInAny(dataNames, domain) ||
        _occursInAny(dataNames, bound) ||
        _occursInAny(dataNames, body),
  TPi(:final domain, :final codomain) =>
    _occursInAny(dataNames, domain) || _occursInAny(dataNames, codomain),
  TMatch(:final scrutinee, :final motive, :final cases) =>
    _occursInAny(dataNames, scrutinee) ||
        (motive != null && _occursInAny(dataNames, motive)) ||
        cases.any((c) => _occursInAny(dataNames, c.body)),
  TQuot(:final carrier, :final relation) =>
    _occursInAny(dataNames, carrier) || _occursInAny(dataNames, relation),
  TQuotMk(:final arg) => _occursInAny(dataNames, arg),
  TQuotLift(:final fn, :final proof) =>
    _occursInAny(dataNames, fn) || _occursInAny(dataNames, proof),
  TQuotSound(:final lhs, :final rhs, :final proof) =>
    _occursInAny(dataNames, lhs) ||
        _occursInAny(dataNames, rhs) ||
        _occursInAny(dataNames, proof),
  TQuotInd(:final motive, :final proof) =>
    _occursInAny(dataNames, motive) || _occursInAny(dataNames, proof),
  TProj(:final expr, fieldName: final _) => _occursInAny(dataNames, expr),
};

/// True if any name in [dataNames] appears only in strictly-positive
/// positions in [term], where [term] is the type of a constructor
/// argument.
///
/// Per SPEC §8.4: a forbidden name may appear as the head of a
/// saturated application (with the forbidden set not occurring in the
/// args), or not at all, or on the right of arrows (subterm
/// recursion). It must NOT appear on the left of an arrow (negative
/// position).
///
/// For mutual `data` blocks, [dataNames] is the full set of block
/// members, a ctor of A cannot have B (another block member) in a
/// strictly-negative position either, because the mutual fixed-point
/// would otherwise admit non-termination.
///
/// Nested positivity is handled by consulting each registered
/// inductive's [DataDecl.paramsCovariant]: a ctor arg of shape
/// `S[X]` is accepted if `S` is covariant in its param and `X` is
/// itself strictly-positive in the forbidden set. See
/// [PositivityViolation]'s doc comment for the full policy.
bool _strictlyPositiveInAny(
  Set<String> dataNames,
  Term term, {
  List<DataDecl> registry = const <DataDecl>[],
}) {
  // 1. Absent from the term → no occurrence, so positive.
  if (!_occursInAny(dataNames, term)) return true;

  // 2. Saturated-head occurrence of a forbidden name: T args where T
  //    is in dataNames and the args do not contain any of dataNames.
  if (term is TData &&
      dataNames.contains(term.name) &&
      !term.args.any((a) => _occursInAny(dataNames, a))) {
    return true;
  }

  // 3. Pi type: no dataName may occur in the domain; must be
  //    strictly-positive in the codomain.
  if (term is TPi) {
    if (_occursInAny(dataNames, term.domain)) return false;
    return _strictlyPositiveInAny(dataNames, term.codomain, registry: registry);
  }

  // 4. Nested covariant occurrence: `S args` where `S` is an OTHER
  //    (non-forbidden) inductive type, looked up in [registry], and
  //    for each arg, either dataNames don't occur in the arg or S is
  //    covariant in that arg's position AND the arg is strictly
  //    positive (recursively).
  //
  //    Canonical example: `List[Tree[A]]` where `Tree` is being
  //    defined. `List` is covariant in its first param; `Tree[A]`
  //    has `Tree` positively. So `List[Tree[A]]` is a valid ctor
  //    arg type.
  if (term is TData && !dataNames.contains(term.name)) {
    for (final d in registry) {
      if (d.name != term.name) continue;
      // Arity mismatch shouldn't happen after type-checking, be
      // defensive anyway.
      if (d.paramsCovariant.length > term.args.length) return false;
      for (var i = 0; i < term.args.length; i++) {
        final argTerm = term.args[i];
        if (!_occursInAny(dataNames, argTerm)) continue;
        // The forbidden set occurs in this arg. The arg is a param
        // slot iff i < paramsCovariant.length (indices are checked
        // against the full forbidden rule).
        final isParam = i < d.paramsCovariant.length;
        final covariantHere = isParam && d.paramsCovariant[i];
        if (!covariantHere) return false;
        if (!_strictlyPositiveInAny(dataNames, argTerm, registry: registry)) {
          return false;
        }
      }
      return true;
    }
    // S not found in registry, defensive fallthrough, reject.
    return false;
  }

  // Anything else: a dataName occurs but not in a recognised positive
  // position. Conservatively reject.
  return false;
}

/// True if [term], treated as a ctor arg type, has `TBound(boundVar)`
/// references to a specific parameter binder appearing only in
/// strictly-positive positions (never on the left of an arrow).
///
/// Used during [_elabData] finalization to compute each param's
/// covariance entry. [depth] tracks how many binders have been
/// descended past from the ctor-arg's original scope; the target
/// param-binder index shifts by +1 per binder crossed.
bool _isParamStrictlyPositive(Term term, int boundVar) =>
// TBound alone is positive — a bare bound variable reference.
// Negative positions are
// only created by appearing in a Pi domain, which is guarded
// below by explicitly refusing to enter if the param occurs
// in the domain.
switch (term) {
  TType() ||
  TUnknown() ||
  TSProp() ||
  TProp() ||
  TFree() ||
  TBound() ||
  TTop() ||
  TMeta() => true,
  TData(:final args) => args.every(
    (a) => _isParamStrictlyPositive(a, boundVar),
  ),
  TConstr(:final args) => args.every(
    (a) => _isParamStrictlyPositive(a, boundVar),
  ),
  TApp(:final fn, :final arg) =>
    _isParamStrictlyPositive(fn, boundVar) &&
        _isParamStrictlyPositive(arg, boundVar),
  // Pi: the param must NOT occur in the domain at all, and must
  // be strictly positive in the codomain (shifted by one binder).
  TPi(:final domain, :final codomain) =>
    !_boundOccursIn(domain, boundVar) &&
        _isParamStrictlyPositive(codomain, boundVar + 1),
  // Lambda / Let bodies go under a new binder too; the param
  // level shifts.
  TLam(:final domain, :final body) =>
    _isParamStrictlyPositive(domain, boundVar) &&
        _isParamStrictlyPositive(body, boundVar + 1),
  TLet(:final domain, :final bound, :final body) =>
    _isParamStrictlyPositive(domain, boundVar) &&
        _isParamStrictlyPositive(bound, boundVar) &&
        _isParamStrictlyPositive(body, boundVar + 1),
  TRec() => true,
  TMutualRec() => true,
  // Ctor signatures are types (not terms), so TMatch cannot occur
  // inside one under any well-typed shape. Kept exhaustive to keep
  // the compiler happy. Policy: conservatively treat as positive
  // (the boundVar doesn't occur); if a TMatch ever reaches this
  // walker it's a kernel invariant violation rather than a
  // positivity concern.
  TMatch() => true,
  TQuot(:final carrier, :final relation) =>
    _isParamStrictlyPositive(carrier, boundVar) &&
        _isParamStrictlyPositive(relation, boundVar),
  TQuotMk(:final arg) => _isParamStrictlyPositive(arg, boundVar),
  TQuotLift(:final fn, :final proof) =>
    _isParamStrictlyPositive(fn, boundVar) &&
        _isParamStrictlyPositive(proof, boundVar),
  TQuotSound(:final lhs, :final rhs, :final proof) =>
    _isParamStrictlyPositive(lhs, boundVar) &&
        _isParamStrictlyPositive(rhs, boundVar) &&
        _isParamStrictlyPositive(proof, boundVar),
  TQuotInd(:final motive, :final proof) =>
    _isParamStrictlyPositive(motive, boundVar) &&
        _isParamStrictlyPositive(proof, boundVar),
  TProj(:final expr, fieldName: final _) => _isParamStrictlyPositive(
    expr,
    boundVar,
  ),
};

/// Does TBound(target) occur anywhere in [term] (adjusting for binder
/// descent)?
bool _boundOccursIn(Term term, int target) => switch (term) {
  TType() ||
  TUnknown() ||
  TSProp() ||
  TProp() ||
  TFree() ||
  TTop() ||
  TMeta() => false,
  TBound(:final index) => index == target,
  TData(:final args) => args.any((a) => _boundOccursIn(a, target)),
  TConstr(:final args) => args.any((a) => _boundOccursIn(a, target)),
  TApp(:final fn, :final arg) =>
    _boundOccursIn(fn, target) || _boundOccursIn(arg, target),
  TPi(:final domain, :final codomain) =>
    _boundOccursIn(domain, target) || _boundOccursIn(codomain, target + 1),
  TLam(:final domain, :final body) =>
    _boundOccursIn(domain, target) || _boundOccursIn(body, target + 1),
  TLet(:final domain, :final bound, :final body) =>
    _boundOccursIn(domain, target) ||
        _boundOccursIn(bound, target) ||
        _boundOccursIn(body, target + 1),
  TRec() => false,
  TMutualRec() => false,
  // See comment on _isParamStrictlyPositive's TMatch case.
  TMatch() => false,
  TQuot(:final carrier, :final relation) =>
    _boundOccursIn(carrier, target) || _boundOccursIn(relation, target),
  TQuotMk(:final arg) => _boundOccursIn(arg, target),
  TQuotLift(:final fn, :final proof) =>
    _boundOccursIn(fn, target) || _boundOccursIn(proof, target),
  TQuotSound(:final lhs, :final rhs, :final proof) =>
    _boundOccursIn(lhs, target) ||
        _boundOccursIn(rhs, target) ||
        _boundOccursIn(proof, target),
  TQuotInd(:final motive, :final proof) =>
    _boundOccursIn(motive, target) || _boundOccursIn(proof, target),
  TProj(:final expr, fieldName: final _) => _boundOccursIn(expr, target),
};

/// Compute the per-parameter covariance list for an elaborated data
/// declaration's ctors.
///
/// For each param `i` (counted outermost-first, i=0 is the first
/// declared param), check that in every ctor-arg type, TBound
/// references to that param appear only in strictly-positive
/// positions (never in a Pi domain).
///
/// At a ctor-arg type's top-level scope, the binders are:
///   [args[j-1], ..., args[0], params[p-1], ..., params[0]]
/// innermost-first. So param `i` is at depth `j + (paramCount - 1 - i)`
/// for the j-th ctor arg type.
List<bool> _computeParamsCovariant(
  List<TelescopeEntry> params,
  List<CtorDecl> ctors,
) {
  final p = params.length;
  if (p == 0) return const <bool>[];
  final result = List<bool>.filled(p, true);
  for (var i = 0; i < p; i++) {
    for (final c in ctors) {
      for (var j = 0; j < c.args.length; j++) {
        final depth = j + (p - 1 - i);
        if (!_isParamStrictlyPositive(c.args[j].type, depth)) {
          result[i] = false;
          break;
        }
      }
      if (!result[i]) break;
    }
  }
  return result;
}

/// True iff the data type named [dataName] is a record (single ctor,
/// no indices).
bool _isRecord(String dataName, List<DataDecl> dataDecls) {
  for (final d in dataDecls) {
    if (d.name == dataName) {
      return d.ctors.length == 1 && d.indices.isEmpty;
    }
  }
  return false;
}

/// True if [term] contains `TBound(ctorArgIdx)` in function-head position
/// of a `TApp`, accounting for TPi/TLam binder shifts. Used by the enriched
/// teleEnv to decide which ctor args need actual index values (closure
/// applications like `R y x` need the real `R`; data-constructor arguments
/// like `n` in `Lt n m` keep their neutral).
/// True if [term] contains `TBound(ctorArgIdx)` in function-head position
/// of a `TApp`, accounting for TPi/TLam binder shifts. Used by the enriched
/// teleEnv to decide which ctor args need actual index values (closure
/// applications like `R y x` need the real `R`; data-constructor arguments
/// Note: the enriched teleEnv uses a wildcard-only filter
/// (arm.binders[j] == '_'), which is sufficient for all current patterns.
/// An earlier `_termHasTAppAtCtorIdx` function that scanned subsequent arg
/// types for TApp function-head references was removed as dead code. If a
/// future constructor needs enrichment for a named binder that appears in
/// a closure application, revive that scan.

/// Substitute [scrutLevel] NVar references in [value] with [replacement].
/// Used by match-arm expected-type refinement for non-indexed data whose
/// return type depends on the scrutinee variable. Delegates to
/// [substNVar] in eval.dart.
// (The implementation lives in eval.dart as a public function so the
// checker can also use it for consistent per-arm expected types.)

/// Compute the type of [fieldName] in record type [dataV] (a VData with
/// args containing the params).
///
/// The constructor's field telescope stores field `i`'s type under the data
/// parameters followed by fields `0 .. i-1`, with the most recent binder
/// innermost. The environment below follows that order. When [qualifier] and
/// [outerEnv] are supplied, a preceding field is evaluated as the projection
/// `TProj(qualifier, name)`, so a dependent field's type mentions the actual
/// projection instead of an unconstrained neutral.
Value _fieldType(
  VData dataV,
  String fieldName,
  List<DataDecl> dataDecls, {
  Term? qualifier,
  Env? outerEnv,
}) {
  DataDecl? decl;
  for (final d in dataDecls) {
    if (d.name == dataV.name) {
      decl = d;
      break;
    }
  }
  if (decl == null) {
    throw StateError('_fieldType: unknown data type ${dataV.name}');
  }
  final ctor = decl.ctors.first;
  for (var i = 0; i < ctor.args.length; i++) {
    if (ctor.args[i].name == fieldName) {
      final fieldTypeTerm = ctor.args[i].type;
      final paramCount = decl.params.length;
      // Keep the enclosing registries: a class dictionary field's type
      // can name a top-level projection from a parent class.
      Env fieldEnv =
          outerEnv == null
              ? const ENil()
              : ENil.withRegistries(
                dataDecls: outerEnv.dataDecls,
                topBindings: outerEnv.topBindings,
              );
      for (var j = 0; j < paramCount; j++) {
        fieldEnv = fieldEnv.extend(dataV.args[j]);
      }
      for (var j = 0; j < i; j++) {
        final prevName = ctor.args[j].name;
        if (qualifier != null && outerEnv != null && prevName != null) {
          fieldEnv = fieldEnv.extend(
            eval(TProj(qualifier, prevName), outerEnv),
          );
        } else {
          fieldEnv = fieldEnv.extend(VNeutral(NVar(1000 + j)));
        }
      }
      return eval(fieldTypeTerm, fieldEnv);
    }
  }
  throw StateError(
    '_fieldType: record ${dataV.name} has no field named $fieldName',
  );
}
