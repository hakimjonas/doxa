/// Diagnostic formatting: turn errors into user-facing strings.
///
/// This is the final step of Doxa's error-reporting pipeline. Each of
/// the error families (`ParseError` from Rumil, `ElabError` from
/// elaboration, `DoxaCheckError` from type checking) is rendered into a
/// consistent format with source span, kind, and (for type mismatches)
/// the diff path plus pretty-printed expected/got types.
///
/// All report functions accept an optional [AnsiColor] for colourised
/// terminal output. When omitted, ANSI escapes are disabled (suitable
/// for piped or JSON output).
library;

import 'package:rumil/rumil.dart';

import 'check.dart';
import 'diff.dart';
import 'elab.dart';
import 'eval.dart';
import 'pretty.dart';
import 'source.dart';
import 'surface.dart';
import 'value.dart';

/// Format a Rumil [ParseError] against [source].
String reportParseError(
  SourceFile source,
  ParseError error, {
  AnsiColor? color,
}) {
  final c = color ?? const AnsiColor(false);
  final sb = StringBuffer();
  sb.writeln("${c.error('error')}: parse error");
  sb.writeln(
    '  at ${source.filename}:${error.location.line}:${error.location.column}',
  );
  sb.writeln('  $error');
  return sb.toString();
}

/// Format a Rumil-returned [Failure] carrying one or more parse errors.
String reportParseFailure(
  SourceFile source,
  Failure<ParseError, Object?> failure, {
  AnsiColor? color,
}) {
  final c = color ?? const AnsiColor(false);
  final sb = StringBuffer();
  sb.writeln("${c.error('error')}: parse error");
  sb.writeln(
    '  at ${source.filename}:${failure.furthest.line}:${failure.furthest.column}',
  );
  bool isDoxaChar(int cp) =>
      (cp >= 65 && cp <= 90) || // A-Z
      (cp >= 97 && cp <= 122) || // a-z
      cp == 95 || // _
      (cp >= 48 && cp <= 57) || // 0-9
      cp == 40 ||
      cp == 41 || // ( )
      cp == 123 ||
      cp == 125 || // { }
      cp == 58 || // :
      cp == 61 || // =
      cp == 60 || // < (for <=)
      cp == 42 || // * (infix multiplication)
      cp == 43 || // + (infix addition)
      cp == 44 || // ,
      cp == 46 || // .
      cp == 45 || // - (for ->)
      cp == 47 || // / (comments)
      cp == 32 ||
      cp == 10 ||
      cp == 9 ||
      cp == 13; // whitespace

  for (final e in failure.errors) {
    final msg = '$e';
    sb.writeln('  $msg');
  }
  // Inspect the character at the deepest failure position. If it is not
  // a valid Doxa start character, the error was likely caused by a
  // stray character the user intended as part of an identifier or
  // expression. This is position-driven — independent of whatever rumil
  // error message was produced.
  final offset = failure.furthest.offset;
  if (offset < source.text.length) {
    final ch = source.text[offset];
    if (!isDoxaChar(ch.codeUnitAt(0))) {
      sb.writeln('  note: «$ch» is not a valid character in Doxa');
    }
  }
  return sb.toString();
}

/// Format a [DoxaCheckError] against [source].
///
/// For [TypeMismatch] errors, reconstructs the diff path between the
/// inferred and expected types and renders both in surface syntax using
/// the name hints preserved by elaboration (see SPEC §3.2).
///
/// The [span] argument is the source span to blame.
String reportCheckError(
  SourceFile source,
  DoxaCheckError error,
  DoxaSpan span, {
  AnsiColor? color,
}) {
  final c = color ?? const AnsiColor(false);
  final sb = StringBuffer();
  switch (error) {
    case InvalidMetaSolution(
      :final metaId,
      :final typeExpected,
      :final level,
      :final cause,
    ):
      sb.writeln("${c.error('error')}: solved metavariable is ill-typed");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  ?$metaId was solved with a term that does not have its expected type',
      );
      sb.writeln('  ${_prettyValueAt(typeExpected, level)}');
      switch (cause) {
        case TypeMismatch(:final got, :final expected, level: final innerLevel):
          sb.writeln(
            '  solution mismatch: expected '
            '${_prettyValueAt(expected, innerLevel)}, '
            'found ${_prettyValueAt(got, innerLevel)}',
          );
        default:
          sb.writeln('  ${cause.toString()}');
      }
    case TypeMismatch(:final got, :final expected, level: final ctxLevel):
      sb.writeln("${c.error('error')}: type mismatch");
      sb.write(
        source.formatContext(
          span,
          color: c,
          label:
              'expected ${_prettyValueAt(expected, ctxLevel)}, '
              'found ${_prettyValueAt(got, ctxLevel)}',
        ),
      );
      final diff = diffValues(got, expected);
      if (!diff.isTopLevel) {
        sb.writeln(
          '  ${c.bold}= note${c.reset}: '
          'first difference at ${diff.describePath()}',
        );
        final innerLevel = ctxLevel + diff.level;
        final innerNames = <String?>[
          ...List<String?>.filled(ctxLevel, null),
          ...diff.binderNames,
        ];
        sb.writeln(
          '    expected: '
          '${_prettyValueAt(diff.expected, innerLevel, innerNames)}',
        );
        sb.writeln(
          '    actual:   '
          '${_prettyValueAt(diff.got, innerLevel, innerNames)}',
        );
      }
    case NotAFunction(:final actualType):
      sb.writeln("${c.error('error')}: not a function");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  applied value has type: ${_prettyValueAt(actualType, 0)}');
    case NotAType(:final actualType):
      sb.writeln("${c.error('error')}: not a type");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  expected a universe (Type n), got: ${_prettyValueAt(actualType, 0)}',
      );
    case UnexpectedFree(:final name):
      sb.writeln("${c.error('error')}: unexpected free variable in kernel");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  variable: $name');
      sb.writeln('  this indicates an elaborator bug and should be reported.');
    case UnknownTypeReached(:final site):
      sb.writeln("${c.error('error')}: internal error: unknown type");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  the elaborator needed a type it does not know ($site).');
      sb.writeln('  this indicates an elaborator bug and should be reported.');
    case UnknownDataOrCtor(:final dataName, :final ctorName):
      sb.writeln("${c.error('error')}: unknown inductive reference");
      sb.write(source.formatContext(span, color: c));
      if (ctorName == null) {
        sb.writeln('  no `data` declaration named "$dataName" is in scope');
      } else {
        sb.writeln(
          '  no constructor "$ctorName" for inductive type "$dataName"',
        );
      }
    case InductiveArityMismatch(
      :final dataName,
      :final ctorName,
      :final gotArity,
      :final expectedArity,
    ):
      sb.writeln("${c.error('error')}: inductive-type arity mismatch");
      sb.write(source.formatContext(span, color: c));
      final who = ctorName == null ? dataName : '$dataName.$ctorName';
      sb.writeln(
        '  "$who" expects $expectedArity argument'
        '${expectedArity == 1 ? '' : 's'}, got $gotArity',
      );
    case MatchMotiveRequired():
      sb.writeln(
        "${c.error('error')}: match expression needs a motive in this position",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  A match used in a position where its type cannot be inferred',
      );
      sb.writeln('  from context must carry an explicit `returning <type>`');
      sb.writeln(
        '  clause. Alternatively, annotate the enclosing `val` or `fun` '
        'return type.',
      );
    case ScrutineeTypeMismatchesArm(
      :final armCtorName,
      :final armCtorDataName,
      :final scrutineeDataName,
    ):
      sb.writeln(
        "${c.error('error')}: match arm does not fit the scrutinee type",
      );
      sb.write(source.formatContext(span, color: c));
      if (armCtorDataName.isEmpty) {
        sb.writeln(
          '  "$armCtorName" is not a constructor of $scrutineeDataName,',
        );
        sb.writeln('  and is not registered anywhere in scope.');
      } else {
        sb.writeln(
          '  "$armCtorName" is a constructor of $armCtorDataName, but',
        );
        sb.writeln('  the scrutinee has inductive type $scrutineeDataName.');
      }
    case MatchScrutineeNotInductive(:final actualType):
      sb.writeln(
        "${c.error('error')}: match scrutinee is not an inductive-type value",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  scrutinee has type: ${_prettyValueAt(actualType, 0)}');
      sb.writeln('  `match` requires a scrutinee whose type is a registered');
      sb.writeln('  `data` declaration (e.g. Nat, List[A], etc.).');
    case IndexedMatchNotExhaustive(
      :final dataName,
      :final missingReachableCtors,
    ):
      sb.writeln("${c.error('error')}: indexed-family match is not exhaustive");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  $dataName has uncovered reachable constructor'
        '${missingReachableCtors.length == 1 ? '' : 's'}: '
        '${missingReachableCtors.join(', ')}.',
      );
      sb.writeln('  Add explicit arms or a wildcard `case _ => ...`.');
    case PropEliminationIntoType(:final dataName, :final resultSort):
      sb.writeln("${c.error('error')}: Prop elimination into Type");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  match on "$dataName" (a Prop-sorted inductive) cannot produce',
      );
      sb.writeln(
        '  a Type-sorted result (inferred sort: '
        '${_prettyValueAt(resultSort, 0)}).',
      );
    case QuotMkInInferMode():
      sb.writeln("${c.error('error')}: quotient injection in infer mode");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  `mk a` needs the quotient type it injects into, which only an',
      );
      sb.writeln('  expected type supplies. Annotate the binding:');
      sb.writeln('    val q: Quot(A, R) := mk a');
    case QuotLiftInInferMode():
      sb.writeln("${c.error('error')}: quotient elimination in infer mode");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  `lift f h` has type `Quot(A, R) -> B`, which only an expected',
      );
      sb.writeln('  type supplies. Annotate the binding:');
      sb.writeln('    val g: Quot(A, R) -> B := lift f h');
    case QuotSoundInInferMode():
      sb.writeln("${c.error('error')}: quotient soundness proof in infer mode");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  `Quot.sound h` proves `Eq (Quot(A, R)) (mk a) (mk b)`, which only',
      );
      sb.writeln('  an expected equality supplies.');
    case QuotIndInInferMode():
      sb.writeln("${c.error('error')}: quotient eliminator in infer mode");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  `Quot.ind h` has type `(q: Quot(A, R)) -> P q`, which only an',
      );
      sb.writeln('  expected type supplies. Annotate the binding:');
      sb.writeln('    val p: (q: Quot(A, R)) -> P q := Quot.ind h');
    case NotAQuotient(:final actual):
      sb.writeln("${c.error('error')}: not a quotient type");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  expected a quotient type (Quot(A, R)), or a function from one, '
        'got: ${_prettyValueAt(actual, 0)}',
      );
    case QuotLiftNeedsConstantResult(:final expected):
      sb.writeln(
        "${c.error('error')}: quotient elimination needs a constant result type",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  the result type may not read the quotient element; '
        'got: ${_prettyValueAt(expected, 0)}',
      );
    case QuotLiftNeedsTypeResult(:final expected, :final actualSort):
      sb.writeln(
        "${c.error('error')}: quotient elimination needs a Type-sorted result",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  `Quot.lift` builds an equality over a Type-sorted result; '
        'a Prop- or SProp-sorted result has no equality statement here. '
        'Motive result sort: ${_prettyValueAt(actualSort, 0)}.',
      );
      sb.writeln('  Expected function type: ${_prettyValueAt(expected, 0)}');
    case QuotIndNeedsPropResult(:final expected, :final actualSort):
      sb.writeln(
        "${c.error('error')}: quotient eliminator needs a propositional result",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  `Quot.ind` eliminates into Prop; a Type-sorted dependent result',
      );
      sb.writeln(
        '  or an SProp-sorted one is not provided. Motive result sort: '
        '${_prettyValueAt(actualSort, 0)}.',
      );
      sb.writeln('  Expected function type: ${_prettyValueAt(expected, 0)}');
    case QuotSoundNeedsInjection(:final expected):
      sb.writeln(
        "${c.error('error')}: quotient soundness needs an equality of injections",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  expected `Eq (Quot(A, R)) (mk a) (mk b)`, '
        'got: ${_prettyValueAt(expected, 0)}',
      );
    case QuotFnNotRespectingRelation(:final got, :final expected):
      sb.writeln(
        "${c.error('error')}: quotient lift function does not respect the relation",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  expected compatibility proof type: '
        '${_prettyValueAt(expected, 0)}',
      );
      sb.writeln('  actual: ${_prettyValueAt(got, 0)}');
  }
  return sb.toString();
}

/// Format an [ElabError] against [source].
String reportElabError(SourceFile source, ElabError error, {AnsiColor? color}) {
  final c = color ?? const AnsiColor(false);
  final sb = StringBuffer();
  switch (error) {
    case UnresolvedName(:final name, :final span):
      sb.writeln("${c.error('error')}: unresolved name");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  no binding for "$name" in scope');
    case DuplicateDeclaration(
      :final name,
      :final previousSpan,
      :final span,
      :final previousSource,
    ):
      sb.writeln("${c.error('error')}: duplicate declaration");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  "$name" was previously declared here:');
      sb.writeln('    ${(previousSource ?? source).formatStart(previousSpan)}');
    case ReservedDeclarationName(:final name, :final span):
      sb.writeln("${c.error('error')}: reserved declaration name");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  "$name" is reserved for quotient construction (`mk value`); '
        'choose another name.',
      );
    case AmbiguousClassMethod(
      :final methodName,
      :final candidates,
      :final span,
    ):
      sb.writeln("${c.error('error')}: ambiguous class method");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  "$methodName" is declared by more than one class; '
        'qualify it:',
      );
      for (final candidate in candidates) {
        sb.writeln('    $candidate');
      }
    case LambdaRequiresAnnotation(:final name, :final span):
      sb.writeln("${c.error('error')}: lambda requires a type annotation");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  write `($name: T) => ...`, or place the lambda where its');
      sb.writeln('  type is expected (e.g. a `val` with a function type).');
    case RecursionInTacticBlock(:final funName, :final span):
      sb.writeln(
        "${c.error('error')}: a recursive call inside a `by` block is not "
        'checked',
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  The `by` block in "$funName" calls the function or a member of',
      );
      sb.writeln('  its block, or it contains `auto` or `omega`, which apply');
      sb.writeln('  top-level names. The checker does not model the tactic\'s');
      sb.writeln(
        '  binders, so a call made by the block cannot be checked. Write',
      );
      sb.writeln('  the term directly instead of wrapping it in a `by` block.');
    case NonStructuralRecursion(:final calleeName, :final span):
      sb.writeln("${c.error('error')}: non-structural recursion");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  The call to "$calleeName" does not pass a strict sub-term');
      sb.writeln(
        '  of the function\'s designated decreasing argument. Pattern binders',
      );
      sb.writeln(
        '  from a `match` on the designated argument are valid strict',
      );
      sb.writeln(
        '  sub-terms. This is the structural-recursion rule '
        '(SPEC, Structural recursion)',
      );
      sb.writeln('  for CIC termination.');
    case DataSortNotASort(:final dataName, :final span):
      sb.writeln(
        "${c.error('error')}: data declaration signature must end in a sort",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  "$dataName"\'s signature must end in `Type n`, `Prop`, or `SProp`.',
      );
    case SPropFieldNotProofIrrelevant(:final fieldName, :final span):
      sb.writeln(
        "${c.error('error')}: SProp-inductive field is not SProp-sorted",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  "$fieldName" has a non-SProp type. All fields of an SProp-sorted',
      );
      sb.writeln('  inductive must themselves be SProp-sorted.');
    case MutualHeaderCycle(:final cycle, :final span):
      sb.writeln("${c.error('error')}: mutual-data header cycle");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  Members ${cycle.join(", ")} form a cycle through their header',
      );
      sb.writeln('  signatures; restructure so header dependencies are a DAG.');
    case CtorResultShapeMismatch(
      :final dataName,
      :final ctorName,
      :final span,
      :final reason,
    ):
      sb.writeln(
        "${c.error('error')}: constructor result type does not match its data declaration",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  $dataName.$ctorName: $reason');
    case DataCtorArgSortMismatch(
      :final dataName,
      :final ctorName,
      :final argIndex,
      :final dataSort,
      :final argSort,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: constructor argument sort exceeds the "
        "declaration's sort",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  $dataName.$ctorName argument ${argIndex + 1} has sort '
        '${_prettyValueAt(argSort, 0)}.',
      );
      sb.writeln(
        '  The declaration is at ${prettyTermCompact(dataSort)}; a Type n '
        'inductive admits Type m arguments only when m <= n.',
      );
    case DataResultParamMismatch(
      :final dataName,
      :final ctorName,
      :final position,
      :final actual,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: constructor result does not use the declared "
        'parameters verbatim',
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  $dataName.$ctorName parameter ${position + 1} must be the '
        'declared parameter, got ${prettyTermCompact(actual)}.',
      );
    case PositivityViolation(
      :final dataName,
      :final ctorName,
      :final argIndex,
      :final span,
    ):
      sb.writeln("${c.error('error')}: positivity violation");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  $dataName.$ctorName\'s argument ${argIndex + 1} mentions '
        "'$dataName' in a strictly-negative position.",
      );
      sb.writeln('  An inductive type may appear on the RIGHT of arrows in a');
      sb.writeln(
        '  constructor\'s argument types (subterm recursion), but not',
      );
      sb.writeln('  on the LEFT (negative position).');
    case MatchIndeterminateType(:final span):
      sb.writeln(
        "${c.error('error')}: match scrutinee type cannot be determined",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  Add at least one `case <ctor>` arm or an explicit');
      sb.writeln('  `returning <type>` clause.');
    case UnannotatedDeclIndeterminate(:final name, :final span):
      sb.writeln(
        "${c.error('error')}: cannot infer the type of declaration \"$name\"",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  The body leaves an implicit argument undetermined, so the');
      sb.writeln('  declaration has no type. Annotate it:');
      sb.writeln('    val $name: T := ...');
    case UnknownCtorInMatch(:final ctorName, :final span):
      sb.writeln("${c.error('error')}: unknown constructor in match arm");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  "$ctorName" is not a constructor of any declared data type.',
      );
    case CtorMismatchInMatch(
      :final ctorName,
      :final ctorDataName,
      :final scrutineeDataName,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: constructor does not match scrutinee type",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  "$ctorName" is a constructor of $ctorDataName, but the');
      sb.writeln('  scrutinee has inductive type $scrutineeDataName.');
    case MatchArmArityMismatch(
      :final ctorName,
      :final gotBinders,
      :final expectedBinders,
      :final ihCount,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: match arm pattern has the wrong number of binders",
      );
      sb.write(source.formatContext(span, color: c));
      final ihOption =
          ihCount == 0
              ? ''
              : ' or ${expectedBinders + ihCount} with one induction '
                  'hypothesis per recursive argument';
      sb.writeln(
        '  "$ctorName" takes $expectedBinders argument'
        '${expectedBinders == 1 ? '' : 's'}$ihOption, but the pattern binds '
        '$gotBinders.',
      );
    case DuplicateMatchCase(:final ctorName, :final firstSpan, :final span):
      sb.writeln("${c.error('error')}: duplicate case in match");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  "$ctorName" was already handled at ${source.formatStart(firstSpan)}.',
      );
    case NonExhaustiveMatch(:final dataName, :final missingCtors, :final span):
      sb.writeln("${c.error('error')}: match is not exhaustive");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  $dataName has uncovered constructor'
        '${missingCtors.length == 1 ? '' : 's'}: '
        '${missingCtors.join(', ')}.',
      );
      sb.writeln('  Add explicit arms or a wildcard `case _ => ...`.');
    case MatchFamilyDomainMismatch(
      :final dataName,
      :final indexCount,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: family motive domain does not match the scrutinee",
      );
      sb.write(source.formatContext(span, color: c));
      if (indexCount == 0) {
        sb.writeln('  The scrutinee has data type $dataName, which the');
        sb.writeln('  `returning` lambda must take as its binder type.');
      } else {
        final domains =
            indexCount == 1 ? 'one index domain' : '$indexCount index domains';
        sb.writeln(
          '  The scrutinee has data type $dataName. An indexed family',
        );
        sb.writeln('  binds $domains first, then the scrutinee type at');
        sb.writeln('  those index binders.');
      }
    case MatchFamilyNotFunction(:final span):
      sb.writeln("${c.error('error')}: family motive is not a function");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  A family motive is written `(k: T) => P k`.');
    case MatchFamilyResultMismatch(
      :final got,
      :final expected,
      :final level,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: family motive result type does not match",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  expected ${_prettyValueAt(expected, level)}, '
        'found ${_prettyValueAt(got, level)}.',
      );
      sb.writeln('  The family applied to the scrutinee must be the');
      sb.writeln('  result type of the surrounding context.');
    case MatchFamilySortUnsupported(:final dataName, :final span):
      sb.writeln("${c.error('error')}: family motive sort is not supported");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  $dataName has no recursor for this family sort in the first',
      );
      sb.writeln('  slice. A Type result uses `T.rec`; a Prop result uses');
      sb.writeln('  `T.ind`.');
    case MatchFamilyNoRecursor(
      :final dataName,
      :final recursorName,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: the family motive needs a missing recursor",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  $dataName has no `$recursorName` binding.');
    case MatchFamilyWildcard(:final span):
      sb.writeln(
        "${c.error('error')}: a wildcard cannot lower to a recursor method",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  Write one explicit arm per constructor.');
    case MatchFamilyScrutineeType(:final dataName, :final span):
      sb.writeln(
        "${c.error('error')}: the family motive cannot recover the "
        'scrutinee type',
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  $dataName\'s parameters and indices are not determined');
      sb.writeln('  by the scrutinee type in this position.');
    case CyclicImport(:final path, :final span):
      sb.writeln("${c.error('error')}: cyclic import");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  import of "$path" would create a cycle in the import graph.',
      );
    case ImportFileNotFound(:final path, :final span):
      sb.writeln("${c.error('error')}: import file not found");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  cannot find file: $path');
    case ImportPackageNotFound(
      :final importPath,
      :final packageName,
      :final currentFile,
      :final configPath,
      :final malformedSpecifier,
      :final span,
    ):
      sb.writeln("${c.error('error')}: package import not found");
      sb.write(source.formatContext(span, color: c));
      if (malformedSpecifier) {
        sb.writeln('  cannot resolve "$importPath":');
        sb.writeln('  a package import needs a name and a path.');
        sb.writeln('  Use `package:<name>/<path>`.');
      } else if (configPath == null) {
        sb.writeln('  cannot resolve "$importPath":');
        sb.writeln(
          '  no .dart_tool/package_config.json was found above $currentFile.',
        );
        sb.writeln('  Run `dart pub get` in that project.');
      } else {
        sb.writeln('  cannot resolve "$importPath":');
        sb.writeln('  package "$packageName" is not declared in $configPath.');
        sb.writeln(
          '  Add it to the project dependencies and run `dart pub get`.',
        );
      }
    case StructAnnotationNotFound(
      :final funName,
      :final paramName,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: struct annotation references non-existent parameter",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  "$funName" has no value parameter named "$paramName".');
      sb.writeln(
        '  The `{struct name}` annotation must name a value parameter',
      );
      sb.writeln('  of the annotated function.');
    case DecreasesBadParams(:final reason, :final span):
      sb.writeln("${c.error('error')}: decreases names an invalid measure");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  $reason.');
      sb.writeln(
        '  The measure is a non-empty list of distinct value parameters,',
      );
      sb.writeln(
        '  or a single Nat-valued expression over the value parameters,',
      );
      sb.writeln('  for example `decreases (m, n)` or `decreases (n)`.');
    case DecreasesUnsupportedMeasure(
      :final funName,
      :final reason,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: decreases measure is not supported by the "
        'automated encoding',
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  fun "$funName": $reason.');
      sb.writeln(
        '  The automatic path supports a value parameter or a sum of two',
      );
      sb.writeln(
        '  Nat parameters. A decreasing_by block supports one match on the',
      );
      sb.writeln(
        '  measure parameter and one recursive call site. A nested match or',
      );
      sb.writeln(
        '  a second call site is rejected rather than falling back silently.',
      );
    case DecreasesLibraryMissing(:final funName, :final name, :final span):
      sb.writeln(
        "${c.error('error')}: decreases measure needs a standard-library "
        'binding',
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  fun "$funName" uses the automated encoding, which needs "$name".',
      );
      sb.writeln('  Import `doxa_stdlib/lib/stdlib/nat.doxa` and');
      sb.writeln('  `doxa_stdlib/lib/stdlib/proofs.doxa`.');
      sb.writeln(
        '  For a sum measure, import '
        '`doxa_stdlib/lib/stdlib/measureLemmas.doxa` too.',
      );
    case DecreasesProofFailed(
      :final funName,
      :final obligation,
      :final binders,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: decreasing_by proof does not prove the "
        'decrease obligation',
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  fun "$funName"');
      sb.writeln('  obligation: $obligation');
      sb.writeln(
        '  available binders: ${binders.isEmpty ? '(none)' : binders.join(', ')}',
      );
      sb.writeln(
        '  The block runs in the step context, after the measure match. '
        'Prove',
      );
      sb.writeln(
        '  the displayed decrease obligation; a wrong type or an open',
      );
      sb.writeln('  subgoal fails the block.');
    case DecreasesRelationTypeMismatch(
      :final funName,
      :final component,
      :final expectedType,
      :final actualType,
      :final componentSpan,
      :final span,
    ):
      sb.writeln("${c.error('error')}: decreases relation has the wrong type");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  fun "$funName", measure component ${component + 1}'
        '${componentSpan.isSynthetic ? '' : ' (measure at '
                '${source.formatStart(componentSpan)})'}:',
      );
      sb.writeln('    expected: $expectedType');
      sb.writeln('    actual:   $actualType');
      sb.writeln(
        '  A component with carrier type A needs a relation of type '
        'A -> A -> Prop.',
      );
    case DecreasesWellFoundedTypeMismatch(
      :final funName,
      :final component,
      :final expectedType,
      :final actualType,
      :final componentSpan,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: decreases well-foundedness proof has the "
        'wrong type',
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  fun "$funName", measure component ${component + 1}'
        '${componentSpan.isSynthetic ? '' : ' (measure at '
                '${source.formatStart(componentSpan)})'}:',
      );
      sb.writeln('    expected: $expectedType');
      sb.writeln('    actual:   $actualType');
      sb.writeln(
        '  A component with carrier type A and relation R needs a proof '
        'of type (x: A) -> Acc A R x.',
      );
    case DecreasesWithStruct(:final funName, :final span):
      sb.writeln(
        "${c.error('error')}: decreases cannot be combined with {struct}",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  "$funName" carries both a `{struct name}` annotation and a',
      );
      sb.writeln('  `decreases` measure. They are separate rules for proving');
      sb.writeln('  termination; keep exactly one.');
    case DecreasesInMutualBlock(:final funName, :final span):
      sb.writeln(
        "${c.error('error')}: decreases is not available in a mutual "
        'block',
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  "$funName" is a member of a `fun ... and ...` block and carries',
      );
      sb.writeln(
        '  a `decreases` annotation. Measures across mutual members are',
      );
      sb.writeln(
        '  not implemented; use structural recursion or split the block.',
      );
    case DecreasesNonRecursive(:final funName, :final span):
      sb.writeln("${c.error('error')}: decreases on a non-recursive function");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  "$funName" never references itself in its body or its return type,',
      );
      sb.writeln(
        '  so the measure has nothing to check. Remove the annotation.',
      );
    case DecreasesNotDecreasing(
      :final funName,
      :final measure,
      :final detail,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: recursive call does not decrease the "
        'termination measure',
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  fun "$funName", measure (${measure.join(', ')})');
      sb.writeln('  $detail.');
      sb.writeln(
        '  A lexicographic call must pass a strict sub-term in the first',
      );
      sb.writeln(
        '  position that changes. Arithmetic terms such as `sub m n` are',
      );
      sb.writeln('  not strict sub-terms.');
    case QuotientNeedsExpectedType(:final form, :final span):
      sb.writeln("${c.error('error')}: `$form` needs an expected type here");
      sb.write(source.formatContext(span, color: c));
      switch (form) {
        case 'mk':
          sb.writeln('  `mk a` injects into the quotient its expected type');
          sb.writeln('  names. Annotate the binding:');
          sb.writeln('    val q: Quot(A, R) := mk a');
        case 'lift':
          sb.writeln('  `lift f h` has type `Quot(A, R) -> B`, which its');
          sb.writeln('  expected type names. Annotate the binding:');
          sb.writeln('    val g: Quot(A, R) -> B := lift f h');
        case 'Quot.ind':
          sb.writeln('  `Quot.ind h` has type `(q: Quot(A, R)) -> P q`, which');
          sb.writeln('  its expected type names. Annotate the binding:');
          sb.writeln('    val p: (q: Quot(A, R)) -> P q := Quot.ind h');
        case _:
          sb.writeln('  `Quot.sound h` proves an equation between two');
          sb.writeln('  injections, and the expected equality names them.');
      }
    case TypeclassUnsupported(:final span, :final reason):
      sb.writeln("${c.error('error')}: typeclass form not supported");
      sb.write(source.formatContext(span, color: c));
      if (reason != null) {
        sb.writeln('  $reason.');
      } else {
        sb.writeln(
          '  The `typeclass` and `impl` surface is partially implemented:',
        );
        sb.writeln(
          '  single-parameter classes with method signatures and instances',
        );
        sb.writeln('  resolve, but this form is outside that slice.');
      }
    case SuperclassUnsupported(
      :final className,
      :final superclassName,
      :final span,
    ):
      sb.writeln(
        "${c.error('error')}: typeclass superclasses are not implemented",
      );
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  typeclass "$className: $superclassName" declares a superclass.',
      );
      sb.writeln(
        '  Superclasses are out of scope; pass the parent dictionary explicitly.',
      );
    case UnknownTypeclass(:final className, :final span):
      sb.writeln("${c.error('error')}: unknown typeclass");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  The impl names typeclass "$className", which is not declared or imported.',
      );
    case TypeclassArityMismatch(
      :final className,
      :final expected,
      :final got,
      :final span,
    ):
      sb.writeln("${c.error('error')}: typeclass arity mismatch");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  typeclass "$className" takes $expected type '
        'argument${expected == 1 ? '' : 's'}, but this impl applies $got.',
      );
    case MissingInstanceMethod(
      :final className,
      :final methodName,
      :final span,
    ):
      sb.writeln("${c.error('error')}: incomplete instance");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  The impl for "$className" is missing method "$methodName".',
      );
      sb.writeln(
        '  An instance must implement every method the class declares.',
      );
    case UnknownInstanceMethod(
      :final className,
      :final methodName,
      :final span,
    ):
      sb.writeln("${c.error('error')}: unknown instance method");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  typeclass "$className" has no method "$methodName".');
    case UnsupportedInstanceTarget(
      :final className,
      :final targetType,
      :final reason,
      :final span,
    ):
      sb.writeln("${c.error('error')}: unsupported instance target");
      sb.write(source.formatContext(span, color: c));
      if (reason != null) {
        sb.writeln('  $reason.');
        sb.writeln(
          '  Instance search matches target patterns against the goal',
        );
        sb.writeln(
          '  type; every instance parameter must occur in the target so that',
        );
        sb.writeln('  matching determines its value.');
      } else {
        sb.writeln(
          '  The impl for "$className" targets "$targetType", which is not a',
        );
        sb.writeln('  supported target pattern.');
        sb.writeln(
          '  Instance search matches target patterns against the goal',
        );
        sb.writeln('  class arguments.');
      }
    case UnsolvedPostponedConstraint(
      :final kindLabel,
      :final left,
      :final right,
      :final unsolvedMetaIds,
      :final reason,
      :final span,
    ):
      sb.writeln("${c.error('error')}: unsolved postponed constraint");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  $kindLabel: $left ≡ $right');
      if (unsolvedMetaIds.isNotEmpty) {
        sb.writeln(
          '  unsolved metavariable'
          '${unsolvedMetaIds.length == 1 ? '' : 's'}: '
          '${unsolvedMetaIds.join(', ')}',
        );
      }
      if (reason.isNotEmpty) {
        sb.writeln('  $reason');
      }
    case TacticFailed(:final message, :final span):
      sb.writeln("${c.error('error')}: tactic failed");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  $message');
    case TacticIncomplete(:final span):
      sb.writeln("${c.error('error')}: tactic block did not solve the goal");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  The tactic sequence finished but the goal remains unsolved.',
      );
      sb.writeln('  Add more steps or a different approach.');
    case CalcEndpointUnresolved(:final message, :final span):
      sb.writeln("${c.error('error')}: calc endpoint was not inferred");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  $message');
    case UnsolvedTypeclassObligation(
      :final className,
      :final targetType,
      :final unsolvedMetaIds,
      :final span,
    ):
      sb.writeln("${c.error('error')}: unsolved typeclass obligation");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  No instance of typeclass "$className" could be resolved for '
        'target "$targetType".',
      );
      if (unsolvedMetaIds.isNotEmpty) {
        sb.writeln(
          '  unsolved metavariable'
          '${unsolvedMetaIds.length == 1 ? '' : 's'}: '
          '${unsolvedMetaIds.join(', ')}',
        );
      }
    case NoInstanceFound(:final className, :final targetType, :final span):
      sb.writeln("${c.error('error')}: no instance found");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  No instance of typeclass "$className" found for type "$targetType".',
      );
    case OverlappingInstances(
      :final className,
      :final targetType,
      :final instanceNames,
      :final span,
    ):
      sb.writeln("${c.error('error')}: overlapping instances");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  Multiple instances of typeclass "$className" match type "$targetType": '
        '${instanceNames.join(", ")}.',
      );
      sb.writeln(
        '  None is strictly more specific than the others; make the targets '
        'comparable or remove an overlap.',
      );
    case InstanceSearchCycle(:final className, :final targetType, :final span):
      sb.writeln("${c.error('error')}: instance search cycle");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  Searching for "$className" at "$targetType" revisits an active '
        'goal.',
      );
      sb.writeln(
        '  The instance chain is cyclic; the search is stopped rather than '
        'repeated.',
      );
    case InstanceSearchDepthExceeded(
      :final className,
      :final targetType,
      :final depth,
      :final span,
    ):
      sb.writeln("${c.error('error')}: instance search depth exceeded");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  Searching for "$className" at "$targetType" exhausted the instance '
        'search backstop of $depth.',
      );
      sb.writeln(
        '  The non-cyclic instance chain is longer than the configured '
        'search budget; the search is stopped rather than continued.',
      );
    case UnknownLevelVariable(:final name, :final span):
      sb.writeln("${c.error('error')}: unknown level variable");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  no level parameter named "$name" is in scope');
    case DuplicateLevelParam(:final name, :final span):
      sb.writeln("${c.error('error')}: duplicate level parameter");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  level parameter "$name" is declared more than once');
    case LevelAppArityMismatch(
      :final target,
      :final expected,
      :final actual,
      :final span,
    ):
      sb.writeln("${c.error('error')}: level application arity mismatch");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  "$target" takes $expected level parameter'
        '${expected == 1 ? '' : 's'}, got $actual',
      );
    case UnexpectedLevelParams(:final target, :final span):
      sb.writeln("${c.error('error')}: unexpected level parameters");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  "$target" uses the enclosing declaration level list; '
        'it cannot declare its own level parameters',
      );
    case LevelConstraintFailed(
      :final constraintId,
      :final relation,
      :final left,
      :final right,
      :final span,
      :final substitution,
    ):
      sb.writeln("${c.error('error')}: level constraint failed");
      sb.write(source.formatContext(span, color: c));
      sb.writeln(
        '  constraint #$constraintId: $left $relation $right; '
        'resolved substitution: $substitution',
      );
    case UnsolvedLevelConstraint(
      :final constraintId,
      :final relation,
      :final left,
      :final right,
      :final unsolvedLevelMetaIds,
      :final span,
    ):
      sb.writeln("${c.error('error')}: unsolved level constraint");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  constraint #$constraintId: $left $relation $right');
      sb.writeln(
        '  unsolved level metavariables: ${unsolvedLevelMetaIds.join(', ')}',
      );
    case UnsolvedLevelMeta(:final metaId, :final reason, :final span):
      sb.writeln("${c.error('error')}: unsolved level metavariable");
      sb.write(source.formatContext(span, color: c));
      sb.writeln('  ?u$metaId: $reason');
  }
  return sb.toString();
}

/// Pretty-print a [Value] by quoting it at the supplied [level] and
/// rendering with the compact printer (depth-capped) pre-populated
/// with that many outer placeholder scopes.
String _prettyValueAt(
  Value v,
  int level, [
  List<String?> outerNames = const <String?>[],
]) => prettyTermCompact(
  quote(level, v),
  outerDepth: level,
  outerNames: outerNames,
);
