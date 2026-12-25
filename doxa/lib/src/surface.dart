/// Surface AST for Doxa.
///
/// Produced by `parse.dart`, consumed by `elab.dart`.
///
/// ## Span discipline
///
/// Every [SExpr] and [SDecl] carries a [DoxaSpan], a byte-offset range
/// into the source text. The AST node shapes themselves are the sealed
/// [SExprKind] and [SDeclKind] hierarchies, which are pure structure
/// with no position data. The wrappers [SExpr] and [SDecl] pair a kind
/// with its span.
///
/// This mirrors the rust-analyzer kind/wrapper pattern: the kind is what
/// it is, the wrapper is where it is. Transformations that preserve shape
/// preserve span by construction (see [SExpr.withKind]). Equality
/// comparisons of AST shape work via `.kind` and ignore spans.
library;

import 'term.dart' show Icit;

// ---------------------------------------------------------------------------
// Spans
// ---------------------------------------------------------------------------

/// A byte-offset range into the source string.
///
/// [start] is inclusive, [end] is exclusive. Line and column are resolved
/// at error-formatting time from the original source, not stored here.
final class DoxaSpan {
  /// The inclusive start offset.
  final int start;

  /// The exclusive end offset.
  final int end;

  /// Creates a span.
  const DoxaSpan(this.start, this.end);

  /// The length of this span in bytes.
  int get length => end - start;

  /// A synthetic span with no source backing.
  ///
  /// Used for AST nodes introduced by elaboration (e.g. desugared Pi
  /// wrappers on `fun` declarations) that do not correspond to a literal
  /// region of source text.
  static const DoxaSpan synthetic = DoxaSpan(-1, -1);

  /// True if this span is synthetic (has no source backing).
  bool get isSynthetic => start < 0;

  @override
  bool operator ==(Object other) =>
      other is DoxaSpan && other.start == start && other.end == end;

  @override
  int get hashCode => Object.hash('DoxaSpan', start, end);

  @override
  String toString() =>
      isSynthetic ? 'DoxaSpan(synthetic)' : 'DoxaSpan($start..$end)';
}

// ---------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------

/// The shape of a surface expression (position-free).
sealed class SExprKind {
  /// Base constructor.
  const SExprKind();
}

/// An identifier reference: `x`, `price`, `Nat`.
final class SIdentKind extends SExprKind {
  /// The identifier name.
  final String name;

  /// Creates an identifier.
  const SIdentKind(this.name);

  @override
  bool operator ==(Object other) => other is SIdentKind && other.name == name;

  @override
  int get hashCode => Object.hash('SIdentKind', name);

  @override
  String toString() => 'SIdentKind($name)';
}

/// A qualified name: `<qualifier>.<name>`.
///
/// Produced by the parser for source forms like `Nat.rec` or
/// `Map.Inner.foo`. The qualifier is itself an [SExpr] (a plain
/// an [SIdentKind] or another [SDotKind] (nested dots parse as a
/// left-folded chain via a postfix `.ident` star).
///
/// Semantics: the elaborator flattens a fully-dotted qualifier chain
/// to its literal string form and resolves as a top-level name. This
/// is the "dot = type-associated name" convention: `Nat.rec` is looked
/// up as the top-level binding named
/// `"Nat.rec"`. Only literal lookup is supported.
final class SDotKind extends SExprKind {
  /// The left-hand side of the dot (the qualifier).
  final SExpr qualifier;

  /// The right-hand side of the dot (the field / member name).
  final String name;

  /// Creates a dotted reference.
  const SDotKind(this.qualifier, this.name);

  @override
  bool operator ==(Object other) =>
      other is SDotKind && other.qualifier == qualifier && other.name == name;

  @override
  int get hashCode => Object.hash('SDotKind', qualifier, name);

  @override
  String toString() => 'SDotKind($qualifier, $name)';
}

/// A surface universe level expression.
sealed class SLevel {
  /// Base constructor.
  const SLevel();
}

/// A decimal level constant.
final class SLevelConst extends SLevel {
  /// The constant value.
  final int value;

  /// Creates a level constant.
  const SLevelConst(this.value);

  @override
  bool operator ==(Object other) =>
      other is SLevelConst && other.value == value;

  @override
  int get hashCode => Object.hash('SLevelConst', value);

  @override
  String toString() => '$value';
}

/// A level variable name, resolved in the enclosing declaration's level list.
final class SLevelVar extends SLevel {
  /// The source name.
  final String name;

  /// Creates a level variable.
  const SLevelVar(this.name);

  @override
  bool operator ==(Object other) => other is SLevelVar && other.name == name;

  @override
  int get hashCode => Object.hash('SLevelVar', name);

  @override
  String toString() => name;
}

/// A level successor `succ e`.
final class SLevelSucc extends SLevel {
  /// The successor operand.
  final SLevel of;

  /// Creates a successor level.
  const SLevelSucc(this.of);

  @override
  bool operator ==(Object other) => other is SLevelSucc && other.of == of;

  @override
  int get hashCode => Object.hash('SLevelSucc', of);

  @override
  String toString() => 'succ $of';
}

/// A level maximum `max e1 e2`.
final class SLevelMax extends SLevel {
  /// Left operand.
  final SLevel lhs;

  /// Right operand.
  final SLevel rhs;

  /// Creates a maximum level.
  const SLevelMax(this.lhs, this.rhs);

  @override
  bool operator ==(Object other) =>
      other is SLevelMax && other.lhs == lhs && other.rhs == rhs;

  @override
  int get hashCode => Object.hash('SLevelMax', lhs, rhs);

  @override
  String toString() => 'max $lhs $rhs';
}

/// An impredicative maximum `imax e1 e2`.
final class SLevelImax extends SLevel {
  /// Left operand.
  final SLevel lhs;

  /// Right operand.
  final SLevel rhs;

  /// Creates an impredicative maximum level.
  const SLevelImax(this.lhs, this.rhs);

  @override
  bool operator ==(Object other) =>
      other is SLevelImax && other.lhs == lhs && other.rhs == rhs;

  @override
  int get hashCode => Object.hash('SLevelImax', lhs, rhs);

  @override
  String toString() => 'imax $lhs $rhs';
}

/// A universe reference: `Type`, `Type k`, or `Type (level-expr)`.
final class STypeKind extends SExprKind {
  /// The explicit decimal universe level, or null for "infer it."
  ///
  /// A level-less `Type` defaults to 0 during elaboration.
  final int? level;

  /// A compound level expression from `Type (...)`.
  final SLevel? levelExpr;

  /// Creates a universe reference.
  const STypeKind(this.level, {this.levelExpr});

  @override
  bool operator ==(Object other) =>
      other is STypeKind &&
      other.level == level &&
      other.levelExpr == levelExpr;

  @override
  int get hashCode => Object.hash('STypeKind', level, levelExpr);

  @override
  String toString() =>
      levelExpr != null
          ? 'STypeKind($levelExpr)'
          : (level == null ? 'STypeKind' : 'STypeKind($level)');
}

/// An explicit level application `name.{e1, ..., en}` at a use site.
final class SLevelAppKind extends SExprKind {
  /// The referenced name or dotted name expression.
  final SExpr target;

  /// The explicit level arguments.
  final List<SLevel> levels;

  /// Creates a level application.
  const SLevelAppKind(this.target, this.levels);

  @override
  bool operator ==(Object other) =>
      other is SLevelAppKind &&
      other.target == target &&
      _levelListEq(other.levels, levels);

  @override
  int get hashCode =>
      Object.hash('SLevelAppKind', target, Object.hashAll(levels));

  @override
  String toString() => 'SLevelAppKind($target, $levels)';
}

/// The `Prop` sort (v2). A single value, Prop takes no level.
final class SPropKind extends SExprKind {
  /// Creates the Prop reference.
  const SPropKind();

  @override
  bool operator ==(Object other) => other is SPropKind;

  @override
  int get hashCode => Object.hash('SPropKind', 0);

  @override
  String toString() => 'SPropKind';
}

/// The `SProp` sort (v2+). A single value, SProp takes no level.
final class SSPropKind extends SExprKind {
  /// Creates the SProp reference.
  const SSPropKind();

  @override
  bool operator ==(Object other) => other is SSPropKind;

  @override
  int get hashCode => Object.hash('SSPropKind', 0);

  @override
  String toString() => 'SSPropKind';
}

/// An equality proposition: `lhs = rhs`.
///
/// The sugar for `Eq A lhs rhs`. The carrier `A` is not written: elaboration
/// takes it from the inferred type of [lhs] in infer mode, or from an expected
/// `Eq A lhs rhs` in check mode. The explicit `Eq A lhs rhs` form remains an
/// ordinary application and elaborates to the same value.
final class SEqKind extends SExprKind {
  /// The left endpoint.
  final SExpr lhs;

  /// The right endpoint.
  final SExpr rhs;

  /// Creates an equality proposition.
  const SEqKind(this.lhs, this.rhs);

  @override
  bool operator ==(Object other) =>
      other is SEqKind && other.lhs == lhs && other.rhs == rhs;

  @override
  int get hashCode => Object.hash('SEqKind', lhs, rhs);

  @override
  String toString() => 'SEqKind($lhs = $rhs)';
}

/// List append: `xs ++ ys`.
///
/// The sugar for `append A xs ys`, where `A` is the element type of `xs`.
/// The carrier is not written: elaboration takes it from the inferred type
/// `List A` of [lhs], or from an expected `List A` in check mode. The
/// explicit `append A xs ys` application is unchanged and keeps its
/// spelling in the formatter.
final class SAppendKind extends SExprKind {
  /// The left list.
  final SExpr lhs;

  /// The right list.
  final SExpr rhs;

  /// Creates an append expression.
  const SAppendKind(this.lhs, this.rhs);

  @override
  bool operator ==(Object other) =>
      other is SAppendKind && other.lhs == lhs && other.rhs == rhs;

  @override
  int get hashCode => Object.hash('SAppendKind', lhs, rhs);

  @override
  String toString() => 'SAppendKind($lhs ++ $rhs)';
}

/// A function application: `f(x)`.
///
/// Multi-argument applications `f(x, y)` desugar during parsing into
/// nested [SAppKind]s: `SApp(SApp(f, x), y)`.
final class SAppKind extends SExprKind {
  /// The function expression.
  final SExpr fn;

  /// The argument.
  final SExpr arg;

  /// Creates an application.
  const SAppKind(this.fn, this.arg);

  @override
  bool operator ==(Object other) =>
      other is SAppKind && other.fn == fn && other.arg == arg;

  @override
  int get hashCode => Object.hash('SAppKind', fn, arg);

  @override
  String toString() => 'SAppKind($fn, $arg)';
}

/// A lambda abstraction: `(x: A) => body` or `(x) => body`.
///
/// The domain annotation is optional. When absent (`(x) => body`), the
/// lambda only elaborates in check mode against an explicit `VPi`, whose
/// domain supplies the parameter type (SPEC §5.1 "only in check mode").
final class SLamKind extends SExprKind {
  /// The parameter name.
  final String param;

  /// The source span of [param], or [DoxaSpan.synthetic] for generated binders.
  final DoxaSpan paramSpan;

  /// The parameter's type annotation, or null when unannotated.
  final SExpr? domain;

  /// The body.
  final SExpr body;

  /// Whether the binder is implicit (default explicit).
  final Icit icit;

  /// Creates a lambda.
  const SLamKind(
    this.param,
    this.domain,
    this.body, {
    this.icit = Icit.explicit,
    this.paramSpan = DoxaSpan.synthetic,
  });

  @override
  bool operator ==(Object other) =>
      other is SLamKind &&
      other.param == param &&
      other.paramSpan == paramSpan &&
      other.domain == domain &&
      other.body == body &&
      other.icit == icit;

  @override
  int get hashCode =>
      Object.hash('SLamKind', param, paramSpan, domain, body, icit);

  @override
  String toString() =>
      'SLamKind($param, $domain, $body${icit == Icit.implicit ? ", implicit" : ""})';
}

/// A local let-binding: `val x: T := e1; e2` or `val x := e1; e2`
/// (v2). The type annotation is optional, when absent, elaboration
/// infers the type from the bound expression.
///
/// When [isRec] is true, this desugars to a recursive binding
/// (`val rec` inside a block expression). The [bound] expression is a
/// lambda chain wrapping the function body, and the [domain] is the
/// Pi type of the function.
final class SLetKind extends SExprKind {
  /// The name of the bound variable.
  final String param;

  /// The source span of [param], or [DoxaSpan.synthetic] for generated binders.
  final DoxaSpan paramSpan;

  /// The optional type annotation (or return type for [isRec]).
  final SExpr? domain;

  /// The bound expression.
  final SExpr bound;

  /// The body. May reference [param] as a free variable (elaborated
  /// into a de Bruijn index pointing at the let's binder).
  final SExpr body;

  /// Whether this is a recursive `val rec` binding.
  final bool isRec;

  /// Creates a let-binding.
  const SLetKind(
    this.param,
    this.domain,
    this.bound,
    this.body, {
    this.isRec = false,
    this.paramSpan = DoxaSpan.synthetic,
  });

  @override
  bool operator ==(Object other) =>
      other is SLetKind &&
      other.param == param &&
      other.paramSpan == paramSpan &&
      other.domain == domain &&
      other.bound == bound &&
      other.body == body &&
      other.isRec == isRec;

  @override
  int get hashCode =>
      Object.hash('SLetKind', param, paramSpan, domain, bound, body, isRec);

  @override
  String toString() =>
      'SLetKind($param, ${domain ?? "_"}, $bound, $body, isRec: $isRec)';
}

/// A dependent function type: `(x: A) -> B`, or a non-dependent arrow
/// `A -> B` (when [param] is null).
final class SPiKind extends SExprKind {
  /// The parameter name, or null for a non-dependent arrow.
  final String? param;

  /// The source span of [param], or [DoxaSpan.synthetic] when unavailable.
  final DoxaSpan paramSpan;

  /// The domain type.
  final SExpr domain;

  /// The codomain. Uses [param] as a free variable if this is dependent.
  final SExpr codomain;

  /// Whether the binder is implicit (default explicit).
  final Icit icit;

  /// Creates a Pi type.
  const SPiKind(
    this.param,
    this.domain,
    this.codomain, {
    this.icit = Icit.explicit,
    this.paramSpan = DoxaSpan.synthetic,
  });

  @override
  bool operator ==(Object other) =>
      other is SPiKind &&
      other.param == param &&
      other.paramSpan == paramSpan &&
      other.domain == domain &&
      other.codomain == codomain &&
      other.icit == icit;

  @override
  int get hashCode =>
      Object.hash('SPiKind', param, paramSpan, domain, codomain, icit);

  @override
  String toString() =>
      'SPiKind($param, $domain, $codomain${icit == Icit.implicit ? ", implicit" : ""})';
}

/// A pattern-match expression.
///
/// `match scrutinee ('returning' motive)? '{' case* '}'`
///
/// * [scrutinee]: the expression being examined.
/// * [motive]: optional explicit motive annotation (the `returning` clause).
///   When null, the elaborator infers it from the expected type via the
///   expected type.
/// * [cases]: the case arms in source order. Each is either an
///   [SMatchCase] (a ctor pattern with binders) or an [SWildcardCase].
///   Arms take no separator; `case` is its own terminator. See
///   SPEC.md's note on why this diverges from `data` ctor lists (where
///   `;` is grammatically required).
final class SMatchKind extends SExprKind {
  /// The scrutinee.
  final SExpr scrutinee;

  /// Optional explicit motive (the `returning P` clause).
  final SExpr? motive;

  /// The case arms in source order.
  final List<SMatchCaseArm> cases;

  /// Creates a match expression.
  const SMatchKind(this.scrutinee, this.motive, this.cases);

  @override
  bool operator ==(Object other) =>
      other is SMatchKind &&
      other.scrutinee == scrutinee &&
      other.motive == motive &&
      _listEq(other.cases, cases);

  @override
  int get hashCode =>
      Object.hash('SMatchKind', scrutinee, motive, Object.hashAll(cases));

  @override
  String toString() =>
      motive == null
          ? 'SMatchKind($scrutinee, $cases)'
          : 'SMatchKind($scrutinee returning $motive, $cases)';
}

/// Quotient type formation: `Quot(A, R)`.
final class SQuotKind extends SExprKind {
  /// The field.
  final SExpr carrier;

  /// The field.
  final SExpr relation;

  /// The field.
  const SQuotKind(this.carrier, this.relation);
  @override
  bool operator ==(Object other) =>
      other is SQuotKind &&
      other.carrier == carrier &&
      other.relation == relation;
  @override
  int get hashCode => Object.hash('SQuotKind', carrier, relation);
  @override
  String toString() => 'SQuotKind($carrier, $relation)';
}

/// Quotient injection: `Quot.mk(a)`.
final class SQuotMkKind extends SExprKind {
  /// The field.
  final SExpr arg;

  /// The field.
  const SQuotMkKind(this.arg);
  @override
  bool operator ==(Object other) => other is SQuotMkKind && other.arg == arg;
  @override
  int get hashCode => Object.hash('SQuotMkKind', arg);
  @override
  String toString() => 'SQuotMkKind($arg)';
}

/// Quotient elimination: `Quot.lift(fn, proof)`.
///
/// The term denotes the induced map `Quot A R -> B`; an expected function
/// type supplies the quotient, the result type, and the relation.
final class SQuotLiftKind extends SExprKind {
  /// The function on the carrier.
  final SExpr fn;

  /// The compatibility proof.
  final SExpr proof;

  /// Creates a quotient elimination.
  const SQuotLiftKind(this.fn, this.proof);
  @override
  bool operator ==(Object other) =>
      other is SQuotLiftKind && other.fn == fn && other.proof == proof;
  @override
  int get hashCode => Object.hash('SQuotLiftKind', fn, proof);
  @override
  String toString() => 'SQuotLiftKind($fn, $proof)';
}

/// Quotient soundness: `Quot.sound(proof)`.
///
/// Checked against an expected `Eq (Quot A R) (mk a) (mk b)`, so the two
/// injected elements come from that type rather than from the argument.
final class SQuotSoundKind extends SExprKind {
  /// The witness that the relation holds.
  final SExpr proof;

  /// The field.
  const SQuotSoundKind(this.proof);
  @override
  bool operator ==(Object other) =>
      other is SQuotSoundKind && other.proof == proof;
  @override
  int get hashCode => Object.hash('SQuotSoundKind', proof);
  @override
  String toString() => 'SQuotSoundKind($proof)';
}

/// The propositional quotient eliminator: `Quot.ind proof`.
///
/// Checked against an expected `(q : Quot A R) -> P q`. The expected type
/// supplies the quotient and the motive; the proof inhabits
/// `(a : A) -> P (mk a)`.
final class SQuotIndKind extends SExprKind {
  /// The proof on the injections.
  final SExpr proof;

  /// Creates a quotient eliminator.
  const SQuotIndKind(this.proof);
  @override
  bool operator ==(Object other) =>
      other is SQuotIndKind && other.proof == proof;
  @override
  int get hashCode => Object.hash('SQuotIndKind', proof);
  @override
  String toString() => 'SQuotIndKind($proof)';
}

/// A single case arm in a match expression. Sealed: exactly
/// [SMatchCase] (ctor pattern) or [SWildcardCase]./// A single case arm in a match expression. Sealed: exactly
/// [SMatchCase] (ctor pattern) or [SWildcardCase].
sealed class SMatchCaseArm {
  /// Base constructor.
  const SMatchCaseArm();

  /// The arm's source span (covers `case ... => body`).
  DoxaSpan get span;

  /// The arm's right-hand side.
  SExpr get body;
}

/// A constructor case arm: `case <ctor> <binder>* => body`.
///
/// [ctor] is the constructor name as it appears in source (elaboration
/// resolves it against the scrutinee's type). [binders] are the pattern
/// variable names, one per constructor argument. Underscore binders
/// (`_`) are allowed and stored literally as `"_"`, elaboration treats
/// them as unused but still introduces the binder slot.
final class SMatchCase extends SMatchCaseArm {
  /// The constructor name.
  final String ctor;

  /// The pattern binders, in left-to-right order.
  final List<String> binders;

  @override
  final SExpr body;

  @override
  final DoxaSpan span;

  /// Creates a ctor case arm.
  const SMatchCase(this.ctor, this.binders, this.body, this.span);

  @override
  bool operator ==(Object other) =>
      other is SMatchCase &&
      other.ctor == ctor &&
      _listEq(other.binders, binders) &&
      other.body == body &&
      other.span == span;

  @override
  int get hashCode =>
      Object.hash('SMatchCase', ctor, Object.hashAll(binders), body, span);

  @override
  String toString() => 'SMatchCase($ctor ${binders.join(' ')} => $body)';
}

/// A wildcard case arm: `case _ => body`. Matches any residual
/// constructor. Semantically equivalent to providing a case for every
/// unlisted constructor; at elaboration time it makes the coverage
/// check pass with whatever ctors weren't explicitly named.
final class SWildcardCase extends SMatchCaseArm {
  @override
  final SExpr body;

  @override
  final DoxaSpan span;

  /// Creates a wildcard case arm.
  const SWildcardCase(this.body, this.span);

  @override
  bool operator ==(Object other) =>
      other is SWildcardCase && other.body == body && other.span == span;

  @override
  int get hashCode => Object.hash('SWildcardCase', body, span);

  @override
  String toString() => 'SWildcardCase(_ => $body)';
}

bool _listEq<T>(List<T> a, List<T> b) {
  if (a.length != b.length) return false;
  for (var i = 0; i < a.length; i++) {
    if (a[i] != b[i]) return false;
  }
  return true;
}

/// A surface expression: a [SExprKind] paired with a source [DoxaSpan].
///
/// Equality includes both kind and span so that round-trip tests (parse
/// → serialize → parse) can be exact. To compare ignoring spans, compare
/// `.kind` directly.
final class SExpr {
  /// The structural shape of this expression.
  final SExprKind kind;

  /// The source span covering this expression.
  final DoxaSpan span;

  /// Creates a spanned expression.
  const SExpr(this.kind, this.span);

  /// Create a new [SExpr] with a different [kind] but the same [span].
  SExpr withKind(SExprKind newKind) => SExpr(newKind, span);

  @override
  bool operator ==(Object other) =>
      other is SExpr && other.kind == kind && other.span == span;

  @override
  int get hashCode => Object.hash('SExpr', kind, span);

  @override
  String toString() => 'SExpr($kind @ $span)';
}

// ---------------------------------------------------------------------------
// Declarations
// ---------------------------------------------------------------------------

/// The shape of a top-level declaration (position-free).
sealed class SDeclKind {
  /// Base constructor.
  const SDeclKind();

  /// The bound name.
  String get name;
}

/// An import declaration: `import "path/to/file.doxa"` or
/// `import "path/to/file.doxa" { name1, name2 }`.
final class SImportKind extends SDeclKind {
  /// The module path (as parsed from the source).
  final String path;

  /// The list of names to selectively import. When empty, all names
  /// from the module are imported.
  final List<String> importedNames;

  /// Optional alias for namespace-qualified access, e.g.
  /// `import "nat.doxa" as N` yields alias `"N"`.
  final String? alias;

  @override
  String get name => path;

  /// Creates an import declaration.
  const SImportKind(this.path, {this.importedNames = const [], this.alias});

  @override
  bool operator ==(Object other) =>
      other is SImportKind &&
      other.path == path &&
      _listEq(other.importedNames, importedNames) &&
      other.alias == alias;

  @override
  int get hashCode =>
      Object.hash('SImportKind', path, Object.hashAll(importedNames), alias);

  @override
  String toString() {
    final parts = <String>[path];
    if (importedNames.isNotEmpty) parts.add('importedNames: $importedNames');
    if (alias != null) parts.add('alias: $alias');
    return 'SImportKind(${parts.join(', ')})';
  }
}

/// A value binding: `val x: T := e` or `val x := e`.
final class SValKind extends SDeclKind {
  @override
  final String name;

  /// The optional type annotation.
  final SExpr? type;

  /// The bound expression.
  final SExpr body;

  /// When true, this binding is opaque (never unfolds during conversion).
  final bool isOpaque;

  /// Ordered source names of the declaration's level parameters.
  final List<String> levelParams;

  /// Creates a val declaration.
  const SValKind(
    this.name,
    this.type,
    this.body, {
    this.isOpaque = false,
    this.levelParams = const <String>[],
  });

  @override
  bool operator ==(Object other) =>
      other is SValKind &&
      other.name == name &&
      other.type == type &&
      other.body == body &&
      other.isOpaque == isOpaque &&
      _listEq(other.levelParams, levelParams);

  @override
  int get hashCode => Object.hash(
    'SValKind',
    name,
    type,
    body,
    isOpaque,
    Object.hashAll(levelParams),
  );

  @override
  String toString() =>
      'SValKind($name, $type, $body, isOpaque: $isOpaque'
      '${levelParams.isEmpty ? '' : ', levelParams: $levelParams'})';
}

/// A type alias: `type N = T`.
final class STypeAliasKind extends SDeclKind {
  @override
  final String name;

  /// The aliased type expression.
  final SExpr body;

  /// Ordered source names of the declaration's level parameters.
  final List<String> levelParams;

  /// Creates a type alias.
  const STypeAliasKind(
    this.name,
    this.body, {
    this.levelParams = const <String>[],
  });

  @override
  bool operator ==(Object other) =>
      other is STypeAliasKind &&
      other.name == name &&
      other.body == body &&
      _listEq(other.levelParams, levelParams);

  @override
  int get hashCode =>
      Object.hash('STypeAliasKind', name, body, Object.hashAll(levelParams));

  @override
  String toString() =>
      'STypeAliasKind($name, $body'
      '${levelParams.isEmpty ? '' : ', levelParams: $levelParams'})';
}

/// One member of a mutual `data` block: a data-kind plus the source
/// span of this specific member.
///
/// Exists because the "kind has no position data; wrapper does"
/// discipline from this file's header means [SDataKind] itself
/// cannot carry a span, but a mutual block needs per-member spans
/// for precise positivity / shape diagnostics (SPEC §6). This
/// wrapper is the named analogue of [SCtorDecl] for the block
/// context, kind + span, sitting inside the containing block kind.
final class SDataBlockMember {
  /// The data declaration.
  final SDataKind data;

  /// This member's source span (from the `data` or `and data` keyword
  /// through the closing `}` of its ctor list).
  final DoxaSpan span;

  /// Creates a block-member wrapper.
  const SDataBlockMember(this.data, this.span);

  @override
  String toString() => 'SDataBlockMember(${data.name} @ $span)';
}

/// A block of mutually-declared `data` decls:
/// `data A ... and data B ... and data C ...`.
///
/// All data names in the block are in scope during every ctor's
/// elaboration, so ctors of A can mention B and vice versa.
/// Positivity is checked across the whole mutual set: a ctor's arg
/// type may not mention ANY of the block's names in a strictly-
/// negative position.
///
/// Single `data` decls (with no `and`) parse as `SDataKind` directly,
/// not wrapped in this block type, mirroring how `fun` / `SFunKind`
/// and `SFunBlockKind` relate.
final class SDataBlockKind extends SDeclKind {
  /// The block's members (≥ 1; the block form is only emitted by the
  /// parser when `and data` chains produce ≥ 2).
  final List<SDataBlockMember> members;

  /// Creates a mutual data block.
  const SDataBlockKind(this.members);

  /// The first name in the block (for duplicate-decl diagnostics).
  @override
  String get name => members.first.data.name;

  @override
  String toString() =>
      'SDataBlockKind([${members.map((m) => m.data.name).join(', ')}])';
}

/// One member of a mutual `fun` block: a fun-kind plus the source
/// span of this specific member. Same discipline as [SDataBlockMember].
final class SFunBlockMember {
  /// The function declaration.
  final SFunKind fun;

  /// This member's source span.
  final DoxaSpan span;

  /// Creates a block-member wrapper.
  const SFunBlockMember(this.fun, this.span);

  @override
  String toString() => 'SFunBlockMember(${fun.name} @ $span)';
}

/// A block of mutually-declared `fun`s: `fun f ... and fun g ... and fun h ...`.
///
/// All names in the block are in scope during each body's elaboration
/// Recursion, self or mutual, is accepted
/// when the structural-recursion check passes (see
/// `NonStructuralRecursion` in elab.dart): every recursive call must
/// pass a strict sub-term of the caller's designated decreasing
/// argument. Blocks produce a [CorecursiveGroup] which the CLI
/// consumes to pre-scope the members in Ctx before checking any body.
final class SFunBlockKind extends SDeclKind {
  /// The block's members (≥ 1).
  final List<SFunBlockMember> members;

  /// Creates a mutual fun block.
  const SFunBlockKind(this.members);

  /// The first name in the block is the block's representative name
  /// (for duplicate-decl checking at the block-start span); callers
  /// iterate over .members for the full member list.
  @override
  String get name => members.first.fun.name;

  @override
  String toString() =>
      'SFunBlockKind([${members.map((m) => m.fun.name).join(', ')}])';
}

/// One `(R, W)` relation and well-foundedness pair in a `using` clause.
///
/// [relation] has type `A -> A -> Prop` and [proof] has type
/// `(x: A) -> Acc A R x` for the corresponding measure component's
/// carrier type `A`. [span] covers the parenthesized pair.
final class SUsingPair {
  /// The relation expression.
  final SExpr relation;

  /// The well-foundedness proof expression.
  final SExpr proof;

  /// The span of `(relation, proof)`.
  final DoxaSpan span;

  /// Creates a using pair.
  const SUsingPair(this.relation, this.proof, this.span);

  @override
  bool operator ==(Object other) =>
      other is SUsingPair &&
      other.relation == relation &&
      other.proof == proof &&
      other.span == span;

  @override
  int get hashCode => Object.hash('SUsingPair', relation, proof, span);

  @override
  String toString() => 'SUsingPair($relation, $proof @ $span)';
}

/// A function declaration: `fun f[A: Type](x: A): A := x`.
///
/// Desugars during elaboration to an `SValKind` whose type is the
/// implied Pi over type params and value params, and whose body is the
/// nested lambdas over the same.
final class SFunKind extends SDeclKind {
  @override
  final String name;

  /// Type parameters, each with an optional kind annotation and an
  /// icity flag. Explicit type params are written
  /// `[A: Type]`; implicit type params are written `{A: Type}`.
  /// Both may be mixed in sequence: `fun f[A: Type]{B: Type}(...)`
  /// is `A` explicit then `B` implicit.
  final List<SFunTypeParam> typeParams;

  /// Value parameters, each with a required type annotation.
  final List<(String, SExpr)> params;

  /// Source spans for [params], in the same order.
  final List<DoxaSpan> paramSpans;

  /// The declared return type.
  final SExpr returnType;

  /// The body.
  final SExpr body;

  /// When true, this fun is opaque (never unfolds during conversion).
  final bool isOpaque;

  /// Optional `{struct <name>}` annotation naming a value parameter
  /// as the structurally decreasing argument. When null, the first
  /// explicit value parameter is used (SPEC, Structural recursion).
  final String? structAnn;

  /// Termination measure components supplied by a `decreases (e1, ...,
  /// en)` annotation. A single component is a Nat-valued measure
  /// expression over the value parameters; several components form the
  /// lexicographic tuple of parameter names. When non-null, the measured
  /// checker replaces the structural-recursion check for this member.
  final List<SExpr>? decreases;

  /// Optional `using (R, W), ...` relation/well-foundedness pairs after
  /// a `decreases` clause. One pair per measure component in component
  /// order; null when the clause is absent.
  final List<SUsingPair>? usingPairs;

  /// The source span of the `using` clause (keyword through last pair),
  /// or null when absent.
  final DoxaSpan? usingSpan;

  /// Optional `decreasing_by { ... }` block. The block is a tactic block
  /// that proves the decrease obligation at a recursive call site. It is
  /// only valid with a single measure component.
  final SExpr? decreasingBy;

  /// Ordered source names of the declaration's level parameters.
  final List<String> levelParams;

  /// Creates a fun declaration.
  const SFunKind(
    this.name,
    this.typeParams,
    this.params,
    this.returnType,
    this.body, {
    this.isOpaque = false,
    this.structAnn,
    this.decreases,
    this.usingPairs,
    this.usingSpan,
    this.decreasingBy,
    this.paramSpans = const [],
    this.levelParams = const <String>[],
  });

  @override
  bool operator ==(Object other) =>
      other is SFunKind &&
      other.name == name &&
      other.typeParams == typeParams &&
      other.params == params &&
      other.paramSpans == paramSpans &&
      other.returnType == returnType &&
      other.body == body &&
      other.isOpaque == isOpaque &&
      other.structAnn == structAnn &&
      other.usingSpan == usingSpan &&
      other.decreasingBy == decreasingBy &&
      _listEq(other.levelParams, levelParams) &&
      _listEq(other.decreases ?? const [], decreases ?? const []) &&
      _listEq(other.usingPairs ?? const [], usingPairs ?? const []);

  @override
  int get hashCode => Object.hash(
    'SFunKind',
    name,
    typeParams,
    params,
    paramSpans,
    returnType,
    body,
    isOpaque,
    structAnn,
    usingSpan,
    decreasingBy,
    Object.hashAll(levelParams),
    Object.hashAll(decreases ?? const []),
    Object.hashAll(usingPairs ?? const []),
  );

  @override
  String toString() =>
      'SFunKind($name, typeParams: $typeParams, params: $params, '
      'returnType: $returnType, body: $body, isOpaque: $isOpaque'
      '${structAnn != null ? ", structAnn: $structAnn" : ""}'
      '${decreases != null ? ", decreases: $decreases" : ""}'
      '${usingPairs != null ? ", usingPairs: $usingPairs" : ""}'
      '${decreasingBy != null ? ", decreasingBy: $decreasingBy" : ""})';
}

/// A single type-parameter entry on a `fun` declaration.
///
/// Carries the name, the optional kind annotation, and the icity
/// flag (explicit for `[A: Type]` or implicit for `{A: Type}`).
/// When [constraints] is non-empty, the parameter is constrained
/// (e.g. `A: Eq & Ord`).
final class SFunTypeParam {
  /// The parameter's source name.
  final String name;

  /// The source span of [name], or [DoxaSpan.synthetic] for generated params.
  final DoxaSpan span;

  /// Optional kind annotation (`Type`, `Type 1`, etc.). Null when
  /// the user wrote `[A]` / `{A}` without a colon.
  final SExpr? kind;

  /// `true` iff the parameter was written with `{…}` syntax.
  final bool isImplicit;

  /// Typeclass constraints on this parameter, e.g. `[A: Eq & Ord]`
  /// produces `[SIdent("Eq"), SIdent("Ord")]`.
  final List<SExpr> constraints;

  /// Creates a type-parameter entry.
  const SFunTypeParam(
    this.name,
    this.kind, {
    required this.isImplicit,
    this.constraints = const [],
    this.span = DoxaSpan.synthetic,
  });

  @override
  String toString() {
    final cPart = constraints.isEmpty ? '' : ' : ${constraints.join(" & ")}';
    final brackets = isImplicit ? '{$name$cPart}' : '[$name$cPart]';
    return brackets;
  }
}

/// A single method declaration inside a `typeclass` block.
final class SClassMethod {
  /// The method name.
  final String name;

  /// The method's type signature (return type after `:`), or null
  /// for methods with only a default body.
  final SExpr? type;

  /// Optional default implementation.
  final SExpr? defaultBody;

  /// Level parameters written on the method. Methods use the enclosing
  /// class's level list; a nonempty list is rejected with
  /// [UnexpectedLevelParams].
  final List<String> levelParams;

  /// Creates a class method.
  const SClassMethod(
    this.name,
    this.type, {
    this.defaultBody,
    this.levelParams = const <String>[],
  });

  @override
  bool operator ==(Object other) =>
      other is SClassMethod &&
      other.name == name &&
      other.type == type &&
      other.defaultBody == defaultBody &&
      _listEq(other.levelParams, levelParams);

  @override
  int get hashCode => Object.hash(
    'SClassMethod',
    name,
    type,
    defaultBody,
    Object.hashAll(levelParams),
  );

  @override
  String toString() =>
      'SClassMethod($name, $type'
      '${levelParams.isEmpty ? '' : ', levelParams: $levelParams'}'
      '${defaultBody != null ? ", default: $defaultBody" : ""})';
}

/// A typeclass declaration: `typeclass Eq[A] { fun equals(x: A, y: A): Bool }`.
final class STypeclassKind extends SDeclKind {
  @override
  final String name;

  /// Type parameters like `[A: Type]` etc.
  final List<(String, SExpr?)> typeParams;

  /// Direct superclass constraints in declaration order, e.g.
  /// `Eq[A]` and `Ord[A]` in `typeclass C[A]: Eq[A] & Ord[A]`.
  final List<SExpr>? _superclasses;

  /// The single-superclass constructor argument, kept as an alias for
  /// callers that predate multiple superclasses.
  final SExpr? _singleSuperclass;

  /// Direct superclass constraints in declaration order.
  List<SExpr> get superclasses =>
      _superclasses ??
      (_singleSuperclass == null
          ? const <SExpr>[]
          : <SExpr>[_singleSuperclass]);

  /// The first direct superclass constraint, or null when none is declared.
  SExpr? get superclass {
    final parents = superclasses;
    return parents.isEmpty ? null : parents.first;
  }

  /// The class methods.
  final List<SClassMethod> methods;

  /// Ordered source names of the declaration's level parameters.
  final List<String> levelParams;

  /// Creates a typeclass declaration.
  const STypeclassKind(
    this.name,
    this.typeParams,
    this.methods, {
    List<SExpr>? superclasses,
    SExpr? superclass,
    this.levelParams = const <String>[],
  }) : assert(superclasses == null || superclass == null),
       _superclasses = superclasses,
       _singleSuperclass = superclass;

  @override
  bool operator ==(Object other) =>
      other is STypeclassKind &&
      other.name == name &&
      other.typeParams == typeParams &&
      _listEq(other.superclasses, superclasses) &&
      other.methods == methods &&
      _listEq(other.levelParams, levelParams);

  @override
  int get hashCode => Object.hash(
    'STypeclassKind',
    name,
    typeParams,
    Object.hashAll(superclasses),
    methods,
    Object.hashAll(levelParams),
  );

  @override
  String toString() =>
      'STypeclassKind($name, $typeParams, superclasses: $superclasses, '
      'methods: $methods)';
}

/// An instance declaration:
/// `impl[A: Eq] Eq[List A] { fun equals(x, y) { x == y } }`.
final class SImplKind extends SDeclKind {
  @override
  final String name;

  /// The instance's own type parameters, empty for a bare instance.
  ///
  /// Uses the `fun` parameter syntax: `[A: Type]` explicit, `{A: Type}`
  /// implicit, and constraints `[A: Eqb]` on explicit groups.
  final List<SFunTypeParam> typeParams;

  /// The typeclass reference with arguments, e.g. `App(SIdent("Eq"), SIdent("Int"))`.
  final SExpr typeclassRef;

  /// The method implementations.
  final List<SFunKind> members;

  /// Ordered source names of the declaration's level parameters.
  final List<String> levelParams;

  /// Creates an instance declaration.
  const SImplKind(
    this.typeParams,
    this.typeclassRef,
    this.members, {
    this.name = '',
    this.levelParams = const <String>[],
  });

  @override
  bool operator ==(Object other) =>
      other is SImplKind &&
      other.name == name &&
      other.typeParams == typeParams &&
      other.typeclassRef == typeclassRef &&
      other.members == members &&
      _listEq(other.levelParams, levelParams);

  @override
  int get hashCode => Object.hash(
    'SImplKind',
    name,
    typeParams,
    typeclassRef,
    members,
    Object.hashAll(levelParams),
  );

  @override
  String toString() =>
      'SImplKind($name, $typeParams, $typeclassRef, members: $members)';
}

/// An inductive type declaration: `data Name[params] : indices -> sort { ctors }`.
///
/// Examples (SPEC §8.4):
///
/// ```
/// data Nat : Type { zero : Nat; succ : Nat -> Nat }
/// data List[A: Type] : Type { nil : List[A]; cons : A -> List[A] -> List[A] }
/// data Vec[A: Type] : Nat -> Type {
///   vnil  : Vec[A] zero
///   vcons : (n: Nat) -> A -> Vec[A] n -> Vec[A] (succ n)
/// }
/// ```
///
/// [typeParams] is the parameter telescope (`[A: Type, ...]`).
/// [indices] is the list of index types appearing before the target sort
/// (for `Vec`, `[Nat]`; for parametric-only types like `List`, empty).
/// [sort] is the universe the family lives in (`Type`, `Type 1`, `Prop`).
/// [ctors] is the list of constructor declarations in source order.
///
/// Each [SCtorDecl] stores its declared type as an [SExpr]. Elaboration
/// decomposes that arrow structure into an argument telescope plus result
/// indices (see `DataDecl` and `CtorDecl` in `elab.dart`).
final class SDataKind extends SDeclKind {
  @override
  final String name;

  /// Parameter telescope, each with an optional kind annotation.
  final List<(String, SExpr?)> typeParams;

  /// The full "indices -> sort" expression written after `:`.
  ///
  /// For a non-indexed family this is just the sort (`Type`, `Type 1`,
  /// `Prop`). For an indexed family it is a Pi chain whose codomain is
  /// the target sort and whose domains are the index types, in order:
  /// `Nat -> Type` for `data Vec[A] : Nat -> Type`. Elaboration walks
  /// the Pi chain to split indices from the target sort.
  ///
  /// Keeping this as one [SExpr] rather than splitting indices and
  /// sort at parse time means the parser reuses the existing
  /// expression grammar and the elaborator does the structural
  /// decomposition in one place.
  final SExpr signature;

  /// Constructor declarations in source order.
  final List<SCtorDecl> ctors;

  /// Original fields when this declaration used product form.
  ///
  /// The parser still puts the generated `mk` constructor in [ctors] so that
  /// elaboration and name resolution keep their constructor-only view. The
  /// formatter uses this field to retain the product declaration spelling.
  final List<SCtorDecl>? productFields;

  /// Offset immediately after the closing brace of the declaration body.
  ///
  /// Parser spans include trailing whitespace and comments. The formatter uses
  /// this offset to distinguish comments inside a data body from comments
  /// before the following declaration.
  final int? bodyEnd;

  /// Ordered source names of the declaration's level parameters.
  final List<String> levelParams;

  /// Creates a data-type declaration.
  const SDataKind(
    this.name,
    this.typeParams,
    this.signature,
    this.ctors, {
    this.productFields,
    this.bodyEnd,
    this.levelParams = const <String>[],
  });

  @override
  String toString() =>
      'SDataKind($name, typeParams: $typeParams, signature: $signature, '
      'ctors: $ctors${productFields == null ? "" : ", productFields: $productFields"})';
}

/// A single constructor declaration inside an [SDataKind].
///
/// [type] is the full declared type including argument arrows and the
/// result-type shape (e.g. `(n: Nat) -> A -> Vec[A] n -> Vec[A] (succ n)`).
/// [span] covers the constructor's source text.
final class SCtorDecl {
  /// The constructor's name (e.g. `zero`, `succ`, `cons`, `vcons`).
  final String name;

  /// The full declared type (arrows + result indices).
  final SExpr type;

  /// The source span of this constructor.
  final DoxaSpan span;

  /// Creates a constructor declaration.
  const SCtorDecl(this.name, this.type, this.span);

  @override
  bool operator ==(Object other) =>
      other is SCtorDecl &&
      other.name == name &&
      other.type == type &&
      other.span == span;

  @override
  int get hashCode => Object.hash('SCtorDecl', name, type, span);

  @override
  String toString() => 'SCtorDecl($name : $type @ $span)';
}

/// A top-level declaration: a [SDeclKind] paired with a source [DoxaSpan].
final class SDecl {
  /// The structural shape.
  final SDeclKind kind;

  /// The source span covering this declaration.
  final DoxaSpan span;

  /// Creates a spanned declaration.
  const SDecl(this.kind, this.span);

  /// The bound name.
  String get name => kind.name;

  @override
  bool operator ==(Object other) =>
      other is SDecl && other.kind == kind && other.span == span;

  @override
  int get hashCode => Object.hash('SDecl', kind, span);

  @override
  String toString() => 'SDecl($kind @ $span)';
}

/// A tactic step in a `by { ... }` block.
sealed class STacticStep {
  const STacticStep();
}

/// `intro name?`: introduces a Pi binder (optionally naming it).
final class STacticIntro extends STacticStep {
  /// The field.
  final String? name;

  /// The field.
  const STacticIntro(this.name);
  @override
  String toString() => 'STacticIntro(${name ?? "_"})';
}

/// `exact expr`: provides an explicit proof term.
final class STacticExact extends STacticStep {
  /// The field.
  final SExpr expr;

  /// The field.
  const STacticExact(this.expr);
  @override
  String toString() => 'STacticExact($expr)';
}

/// `apply expr`: applies a lemma, creating subgoals for its arguments.
final class STacticApply extends STacticStep {
  /// The field.
  final SExpr expr;

  /// The field.
  const STacticApply(this.expr);
  @override
  String toString() => 'STacticApply($expr)';
}

/// `refl`: closes `Eq A x x` goals using reflexivity.
final class STacticRefl extends STacticStep {
  /// The field.
  const STacticRefl();
  @override
  String toString() => 'STacticRefl';
}

/// `rewrite expr`: rewrites the goal using an equality proof.
final class STacticRewrite extends STacticStep {
  /// The field.
  final SExpr expr;

  /// The field.
  const STacticRewrite(this.expr);
  @override
  String toString() => 'STacticRewrite($expr)';
}

/// `induction name`: performs case analysis on a variable.
final class STacticInduction extends STacticStep {
  /// The field.
  final String name;

  /// The field.
  const STacticInduction(this.name);
  @override
  String toString() => 'STacticInduction($name)';
}

/// `revert name`: moves a local binder back into the goal.
final class STacticRevert extends STacticStep {
  /// The field.
  final String name;

  /// The field.
  const STacticRevert(this.name);
  @override
  String toString() => 'STacticRevert($name)';
}

/// `trivial`: tries `refl` and simple context lookups.
final class STacticTrivial extends STacticStep {
  /// The field.
  const STacticTrivial();
  @override
  String toString() => 'STacticTrivial';
}

/// `simp [lemmas]`: normalises the goal and rewrites with equality
/// lemmas to a fixed point.
final class STacticSimp extends STacticStep {
  /// Extra equalities; empty means the context hypotheses alone.
  final List<SExpr> lemmas;

  /// Creates a `simp` step with an optional lemma list.
  const STacticSimp(this.lemmas);
  @override
  String toString() => 'STacticSimp(${lemmas.join(', ')})';
}

/// `cases name`: destructs a variable into one subgoal per constructor.
final class STacticCases extends STacticStep {
  /// The variable to destruct.
  final String name;

  /// Creates a `cases` step.
  const STacticCases(this.name);
  @override
  String toString() => 'STacticCases($name)';
}

/// `constructor`: applies the first matching constructor of the goal.
final class STacticConstructor extends STacticStep {
  /// Creates a `constructor` step.
  const STacticConstructor();
  @override
  String toString() => 'STacticConstructor';
}

/// `auto [depth]`: depth-bounded proof search.
final class STacticAuto extends STacticStep {
  /// The search depth; 5 when the source omits it.
  final int depth;

  /// Creates an `auto` step.
  const STacticAuto(this.depth);
  @override
  String toString() => 'STacticAuto($depth)';
}

/// `omega`: normalises both sides of an arithmetic equality and tries the
/// arithmetic lemmas in scope.
final class STacticOmega extends STacticStep {
  /// Creates an `omega` step.
  const STacticOmega();
  @override
  String toString() => 'STacticOmega';
}

/// `have name : T := proof` or `have name : T`: adds a local fact.
///
/// The declared type and the optional proof are elaborated in the tactic's
/// current context. Without a proof the fact becomes a subgoal, worked on
/// before the main goal; with a proof the fact is bound directly and the
/// main goal is the only subgoal.
final class STacticHave extends STacticStep {
  /// The fact's name.
  final String name;

  /// The fact's declared type.
  final SExpr type;

  /// The proof, or null when the fact is left as a subgoal.
  final SExpr? proof;

  /// Creates a `have` step.
  const STacticHave(this.name, this.type, [this.proof]);

  @override
  String toString() =>
      'STacticHave($name, $type${proof == null ? '' : ', $proof'})';
}

/// An intersection of typeclass constraints: `Eq & Ord`.
///
/// Used in constrained type parameters like `[A: Eq & Ord]`.
/// Produced by the parser when `&` separates constraint identifiers
/// in a type parameter annotation.
final class SIntersectionKind extends SExprKind {
  /// The constraint expressions.
  final List<SExpr> constraints;

  /// Creates an intersection kind.
  const SIntersectionKind(this.constraints);

  @override
  bool operator ==(Object other) =>
      other is SIntersectionKind && _listEq(other.constraints, constraints);

  @override
  int get hashCode =>
      Object.hash('SIntersectionKind', Object.hashAll(constraints));

  @override
  String toString() => 'SIntersectionKind(${constraints.join(" & ")})';
}

/// A tactic block: `by { step; step; ... }`.
///
/// An atom-level expression that creates a fresh goal meta and runs the
/// tactic sequence against it. When the tactic sequence solves the meta,
/// the resulting term replaces the `by` block at elaboration time.
final class SByKind extends SExprKind {
  /// The tactic steps (may include `|` for alternatives at each position).
  final List<List<STacticStep>> steps;

  /// Parallel call-site labels for a labelled `decreasing_by` block.
  ///
  /// Null for an ordinary unlabelled block. For a labelled block each entry
  /// is the source label, or null for an arm that omitted one (the elaborator
  /// rejects a mixed block). The list has the same length as [steps].
  final List<String?>? armLabels;

  /// Source span of each label, parallel to [steps] and [armLabels].
  final List<DoxaSpan>? armLabelSpans;

  /// Source span of each whole arm (label through last tactic step),
  /// parallel to [steps]. Null for an unlabelled block.
  final List<DoxaSpan>? armSpans;

  /// Creates a by-block expression.
  ///
  /// [steps] is a list of alternatives: each element is a list of
  /// sequentially-composed steps. The first alternative that succeeds
  /// is used. For simple sequences without alternatives, wrap in a
  /// single-element list.
  const SByKind(
    this.steps, {
    this.armLabels,
    this.armLabelSpans,
    this.armSpans,
  });

  /// Whether this block carries named call-site arms.
  bool get hasArmLabels => armLabels != null;

  @override
  bool operator ==(Object other) =>
      other is SByKind &&
      _listEq(other.steps, steps) &&
      _listEq(
        other.armLabels ?? const <String?>[],
        armLabels ?? const <String?>[],
      );

  @override
  int get hashCode => Object.hash(
    'SByKind',
    Object.hashAll(steps.map(Object.hashAll)),
    Object.hashAll(armLabels ?? const <String?>[]),
  );

  @override
  String toString() =>
      armLabels == null
          ? 'SByKind($steps)'
          : 'SByKind($steps, armLabels: $armLabels)';
}

/// A `calc` endpoint hole: the underscore in `_ = rhs := proof`.
///
/// The hole stands only in a `calc` endpoint. The elaborator replaces it
/// with the previous step's right endpoint, or with an endpoint read from
/// the chain's goal type. It is not a general wildcard expression.
final class SCalcHoleKind extends SExprKind {
  /// Creates a calc endpoint hole.
  const SCalcHoleKind();

  @override
  bool operator ==(Object other) => other is SCalcHoleKind;

  @override
  int get hashCode => Object.hash('SCalcHoleKind', 0);

  @override
  String toString() => 'SCalcHoleKind()';
}

/// One step of a `calc` chain: `lhs = rhs := proof`.
final class SCalcStep {
  /// The step's left endpoint, the previous step's right endpoint.
  ///
  /// An [SCalcHoleKind] means the endpoint is inferred: the first step's
  /// hole comes from the goal's left endpoint, and a later step's hole
  /// comes from the previous step's right endpoint.
  final SExpr lhs;

  /// The step's right endpoint.
  ///
  /// An [SCalcHoleKind] is accepted only on the last step, where it comes
  /// from the goal's right endpoint.
  final SExpr rhs;

  /// The proof of `Eq A lhs rhs`.
  final SExpr proof;

  /// The step's source span, from the left endpoint to the proof.
  final DoxaSpan span;

  /// Creates a chain step.
  const SCalcStep(this.lhs, this.rhs, this.proof, this.span);

  @override
  bool operator ==(Object other) =>
      other is SCalcStep &&
      other.lhs == lhs &&
      other.rhs == rhs &&
      other.proof == proof;

  @override
  int get hashCode => Object.hash(lhs, rhs, proof);

  @override
  String toString() => 'SCalcStep($lhs = $rhs := $proof)';
}

/// A `calc` chain: `calc(lhs = rhs := proof; ...)`.
///
/// An atom-level expression. Every endpoint has the type of the first
/// endpoint; each step proves the equality between its own endpoints; the
/// chain elaborates to the transitivity proof `Eq A first last`. An endpoint
/// written `_` is inferred from the previous step or from the chain's goal
/// type; the chain then elaborates to the same term as the explicit form.
final class SCalcKind extends SExprKind {
  /// The chain's steps, in source order.
  final List<SCalcStep> steps;

  /// Creates a `calc` chain.
  const SCalcKind(this.steps);

  @override
  bool operator ==(Object other) =>
      other is SCalcKind && _listEq(other.steps, steps);

  @override
  int get hashCode => Object.hash('SCalcKind', Object.hashAll(steps));

  @override
  String toString() => 'SCalcKind($steps)';
}

/// Whether two source level lists are structurally equal.
bool _levelListEq(List<SLevel> a, List<SLevel> b) {
  if (a.length != b.length) return false;
  for (var i = 0; i < a.length; i++) {
    if (a[i] != b[i]) return false;
  }
  return true;
}

/// A Doxa program: a sequence of declarations.
final class SProgram {
  /// The program's declarations in source order.
  final List<SDecl> decls;

  /// Creates a program.
  const SProgram(this.decls);
}
