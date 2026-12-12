/// GreenNode concrete syntax tree for Doxa.
///
/// Builds a lossless [GreenNode] tree by aligning the Phase 0 tokenizer
/// output with the existing AST ([SProgram]) spans. This avoids
/// duplicating the 800-line parser while still producing a position-
/// indexable, source-reconstructable CST.
///
/// The tree follows the AST that `parse.dart` produces. When the parser
/// recovers from a malformed declaration, the tokens the AST does not cover
/// become an unexpected-region node, so the tree stays lossless.
library;

import 'package:rumil/rumil.dart';
import 'package:rumil_tokens/rumil_tokens.dart' show Spanned, Token;

import 'package:doxa/doxa.dart';
import 'syntax.dart';
import 'tokenize.dart' show tokenizeDoxaSpans;

export 'syntax.dart'
    show
        DoxaToken,
        DoxaSyntax,
        DoxaGreen,
        DoxaRed,
        reparsableKinds,
        isSimpleToken,
        isErrorToken,
        tokenKind,
        tokenToGreen,
        tokenizeAsGreens;

// ---------------------------------------------------------------------------
// Result type
// ---------------------------------------------------------------------------

/// The result of a tree-producing parse.
final class ParseTreeResult {
  /// The SExpr/SDecl abstract syntax tree.
  final SProgram ast;

  /// The lossless GreenNode concrete syntax tree.
  final DoxaGreen tree;

  /// Creates a parse tree result.
  const ParseTreeResult(this.ast, this.tree);
}

// ---------------------------------------------------------------------------
// Top-level entry points
// ---------------------------------------------------------------------------

/// Parse [source] into both an AST and a GreenNode CST.
///
/// A malformed declaration yields a [Partial]: the AST holds the declarations
/// that parsed around it, and the tree holds those declaration nodes plus an
/// unexpected-region node for the tokens the AST does not cover.
Result<ParseError, ParseTreeResult> parseProgramTree(String source) {
  final r = parseProgram(source);
  if (r case Success<ParseError, SProgram>(:final value)) {
    return Success(ParseTreeResult(value, _buildTree(source, value)), 0);
  }
  if (r case Partial<ParseError, SProgram>(
    :final value,
    :final errorThunk,
    :final consumed,
  )) {
    return Partial(
      ParseTreeResult(value, _buildTree(source, value)),
      errorThunk,
      consumed,
    );
  }
  final fallback = GreenTree<DoxaToken, DoxaSyntax>(
    DoxaSyntax.sourceFile,
    tokenizeAsGreens(source),
  );
  return Partial(
    ParseTreeResult(const SProgram([]), fallback),
    () => r.errors,
    0,
  );
}

/// Parse a single expression into both an AST and a GreenNode CST.
Result<ParseError, ParseTreeResult> parseExprTree(String source) {
  final r = parseExpr(source);
  if (r case Success<ParseError, SExpr>(:final value)) {
    final program = SProgram([
      SDecl(SValKind('\$expr', null, value), DoxaSpan(0, source.length)),
    ]);
    return Success(ParseTreeResult(program, _buildTree(source, program)), 0);
  }
  return Partial(
    ParseTreeResult(
      const SProgram([]),
      GreenTree(DoxaSyntax.sourceFile, tokenizeAsGreens(source)),
    ),
    () => const [],
    0,
  );
}

// ---------------------------------------------------------------------------
// Tree building: tokenizer + AST spans
// ---------------------------------------------------------------------------

/// Build a [DoxaGreen] tree from [source] by grouping tokenization spans
/// according to the AST's declaration structure.
///
/// Tokens outside every declaration span are emitted in order. A run that
/// carries more than whitespace and comments is a recovery gap: the AST does
/// not cover it, so it is wrapped in [GreenUnexpected]. This keeps the tree
/// lossless and position-indexable while marking the text the parser could not
/// turn into a declaration.
DoxaGreen _buildTree(String source, SProgram program) {
  final tokens = tokenizeDoxaSpans(source);
  if (source.isEmpty) {
    return GreenTree<DoxaToken, DoxaSyntax>(DoxaSyntax.sourceFile, []);
  }

  final declNodes = <DoxaGreen>[];
  var ti = 0;

  for (final decl in program.decls) {
    ti = _emitGap(tokens, ti, decl.span.start, declNodes);
    final (node, nextTi) = _buildDeclNode(tokens, ti, decl);
    declNodes.add(node);
    ti = nextTi;
  }

  final trailing = <DoxaGreen>[];
  while (ti < tokens.length) {
    trailing.add(tokenToGreen(tokens[ti]));
    ti++;
  }
  _appendGap(trailing, declNodes);

  return GreenTree<DoxaToken, DoxaSyntax>(DoxaSyntax.sourceFile, declNodes);
}

/// Emit the tokens that end at or before [start] as a gap, and return the
/// index of the first token at or after [start].
int _emitGap(
  List<Spanned<Token>> tokens,
  int ti,
  int start,
  List<DoxaGreen> out,
) {
  final gap = <DoxaGreen>[];
  while (ti < tokens.length && tokens[ti].end <= start) {
    gap.add(tokenToGreen(tokens[ti]));
    ti++;
  }
  _appendGap(gap, out);
  return ti;
}

/// Append [gap] to [out], wrapping it when it contains non-trivia tokens.
///
/// Whitespace and comment runs keep their flat token form so a valid file's
/// tree is unchanged.
void _appendGap(List<DoxaGreen> gap, List<DoxaGreen> out) {
  if (gap.isEmpty) return;
  if (gap.any((node) => !_isTrivia(node))) {
    out.add(GreenUnexpected<DoxaToken, DoxaSyntax>(List.unmodifiable(gap)));
  } else {
    out.addAll(gap);
  }
}

/// Whether [node] is whitespace or a comment.
bool _isTrivia(DoxaGreen node) =>
    node is GreenToken<DoxaToken, DoxaSyntax> &&
    (node.kind == DoxaToken.whitespace || node.kind == DoxaToken.comment);

(DoxaGreen, int) _buildDeclNode(
  List<Spanned<Token>> tokens,
  int ti,
  SDecl decl,
) {
  final syn = switch (decl.kind) {
    SImportKind _ => DoxaSyntax.importDecl,
    SValKind _ => DoxaSyntax.valDecl,
    STypeAliasKind _ => DoxaSyntax.typeDecl,
    SFunKind _ => DoxaSyntax.funDecl,
    SFunBlockKind _ => DoxaSyntax.funDecl,
    SDataKind _ => DoxaSyntax.dataDecl,
    SDataBlockKind _ => DoxaSyntax.dataDecl,
    STypeclassKind _ => DoxaSyntax.typeclassDecl,
    SImplKind _ => DoxaSyntax.implDecl,
  };

  final children = <DoxaGreen>[];
  final end = decl.span.end;

  if (end < 0) {
    while (ti < tokens.length) {
      children.add(tokenToGreen(tokens[ti]));
      ti++;
    }
    return (GreenTree(syn, children), ti);
  }

  while (ti < tokens.length && tokens[ti].end <= end) {
    children.add(tokenToGreen(tokens[ti]));
    ti++;
  }

  return (GreenTree(syn, children), ti);
}
