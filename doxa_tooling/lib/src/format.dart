/// Canonical code formatter for Doxa source files.
library;

import 'package:doxa/doxa.dart';
import 'package:rumil/rumil.dart';

/// Format a Doxa source string to canonical style.
String formatSource(String source, {int lineWidth = 100}) {
  if (lineWidth < 20) {
    throw ArgumentError.value(lineWidth, 'lineWidth', 'must be at least 20');
  }
  final f = _Formatter(source, lineWidth);
  return f.format();
}

/// Check whether [source] is already formatted.
bool isFormatted(String source) => formatSource(source) == source;

// ---------------------------------------------------------------------------
// Simple pretty-printer document type (Wadler-style)
// ---------------------------------------------------------------------------

/// Tag for [_Doc] variants.
enum _DocKind { nil, text, line, hardLine, nest, group, cat }

/// A document that can be rendered flat or with line breaks.
class _Doc {
  final _DocKind kind;
  final String? text;
  final int? nest;
  final _Doc? a, b;

  const _Doc._(this.kind, {this.text, this.nest, this.a, this.b});

  static const _Doc nil = _Doc._(_DocKind.nil);
  static _Doc txt(String s) => _Doc._(_DocKind.text, text: s);
  static const _Doc line = _Doc._(_DocKind.line);
  static const _Doc hardLine = _Doc._(_DocKind.hardLine);
  static _Doc nst(int n, _Doc d) => _Doc._(_DocKind.nest, nest: n, a: d);
  static _Doc grp(_Doc d) => _Doc._(_DocKind.group, a: d);
  static _Doc cat(_Doc a, _Doc b) => _Doc._(_DocKind.cat, a: a, b: b);

  /// Chain multiple docs.
  static _Doc catAll(List<_Doc> docs) {
    if (docs.isEmpty) return _Doc.nil;
    var result = docs[0];
    for (var i = 1; i < docs.length; i++) {
      result = _Doc.cat(result, docs[i]);
    }
    return result;
  }

  static _Doc get space => _Doc.txt(' ');
}

// ---------------------------------------------------------------------------
// Rendering: Wadler-style with width tracking
// ---------------------------------------------------------------------------

/// Width of [doc] in flat mode (lines count as 1 char for space).
int _docFlatWidth(_Doc doc) {
  switch (doc.kind) {
    case _DocKind.nil:
      return 0;
    case _DocKind.text:
      return doc.text!.length;
    case _DocKind.line:
      return 1; // space in flat mode
    case _DocKind.hardLine:
      return 1000000;
    case _DocKind.nest:
      return _docFlatWidth(doc.a!);
    case _DocKind.group:
      return _docFlatWidth(doc.a!); // always check flat first
    case _DocKind.cat:
      return _docFlatWidth(doc.a!) + _docFlatWidth(doc.b!);
  }
}

void _renderDocInner(
  _Doc doc,
  StringBuffer buf,
  int col,
  int indent,
  bool flat,
  int lineWidth,
) {
  switch (doc.kind) {
    case _DocKind.nil:
      return;
    case _DocKind.text:
      buf.write(doc.text);
    case _DocKind.line:
      if (flat) {
        buf.write(' ');
      } else {
        buf.write('\n');
        buf.write(' ' * indent);
      }
    case _DocKind.hardLine:
      buf.write('\n');
      buf.write(' ' * indent);
    case _DocKind.nest:
      _renderDocInner(doc.a!, buf, col, indent + doc.nest!, flat, lineWidth);
    case _DocKind.group:
      final flatWidth = _docFlatWidth(doc.a!);
      if (col + flatWidth <= lineWidth) {
        _renderDocInner(doc.a!, buf, col, indent, true, lineWidth);
      } else {
        _renderDocInner(doc.a!, buf, col, indent, false, lineWidth);
      }
    case _DocKind.cat:
      final before = buf.length;
      _renderDocInner(doc.a!, buf, col, indent, flat, lineWidth);
      final rendered = buf.toString().substring(before);
      final lastNl = rendered.lastIndexOf('\n');
      final nextCol =
          lastNl < 0 ? col + rendered.length : rendered.length - lastNl - 1;
      _renderDocInner(doc.b!, buf, nextCol, indent, flat, lineWidth);
  }
}

// ---------------------------------------------------------------------------
// Formatter
// ---------------------------------------------------------------------------

class _Formatter {
  final String source;
  final int lineWidth;
  final StringBuffer _buf = StringBuffer();
  int _indent = 0;
  bool _atLineStart = true;

  static const int _indentSize = 2;

  // Comment tracking
  final List<_CommentInfo> _comments = [];
  int _commentIx = 0;

  _Formatter(this.source, this.lineWidth);

  String format() {
    _extractComments();
    _buf.clear();
    _indent = 0;
    _atLineStart = true;
    _currentCol = 0;
    _commentIx = 0;

    final result = parseProgram(source);

    final program = switch (result) {
      Success<ParseError, SProgram>(:final value) => value,
      Partial<ParseError, SProgram>() || Failure<ParseError, SProgram>() =>
        throw const FormatException('Cannot format source with parse errors'),
    };

    _visitProgram(program);
    _emitCommentsBefore(source.length);

    var out = _buf.toString();
    // Newlines are indented eagerly while rendering, so remove indentation
    // from lines that ultimately contain no content.
    out = out.replaceAll(RegExp(r'[ \t]+\n'), '\n');
    // Collapse 3+ consecutive `\n` into 2 (at most 1 blank line).
    out = out.replaceAll(RegExp(r'\n{3,}'), '\n\n');
    // Strip leading blank lines (but not leading whitespace/comments).
    out = out.replaceFirst(RegExp(r'^(\n)+'), '');
    // Ensure exactly one trailing newline.
    out = '${out.trimRight()}\n';
    return out;
  }

  // -------------------------------------------------------------------------
  // Doc helpers
  // -------------------------------------------------------------------------

  /// Render a Doc to the output buffer, tracking position for width checks.
  void _writeDoc(_Doc doc) {
    final rendered = _renderDocAt(doc, _currentCol);
    _buf.write(rendered);
    // Update column tracking based on last line in rendered output.
    final lastNl = rendered.lastIndexOf('\n');
    _atLineStart = rendered.endsWith('\n');
    _currentCol =
        lastNl >= 0
            ? rendered.length - lastNl - 1
            : _currentCol + rendered.length;
  }

  /// Current column on the output line (0-based).  Updated by [_writeDoc].
  int _currentCol = 0;

  /// Render [doc] assuming the current column is [startCol].
  String _renderDocAt(_Doc doc, int startCol) {
    final buf = StringBuffer();
    _renderDocInner(
      doc,
      buf,
      startCol,
      _indent * _indentSize,
      false,
      lineWidth,
    );
    return buf.toString();
  }

  // -------------------------------------------------------------------------
  // Comment extraction
  // -------------------------------------------------------------------------

  /// Scan [source] for comments while skipping quoted strings and nested blocks.
  void _extractComments() {
    _comments.clear();
    var i = 0;
    final len = source.length;
    while (i < len) {
      if (source[i] == '"') {
        i++;
        while (i < len && source[i] != '"') {
          if (source[i] == r'\' && i + 1 < len) {
            i += 2;
          } else {
            i++;
          }
        }
        if (i < len) i++;
        continue;
      }
      if (source[i] == '/' && i + 1 < len) {
        if (source[i + 1] == '/') {
          // Line comment: scan to end of line.
          final start = i;
          i += 2;
          while (i < len && source[i] != '\n') {
            i++;
          }
          _comments.add(_CommentInfo(start, i, source.substring(start, i)));
          continue;
        } else if (source[i + 1] == '*') {
          final start = i;
          i += 2;
          var depth = 1;
          while (i + 1 < len && depth > 0) {
            if (source[i] == '/' && source[i + 1] == '*') {
              depth++;
              i += 2;
            } else if (source[i] == '*' && source[i + 1] == '/') {
              depth--;
              i += 2;
            } else {
              i++;
            }
          }
          _comments.add(_CommentInfo(start, i, source.substring(start, i)));
          continue;
        }
      }
      i++;
    }
  }

  void _emitCommentsBefore(int offset) {
    while (_commentIx < _comments.length) {
      final c = _comments[_commentIx];
      if (c.start >= offset) break;

      if (!_atLineStart) _newline();
      _write(c.text);
      _newline();
      _commentIx++;
    }
  }

  void _emitRemainingComments() {
    _emitCommentsBefore(source.length);
  }

  _Doc _takeCommentsBeforeDoc(int offset) {
    final docs = <_Doc>[];
    while (_commentIx < _comments.length) {
      final comment = _comments[_commentIx];
      if (comment.start >= offset) break;
      docs.add(_Doc.txt(comment.text));
      docs.add(_Doc.hardLine);
      _commentIx++;
    }
    return _Doc.catAll(docs);
  }

  // -------------------------------------------------------------------------
  // Output helpers
  // -------------------------------------------------------------------------

  void _write(String text) {
    _buf.write(text);
    _atLineStart = false;
    _currentCol += text.length;
  }

  void _newline() {
    _buf.write('\n');
    _atLineStart = true;
    _currentCol = 0;
    _writeIndent();
  }

  void _writeIndent() {
    if (_atLineStart && _indent > 0) {
      final spaces = ' ' * (_indent * _indentSize);
      _buf.write(spaces);
      _currentCol += spaces.length;
    }
  }

  void _indentBy(int delta) {
    _indent += delta;
  }

  void _space() {
    if (!_atLineStart) {
      _buf.write(' ');
      _currentCol += 1;
    }
  }

  // -------------------------------------------------------------------------
  // Program
  // -------------------------------------------------------------------------

  void _visitProgram(SProgram program) {
    final decls = program.decls.toList();

    var first = true;
    for (final d in decls) {
      _emitCommentsBefore(d.span.start);
      if (first) {
        first = false;
      } else {
        _newline();
        _newline();
      }
      _visitDecl(d);
    }
    _emitRemainingComments();
  }

  // -------------------------------------------------------------------------
  // Declarations
  // -------------------------------------------------------------------------

  void _visitDecl(SDecl decl) {
    switch (decl.kind) {
      case SImportKind():
        _visitImportDecl(decl.kind as SImportKind);
      case SValKind():
        _visitValDecl(decl.kind as SValKind);
      case STypeAliasKind():
        _visitTypeAlias(decl.kind as STypeAliasKind);
      case SDataKind():
        _visitData(decl.kind as SDataKind);
      case SDataBlockKind():
        _visitDataBlock(decl.kind as SDataBlockKind);
      case SFunKind():
        _visitFun(decl.kind as SFunKind);
      case SFunBlockKind():
        _visitFunBlock(decl.kind as SFunBlockKind);
      case STypeclassKind():
        _visitTypeclass(decl.kind as STypeclassKind);
      case SImplKind():
        _visitImpl(decl.kind as SImplKind);
    }
  }

  void _visitImportDecl(SImportKind k) {
    _write('import "${k.path}"');
    if (k.importedNames.isNotEmpty) {
      _write(' { ${k.importedNames.join(', ')} }');
    }
    if (k.alias != null) {
      _write(' as ${k.alias}');
    }
  }

  void _writeLevelParams(List<String> params) {
    if (params.isEmpty) return;
    _write('.{${params.join(', ')}}');
  }

  String _levelAtom(SLevel level) => switch (level) {
    SLevelConst() || SLevelVar() => _formatLevel(level),
    _ => '(${_formatLevel(level)})',
  };

  String _formatLevel(SLevel level) => switch (level) {
    SLevelConst(:final value) => '$value',
    SLevelVar(:final name) => name,
    SLevelSucc(:final of) => 'succ ${_levelAtom(of)}',
    SLevelMax(:final lhs, :final rhs) =>
      'max ${_levelAtom(lhs)} ${_levelAtom(rhs)}',
    SLevelImax(:final lhs, :final rhs) =>
      'imax ${_levelAtom(lhs)} ${_levelAtom(rhs)}',
  };

  void _visitValDecl(SValKind k) {
    if (!k.isOpaque && k.type != null && k.body.kind is SByKind) {
      _write('theorem ${k.name}');
      _writeLevelParams(k.levelParams);
      _write(': ');
      _writeDoc(_visit(k.type!));
      _write(' := ');
      _writeDoc(_visit(k.body));
      return;
    }
    if (k.isOpaque) {
      _write('opaque ');
    }
    _write('val ${k.name}');
    _writeLevelParams(k.levelParams);
    if (k.type != null) {
      _write(': ');
      _writeDoc(_visit(k.type!));
    }
    _writeAssignment(k.body);
  }

  void _visitTypeAlias(STypeAliasKind k) {
    _write('type ${k.name}');
    _writeLevelParams(k.levelParams);
    _writeAssignment(k.body, sep: '=');
  }

  void _writeAssignment(SExpr body, {String sep = ':='}) {
    if (body.kind is SMatchKind ||
        body.kind is SLetKind ||
        body.kind is SByKind) {
      _space();
      _write('$sep ');
      _writeDoc(_visit(body));
      return;
    }
    _space();
    _write(sep);
    _writeDoc(
      _Doc.grp(_Doc.nst(_indentSize, _Doc.catAll([_Doc.line, _visit(body)]))),
    );
  }

  void _visitData(SDataKind k) {
    _write('data ${k.name}');
    _writeLevelParams(k.levelParams);
    _visitTypeParamList(k.typeParams);
    _write(': ');
    _writeDoc(_visit(k.signature));
    _space();
    _write('{');
    _indentBy(1);
    _newline();
    final entries = k.productFields ?? k.ctors;
    for (var i = 0; i < entries.length; i++) {
      final ctor = entries[i];
      _emitCommentsBefore(ctor.span.start);
      _write('${ctor.name}: ');
      _writeDoc(_visit(ctor.type));
      _write(';');
      if (i < entries.length - 1) _newline();
    }
    if (k.bodyEnd case final endOffset?) {
      _emitCommentsBefore(endOffset);
    }
    _indentBy(-1);
    _newline();
    _write('}');
  }

  void _visitDataBlock(SDataBlockKind k) {
    for (var i = 0; i < k.members.length; i++) {
      if (i > 0) {
        _space();
        _write('and data ');
      } else {
        _write('data ');
      }
      _visitDataBody(k.members[i].data);
    }
  }

  void _visitDataBody(SDataKind k) {
    _write(k.name);
    _writeLevelParams(k.levelParams);
    _visitTypeParamList(k.typeParams);
    _write(': ');
    _writeDoc(_visit(k.signature));
    _space();
    _write('{');
    _indentBy(1);
    _newline();
    final entries = k.productFields ?? k.ctors;
    for (var i = 0; i < entries.length; i++) {
      final ctor = entries[i];
      _emitCommentsBefore(ctor.span.start);
      _write('${ctor.name}: ');
      _writeDoc(_visit(ctor.type));
      _write(';');
      if (i < entries.length - 1) _newline();
    }
    if (k.bodyEnd case final endOffset?) {
      _emitCommentsBefore(endOffset);
    }
    _indentBy(-1);
    _newline();
    _write('}');
  }

  void _visitFun(SFunKind k, {bool withKeyword = true}) {
    if (k.isOpaque && withKeyword) {
      _write('opaque ');
    }
    if (withKeyword) _write('fun ');
    _write(k.name);
    _writeLevelParams(k.levelParams);
    _visitFunTypeParams(k.typeParams);
    _write('(');
    for (var i = 0; i < k.params.length; i++) {
      if (i > 0) _write(', ');
      final pname = k.params[i].$1;
      final ptype = k.params[i].$2;
      _write('$pname: ');
      _writeDoc(_visit(ptype));
    }
    _write(')');
    _write(': ');

    _writeDoc(_visit(k.returnType));

    if (k.structAnn != null) {
      _space();
      _write('{struct ${k.structAnn}}');
    }

    final tby = k.decreases;
    if (tby != null) {
      _space();
      _write('decreases (');
      for (var i = 0; i < tby.length; i++) {
        if (i > 0) _write(', ');
        _writeDoc(_visit(tby[i]));
      }
      _write(')');
    }

    final usingPairs = k.usingPairs;
    if (usingPairs != null) {
      _space();
      _write('using ');
      for (var i = 0; i < usingPairs.length; i++) {
        if (i > 0) _write(', ');
        final pair = usingPairs[i];
        _write('(');
        _writeDoc(_visit(pair.relation));
        _write(', ');
        _writeDoc(_visit(pair.proof));
        _write(')');
      }
    }

    final dby = k.decreasingBy;
    if (dby != null) {
      _space();
      final byKind = dby.kind is SByKind ? dby.kind as SByKind : null;
      const emptySteps = <List<STacticStep>>[];
      _writeDoc(
        _visitBy(
          byKind?.steps ?? emptySteps,
          keyword: 'decreasing_by',
          armLabels: byKind?.armLabels,
        ),
      );
    }

    if (k.body.kind is SLetKind) {
      _space();
      _write('{');
      _indentBy(1);
      _newline();
      _visitSLetChain(k.body);
      _indentBy(-1);
      _newline();
      _write('}');
    } else {
      _writeAssignment(k.body);
    }
  }

  void _visitSLetChain(SExpr expr) {
    var cur = expr;
    while (cur.kind is SLetKind) {
      final let = cur.kind as SLetKind;
      _emitCommentsBefore(let.paramSpan.start);
      if (let.isRec) {
        _write('val rec ${let.param}');
        final params = _extractLambdaParams(let.bound);
        for (final p in params) {
          final n = p.$1;
          final t = p.$2;
          _write('($n: ');
          _writeDoc(_visit(t));
          _write(')');
        }
        _write(': ');
        _writeDoc(_visit(_extractPiReturnType(let.domain!)));
        _space();
        _write(':= ');
        _writeDoc(_visit(_innermostLambdaBody(let.bound)));
      } else {
        _write('val ${let.param}');
        if (let.domain != null) {
          _write(': ');
          _writeDoc(_visit(let.domain!));
        }
        _space();
        _write(':= ');
        _writeDoc(_visit(let.bound));
      }
      _write(';');
      _newline();
      cur = let.body;
    }
    _emitCommentsBefore(cur.span.start);
    _writeDoc(_visit(cur));
  }

  List<(String, SExpr)> _extractLambdaParams(SExpr expr) {
    final params = <(String, SExpr)>[];
    var cur = expr;
    while (cur.kind is SLamKind) {
      final lam = cur.kind as SLamKind;
      if (lam.domain != null) {
        params.add((lam.param, lam.domain!));
      }
      cur = lam.body;
    }
    return params;
  }

  SExpr _extractPiReturnType(SExpr expr) {
    var cur = expr;
    while (cur.kind is SPiKind) {
      cur = (cur.kind as SPiKind).codomain;
    }
    return cur;
  }

  SExpr _innermostLambdaBody(SExpr expr) {
    var cur = expr;
    while (cur.kind is SLamKind) {
      cur = (cur.kind as SLamKind).body;
    }
    return cur;
  }

  void _visitFunBlock(SFunBlockKind k) {
    for (var i = 0; i < k.members.length; i++) {
      if (i > 0) {
        _space();
        _write('and ');
      }
      _visitFun(k.members[i].fun, withKeyword: i == 0);
    }
  }

  void _visitTypeclass(STypeclassKind k) {
    _write('typeclass ${k.name}');
    _writeLevelParams(k.levelParams);
    _visitTypeParamList(k.typeParams);
    final superclasses = k.superclasses;
    if (superclasses.isNotEmpty) {
      _write(': ');
      for (var i = 0; i < superclasses.length; i++) {
        if (i > 0) _write(' & ');
        _writeDoc(_visit(superclasses[i]));
      }
    }
    _space();
    _write('{');
    _indentBy(1);
    _newline();
    for (var i = 0; i < k.methods.length; i++) {
      _visitClassMethod(k.methods[i]);
      _write(';');
      if (i < k.methods.length - 1) _newline();
    }
    _indentBy(-1);
    _newline();
    _write('}');
  }

  void _visitClassMethod(SClassMethod m) {
    _write('fun ${m.name}');
    _writeLevelParams(m.levelParams);
    final (params, retType) = _decomposeMethodType(m.type!);
    _write('(');
    for (var i = 0; i < params.length; i++) {
      if (i > 0) _write(', ');
      final n = params[i].$1;
      final t = params[i].$2;
      _write('$n: ');
      _writeDoc(_visit(t));
    }
    _write('): ');
    _writeDoc(_visit(retType));
    if (m.defaultBody != null) {
      _space();
      _write(':= ');
      _writeDoc(_visit(m.defaultBody!));
    }
  }

  (List<(String, SExpr)>, SExpr) _decomposeMethodType(SExpr expr) {
    final params = <(String, SExpr)>[];
    var cur = expr;
    while (cur.kind is SPiKind) {
      final pi = cur.kind as SPiKind;
      if (pi.param != null && pi.icit == Icit.explicit) {
        params.add((pi.param!, pi.domain));
        cur = pi.codomain;
        continue;
      }
      break;
    }
    return (params, cur);
  }

  void _visitImpl(SImplKind k) {
    _write('impl');
    _writeLevelParams(k.levelParams);
    _write(' ');
    _visitFunTypeParams(k.typeParams);
    if (k.typeParams.isNotEmpty) _space();
    final (head, args) = _unwindApp(k.typeclassRef);
    if (head.kind is SIdentKind && args.isNotEmpty) {
      _writeDoc(_visit(head));
      _write('[');
      for (var i = 0; i < args.length; i++) {
        if (i > 0) _write(', ');
        _writeDoc(_visit(args[i]));
      }
      _write(']');
    } else {
      _writeDoc(_visit(k.typeclassRef));
    }
    _space();
    _write('{');
    _indentBy(1);
    _newline();
    for (var i = 0; i < k.members.length; i++) {
      _visitFun(k.members[i]);
      _write(';');
      if (i < k.members.length - 1) _newline();
    }
    _indentBy(-1);
    _newline();
    _write('}');
  }

  // -------------------------------------------------------------------------
  // Expression formatting (returns Doc)
  // -------------------------------------------------------------------------

  _Doc _visit(SExpr expr) => switch (expr.kind) {
    SIdentKind(:final name) => _Doc.txt(name),
    SLevelAppKind(:final target, :final levels) => _Doc.catAll([
      _visit(target),
      _Doc.txt('.{${levels.map(_formatLevel).join(', ')}}'),
    ]),
    STypeKind(:final level, :final levelExpr) =>
      levelExpr != null
          ? _Doc.txt(
            levelExpr is SLevelConst
                ? 'Type ${(levelExpr).value}'
                : 'Type (${_formatLevel(levelExpr)})',
          )
          : (level == null ? _Doc.txt('Type') : _Doc.txt('Type $level')),
    SPropKind() => _Doc.txt('Prop'),
    SSPropKind() => _Doc.txt('SProp'),
    SAppKind() => _visitAppExpr(expr),
    SEqKind(:final lhs, :final rhs) => _visitEq(lhs, rhs),
    SAppendKind(:final lhs, :final rhs) => _visitAppend(lhs, rhs),
    SLamKind(:final param, :final domain, :final body, :final icit) =>
      _visitLam(param, domain, body, isImplicit: icit == Icit.implicit),
    SPiKind(:final param, :final domain, :final codomain, :final icit) =>
      _visitPi(param, domain, codomain, isImplicit: icit == Icit.implicit),
    SMatchKind(:final scrutinee, :final motive, :final cases) => _visitMatch(
      scrutinee,
      motive,
      cases,
    ),
    SLetKind(
      :final param,
      :final domain,
      :final bound,
      :final body,
      :final isRec,
      :final paramSpan,
    ) =>
      _visitBlock(
        param,
        domain,
        bound,
        body,
        isRec,
        paramSpan.start,
        expr.span.end,
      ),
    SDotKind(:final qualifier, :final name) => _Doc.cat(
      _visit(qualifier),
      _Doc.txt('.$name'),
    ),
    SQuotKind(:final carrier, :final relation) => _Doc.catAll([
      _Doc.txt('Quot('),
      _visit(carrier),
      _Doc.txt(', '),
      _visit(relation),
      _Doc.txt(')'),
    ]),
    SQuotMkKind(:final arg) => _Doc.catAll([_Doc.txt('mk '), _visit(arg)]),
    SQuotLiftKind(:final fn, :final proof) => _Doc.catAll([
      _Doc.txt('lift('),
      _visit(fn),
      _Doc.txt(', '),
      _visit(proof),
      _Doc.txt(')'),
    ]),
    SQuotSoundKind(:final proof) => _Doc.catAll([
      _Doc.txt('Quot.sound '),
      _visit(proof),
    ]),
    SQuotIndKind(:final proof) => _Doc.catAll([
      _Doc.txt('Quot.ind '),
      _visit(proof),
    ]),
    SIntersectionKind(:final constraints) => _Doc.catAll([
      for (var i = 0; i < constraints.length; i++) ...[
        if (i > 0) _Doc.txt(' & '),
        _visit(constraints[i]),
      ],
    ]),
    SCalcHoleKind() => _Doc.txt('_'),
    SByKind(:final steps) => _visitBy(steps),
    SCalcKind(:final steps) => _visitCalc(steps),
  };

  /// Application, printed in the infix spelling when it is one.
  ///
  /// A parsed `a + b` and a hand-written `plus a b` are the same tree, so the
  /// printer always chooses the infix form for the four operators at exactly
  /// two arguments. Re-parsing that form rebuilds the same application, so the
  /// choice is stable. An operator applied to more than two arguments keeps
  /// the third onward in juxtaposition, with the infix result parenthesized:
  /// `plus a b c` prints as `(a + b) c`.
  _Doc _visitAppExpr(SExpr expr) {
    final (head, args) = _unwindApp(expr);
    final infix = _infixAtHead(head);
    if (infix != null && args.length >= 2) {
      final infixDoc = _visitInfix(infix, args[0], args[1]);
      if (args.length == 2) return infixDoc;
      return _Doc.catAll([
        _Doc.txt('('),
        infixDoc,
        _Doc.txt(')'),
        for (final arg in args.skip(2)) ...[_Doc.space, _visitAppArgument(arg)],
      ]);
    }
    final fnDoc = _visit(head);
    final wrappedFn =
        _needsAppFunctionParens(head)
            ? _Doc.catAll([_Doc.txt('('), fnDoc, _Doc.txt(')')])
            : fnDoc;
    return _Doc.grp(
      _Doc.catAll([
        wrappedFn,
        for (final appArg in args) ...[
          _Doc.nst(
            _indentSize,
            _Doc.catAll([_Doc.line, _visitAppArgument(appArg)]),
          ),
        ],
      ]),
    );
  }

  _Doc _visitAppArgument(SExpr arg) =>
      _needsAppArgumentParens(arg)
          ? _Doc.catAll([_Doc.txt('('), _visit(arg), _Doc.txt(')')])
          : _visit(arg);

  /// The operator [head] names, or null if it names none of the four.
  static final Map<String, ({String symbol, int bindingPower, bool associates})>
  _infixByName = {
    for (final op in doxaInfixOperators)
      op.name: (
        symbol: op.symbol,
        bindingPower: op.bindingPower,
        associates: op.associates,
      ),
  };

  ({String symbol, int bindingPower, bool associates})? _infixAtHead(
    SExpr head,
  ) =>
      head.kind is SIdentKind
          ? _infixByName[(head.kind as SIdentKind).name]
          : null;

  /// The operator [expr] applies to exactly two arguments, if any.
  ({String symbol, int bindingPower, bool associates})? _infixShape(
    SExpr expr,
  ) {
    if (expr.kind is! SAppKind) return null;
    final fn = (expr.kind as SAppKind).fn;
    return fn.kind is SAppKind ? _infixAtHead((fn.kind as SAppKind).fn) : null;
  }

  /// Print `lhs ++ rhs` for an [SAppendKind], right-associative.
  _Doc _visitAppend(SExpr lhs, SExpr rhs) {
    _Doc operand(SExpr expr, {required bool left}) {
      final precedence = _topPrecedence(expr);
      final needsParens =
          left
              ? precedence <= _appendPrecedence
              : precedence < _appendPrecedence;
      return needsParens
          ? _Doc.catAll([_Doc.txt('('), _visit(expr), _Doc.txt(')')])
          : _visit(expr);
    }

    return _Doc.catAll([
      operand(lhs, left: true),
      _Doc.txt(' ++ '),
      operand(rhs, left: false),
    ]);
  }

  /// Print `lhs = rhs` for an [SEqKind].
  ///
  /// Equality is non-associative, so an operand that is itself an equality is
  /// parenthesized on either side.
  _Doc _visitEq(SExpr lhs, SExpr rhs) => _visitInfix(
    (symbol: '=', bindingPower: _eqPrecedence, associates: false),
    lhs,
    rhs,
  );

  /// Print `lhs op rhs` at [op]'s precedence.
  _Doc _visitInfix(
    ({String symbol, int bindingPower, bool associates}) op,
    SExpr lhs,
    SExpr rhs,
  ) => _Doc.catAll([
    _visitInfixOperand(op, lhs, left: true),
    _Doc.txt(' ${op.symbol} '),
    _visitInfixOperand(op, rhs, left: false),
  ]);

  /// Print an infix operand, parenthesized only where precedence requires it.
  ///
  /// Left-associative operators need parentheses on an operand of equal power
  /// only on the right (`a + (b + c)`); non-associative operators need them on
  /// either side, because the level cannot chain at all.
  _Doc _visitInfixOperand(
    ({String symbol, int bindingPower, bool associates}) op,
    SExpr operand, {
    required bool left,
  }) {
    final precedence = _topPrecedence(operand);
    final needsParens =
        op.associates
            ? precedence < op.bindingPower ||
                (!left && precedence == op.bindingPower)
            : precedence <= op.bindingPower;
    return needsParens
        ? _Doc.catAll([_Doc.txt('('), _visit(operand), _Doc.txt(')')])
        : _visit(operand);
  }

  /// Binding power of [expr]'s outermost operator.
  ///
  /// Application has no operator in the surface but binds tighter than every
  /// infix operator, so it reports the application power. The forms that
  /// swallow the rest of the expression (lambdas, Pi types, blocks, matches,
  /// tactic blocks, calc chains, quotients, intersections) report 0: as an
  /// infix operand they need parentheses.
  int _topPrecedence(SExpr expr) => switch (expr.kind) {
    SAppKind() => _infixShape(expr)?.bindingPower ?? _appPrecedence,
    SEqKind() => _eqPrecedence,
    SAppendKind() => _appendPrecedence,
    SLamKind() ||
    SPiKind() ||
    SLetKind() ||
    SMatchKind() ||
    SByKind() ||
    SCalcKind() ||
    SQuotKind() ||
    SQuotMkKind() ||
    SQuotLiftKind() ||
    SQuotSoundKind() ||
    SIntersectionKind() => 0,
    _ => _appPrecedence,
  };

  /// Binding power of application, above every declared operator.
  static const int _appPrecedence = 100;

  /// Binding power of equality. It sits below the comparisons (10) and above
  /// the arrow, which has no operator precedence here.
  static const int _eqPrecedence = 5;

  /// Binding power of append. It sits below `+` (20) and above the
  /// comparisons (10). The operator is right-associative.
  static const int _appendPrecedence = 15;

  bool _needsAppFunctionParens(SExpr expr) => switch (expr.kind) {
    SLamKind() ||
    SPiKind() ||
    SLetKind() ||
    SMatchKind() ||
    SByKind() ||
    SQuotKind() ||
    SQuotMkKind() ||
    SQuotLiftKind() ||
    SQuotSoundKind() ||
    SCalcKind() ||
    SEqKind() ||
    SAppendKind() => true,
    _ => false,
  };

  bool _needsAppArgumentParens(SExpr expr) => switch (expr.kind) {
    SAppKind() ||
    SLamKind() ||
    SPiKind() ||
    SLetKind() ||
    SMatchKind() ||
    SByKind() ||
    SQuotKind() ||
    SQuotMkKind() ||
    SQuotLiftKind() ||
    SQuotSoundKind() ||
    SCalcKind() ||
    SEqKind() ||
    SAppendKind() => true,
    _ => false,
  };

  (SExpr, List<SExpr>) _unwindApp(SExpr expr) {
    final args = <SExpr>[];
    var head = expr;
    while (head.kind is SAppKind) {
      final app = head.kind as SAppKind;
      args.add(app.arg);
      head = app.fn;
    }
    return (head, args.reversed.toList());
  }

  _Doc _visitLam(
    String param,
    SExpr? domain,
    SExpr body, {
    bool isImplicit = false,
  }) {
    final parts = <_Doc>[];
    if (isImplicit) {
      parts.add(_Doc.txt('{$param'));
      if (domain != null) {
        parts.add(_Doc.txt(': '));
        parts.add(_visit(domain));
      }
      parts.add(_Doc.txt('} => '));
    } else {
      parts.add(_Doc.txt('($param'));
      if (domain != null) {
        parts.add(_Doc.txt(': '));
        parts.add(_visit(domain));
        parts.add(_Doc.txt(') => '));
      } else {
        parts.add(_Doc.txt(') -> '));
      }
    }
    parts.add(_visit(body));
    return _Doc.catAll(parts);
  }

  _Doc _visitPi(
    String? param,
    SExpr domain,
    SExpr codomain, {
    bool isImplicit = false,
  }) {
    if (param == null) {
      // Non-dependent arrow
      final domainDoc = _visit(domain);
      final domainWrapped =
          _needsPiDomainParens(domain)
              ? _Doc.catAll([_Doc.txt('('), domainDoc, _Doc.txt(')')])
              : domainDoc;
      return _Doc.grp(
        _Doc.catAll([
          domainWrapped,
          _Doc.line,
          _Doc.txt('-> '),
          _Doc.nst(_indentSize, _visit(codomain)),
        ]),
      );
    }
    final open = isImplicit ? _Doc.txt('{$param: ') : _Doc.txt('($param: ');
    final close = isImplicit ? _Doc.txt('}') : _Doc.txt(')');
    return _Doc.grp(
      _Doc.catAll([
        open,
        _visit(domain),
        close,
        _Doc.line,
        _Doc.txt('-> '),
        _Doc.nst(_indentSize, _visit(codomain)),
      ]),
    );
  }

  bool _needsPiDomainParens(SExpr expr) => switch (expr.kind) {
    SPiKind() ||
    SLamKind() ||
    SLetKind() ||
    SMatchKind() ||
    SByKind() ||
    SQuotKind() ||
    SQuotMkKind() ||
    SQuotLiftKind() ||
    SQuotSoundKind() => true,
    _ => false,
  };

  _Doc _visitMatch(SExpr scrutinee, SExpr? motive, List<SMatchCaseArm> cases) {
    final caseDocs = <_Doc>[];
    for (var i = 0; i < cases.length; i++) {
      final arm = cases[i];
      switch (arm) {
        case SMatchCase(:final ctor, :final binders, :final body):
          caseDocs.add(
            _Doc.catAll([
              _takeCommentsBeforeDoc(arm.span.start),
              _Doc.txt('case $ctor'),
              for (final b in binders) _Doc.cat(_Doc.space, _Doc.txt(b)),
              _Doc.txt(' => '),
              _visit(body),
            ]),
          );
        case SWildcardCase(:final body):
          caseDocs.add(
            _Doc.catAll([
              _takeCommentsBeforeDoc(arm.span.start),
              _Doc.txt('case _ => '),
              _visit(body),
            ]),
          );
      }
    }
    return _Doc.catAll([
      _Doc.txt('match '),
      _visit(scrutinee),
      if (motive != null) ...[
        _Doc.space,
        _Doc.txt('returning '),
        _visit(motive),
      ],
      _Doc.txt(' {'),
      _Doc.nst(
        _indentSize,
        _Doc.catAll([
          _Doc.hardLine,
          _Doc.catAll([
            for (var i = 0; i < caseDocs.length; i++) ...[
              if (i > 0) _Doc.hardLine,
              caseDocs[i],
            ],
          ]),
        ]),
      ),
      _Doc.hardLine,
      _Doc.txt('}'),
    ]);
  }

  _Doc _visitBlock(
    String param,
    SExpr? domain,
    SExpr bound,
    SExpr body,
    bool isRec,
    int paramOffset,
    int endOffset,
  ) => _Doc.catAll([
    _Doc.txt('{'),
    _Doc.nst(
      _indentSize,
      _Doc.catAll([
        _Doc.hardLine,
        _visitSLetChainDocFromLet(
          param,
          domain,
          bound,
          body,
          isRec,
          paramOffset,
        ),
        _takeCommentsBeforeDoc(endOffset),
        _Doc.hardLine,
      ]),
    ),
    _Doc.txt('}'),
  ]);

  _Doc _visitSLetChainDocFromLet(
    String param,
    SExpr? domain,
    SExpr bound,
    SExpr body,
    bool isRec,
    int paramOffset,
  ) {
    final bindParts = <_Doc>[];
    if (isRec) {
      bindParts.add(_Doc.txt('val rec $param'));
      for (final p in _extractLambdaParams(bound)) {
        bindParts.add(_Doc.txt('(${p.$1}: '));
        bindParts.add(_visit(p.$2));
        bindParts.add(_Doc.txt(')'));
      }
      bindParts.add(_Doc.txt(': '));
      bindParts.add(_visit(_extractPiReturnType(domain!)));
      bindParts.add(_Doc.space);
      bindParts.add(_Doc.txt(':= '));
      bindParts.add(_visit(_innermostLambdaBody(bound)));
    } else {
      bindParts.add(_Doc.txt('val $param'));
      if (domain != null) {
        bindParts.add(_Doc.txt(': '));
        bindParts.add(_visit(domain));
      }
      bindParts.add(_Doc.space);
      bindParts.add(_Doc.txt(':= '));
      bindParts.add(_visit(bound));
    }
    final bodyDoc =
        body.kind is SLetKind
            ? _visitSLetChainDocFromLet(
              (body.kind as SLetKind).param,
              (body.kind as SLetKind).domain,
              (body.kind as SLetKind).bound,
              (body.kind as SLetKind).body,
              (body.kind as SLetKind).isRec,
              (body.kind as SLetKind).paramSpan.start,
            )
            : _visit(body);
    return _Doc.catAll([
      _takeCommentsBeforeDoc(paramOffset),
      _Doc.catAll(bindParts),
      _Doc.txt(';'),
      _Doc.hardLine,
      bodyDoc,
    ]);
  }

  _Doc _visitBy(
    List<List<STacticStep>> steps, {
    String keyword = 'by',
    List<String?>? armLabels,
  }) {
    final parts = <_Doc>[
      _Doc.txt('$keyword {'),
      _Doc.nst(
        _indentSize,
        _Doc.catAll([
          _Doc.hardLine,
          for (var i = 0; i < steps.length; i++) ...[
            if (i > 0) ...[_Doc.txt(' |'), _Doc.hardLine],
            if (armLabels != null && armLabels[i] != null) ...[
              _Doc.txt('${armLabels[i]} => '),
            ],
            for (var j = 0; j < steps[i].length; j++) ...[
              if (j > 0) _Doc.txt('; '),
              _visitTacticStep(steps[i][j]),
            ],
          ],
          _Doc.hardLine,
        ]),
      ),
      _Doc.txt('}'),
    ];
    return _Doc.catAll(parts);
  }

  /// Prints a chain one step per line, wrapped in `calc(...)`.
  ///
  /// The hard line breaks are deliberate: a chain reads as a sequence of
  /// named steps, and keeping each step on its own line makes a long
  /// chain scannable. A body of this shape puts `calc(` on the
  /// continuation line of the enclosing declaration.
  _Doc _visitCalc(List<SCalcStep> steps) {
    final stepDocs = <_Doc>[];
    for (var i = 0; i < steps.length; i++) {
      final step = steps[i];
      stepDocs.add(
        _Doc.catAll([
          _takeCommentsBeforeDoc(step.span.start),
          _visit(step.lhs),
          _Doc.txt(' = '),
          _visit(step.rhs),
          _Doc.txt(' := '),
          _visit(step.proof),
          if (i < steps.length - 1) _Doc.txt(';'),
        ]),
      );
    }
    return _Doc.catAll([
      _Doc.txt('calc('),
      _Doc.nst(
        _indentSize,
        _Doc.catAll([
          _Doc.hardLine,
          _Doc.catAll([
            for (var i = 0; i < stepDocs.length; i++) ...[
              if (i > 0) _Doc.hardLine,
              stepDocs[i],
            ],
          ]),
        ]),
      ),
      _Doc.hardLine,
      _Doc.txt(')'),
    ]);
  }

  _Doc _visitTacticStep(STacticStep step) => switch (step) {
    STacticIntro(:final name) =>
      name == null ? _Doc.txt('intro') : _Doc.txt('intro $name'),
    STacticExact(:final expr) => _Doc.catAll([
      _Doc.txt('exact '),
      _visit(expr),
    ]),
    STacticApply(:final expr) => _Doc.catAll([
      _Doc.txt('apply '),
      _visit(expr),
    ]),
    STacticRefl() => _Doc.txt('refl'),
    STacticRewrite(:final expr) => _Doc.catAll([
      _Doc.txt('rewrite '),
      _visit(expr),
    ]),
    STacticInduction(:final name) => _Doc.txt('induction $name'),
    STacticRevert(:final name) => _Doc.txt('revert $name'),
    STacticSimp(:final lemmas) =>
      lemmas.isEmpty
          ? _Doc.txt('simp')
          : _Doc.catAll([
            _Doc.txt('simp ['),
            for (var i = 0; i < lemmas.length; i++) ...[
              if (i > 0) _Doc.txt(', '),
              _visit(lemmas[i]),
            ],
            _Doc.txt(']'),
          ]),
    STacticCases(:final name) => _Doc.txt('cases $name'),
    STacticConstructor() => _Doc.txt('constructor'),
    STacticAuto(:final depth) =>
      depth == 5 ? _Doc.txt('auto') : _Doc.txt('auto $depth'),
    STacticOmega() => _Doc.txt('omega'),
    STacticTrivial() => _Doc.txt('trivial'),
    STacticHave(:final name, :final type, :final proof) => _Doc.catAll([
      _Doc.txt('have $name: '),
      _visit(type),
      if (proof != null) ...[_Doc.txt(' := '), _visit(proof)],
    ]),
  };

  // -------------------------------------------------------------------------
  // Type parameter formatting
  // -------------------------------------------------------------------------

  void _visitTypeParamList(List<(String, SExpr?)> params) {
    if (params.isEmpty) return;
    _write('[');
    for (var i = 0; i < params.length; i++) {
      if (i > 0) _write(', ');
      final pname = params[i].$1;
      final pkind = params[i].$2;
      _write(pname);
      if (pkind != null) {
        _write(': ');
        _writeDoc(_visit(pkind));
      }
    }
    _write(']');
  }

  void _visitFunTypeParams(List<SFunTypeParam> params) {
    if (params.isEmpty) return;
    var i = 0;
    while (i < params.length) {
      final icity = params[i].isImplicit;
      if (icity) {
        _write('{');
      } else {
        _write('[');
      }
      var first = true;
      while (i < params.length && params[i].isImplicit == icity) {
        if (!first) _write(', ');
        first = false;
        final p = params[i];
        _write(p.name);
        if (p.kind != null) {
          _write(': ');
          _writeDoc(_visit(p.kind!));
        } else if (p.constraints.isNotEmpty) {
          _write(': ');
          _writeDoc(_visit(p.constraints.first));
          for (var j = 1; j < p.constraints.length; j++) {
            _write(' & ');
            _writeDoc(_visit(p.constraints[j]));
          }
        }
        i++;
      }
      if (icity) {
        _write('}');
      } else {
        _write(']');
      }
    }
  }
}

class _CommentInfo {
  final int start;
  final int end;
  final String text;
  const _CommentInfo(this.start, this.end, this.text);
}
