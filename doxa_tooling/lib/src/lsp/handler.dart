/// LSP message dispatch and document management for Doxa.
///
/// Maintains open document text and incremental checker sessions, then serves
/// hover, definition, and completion from the latest semantic metadata.
library;

import '../output.dart';
import 'dart:io' show File, FileSystemException, Platform, stderr;
import 'package:doxa/doxa.dart';
import 'package:rumil/rumil.dart'
    show Failure, IncrementalStrategy, ParseError, Partial, Success, TextEdit;
import '../cached_imports.dart';
import '../review.dart' show ReviewError, ReviewResult, reviewFile;
import '../web_check.dart';
import '../parse_tree.dart' show parseProgramTree;
import '../syntax.dart' show DoxaGreen;
import '../cst.dart' show reparse;
import '../format.dart' show formatSource;
import '../tokenize.dart' show Spanned, tokenizeDoxaSpans;
import 'package:rumil_tokens/rumil_tokens.dart'
    show Comment, Identifier, Keyword, NumberLit, Operator, Punctuation, Token;
import 'protocol.dart';
import 'transport.dart';

final class _DocumentState {
  _DocumentState({
    required this.uri,
    required this.text,
    required this.version,
  });

  final String uri;
  String text;
  int version;
  CheckSuccess? lastSuccess;

  /// The proof-state snapshots from the latest check, whether it succeeded or
  /// stopped at the first failing declaration. The `doxa/proofState`
  /// notification and the `doxa/review` request both read this list.
  List<ProofStateBlock> proofState = const [];

  /// Semantic metadata from the latest check. On success this mirrors
  /// [lastSuccess]; on a failure it carries the checked prefix before the
  /// first failing declaration.
  _SemanticSource? semantics;
  Map<String, int> frequency = <String, int>{};
  CachedImports? cachedImports;
  IncrementalCheckSession? checkSession;
  final Set<String> importedPaths = <String>{};
  DoxaGreen? syntaxTree;
  IncrementalStrategy? lastReparseStrategy;
}

/// Declarations and semantic metadata from a check. A success populates
/// the full lists; a failure populates the prefix before its first error.
final class _SemanticSource {
  const _SemanticSource({required this.declarations, required this.semInfo});

  final List<DeclInfo> declarations;
  final List<SemInfo> semInfo;

  bool get isEmpty => declarations.isEmpty && semInfo.isEmpty;
}

final class _IndexedDocument {
  const _IndexedDocument({
    required this.uri,
    required this.text,
    required this.declarations,
    required this.semInfo,
  });

  final String uri;
  final String text;
  final List<DeclInfo> declarations;
  final List<SemInfo> semInfo;
}

final class _SymbolTarget {
  const _SymbolTarget({
    required this.definitionUri,
    required this.kind,
    required this.definitionSpan,
    required this.name,
  });

  final String definitionUri;
  final SemInfoKind kind;
  final DoxaSpan definitionSpan;
  final String name;
}

/// LSP handler: owns open-document state and dispatches incoming methods.
final class LspHandler {
  final Map<String, _DocumentState> _documents = {};
  final Map<String, IncrementalCheckSession> _importSessions = {};
  Map<String, _IndexedDocument> _importSnapshots = {};
  _DocumentState? _activeDocument;

  String get _documentUri => _activeDocument?.uri ?? '';
  String get _documentText => _activeDocument?.text ?? '';
  set _documentText(String value) => _activeDocument?.text = value;
  set _lastSuccess(CheckSuccess? value) => _activeDocument?.lastSuccess = value;
  _SemanticSource? get _semantics => _activeDocument?.semantics;
  set _semantics(_SemanticSource? value) => _activeDocument?.semantics = value;
  Map<String, int> get _freq => _activeDocument?.frequency ?? const {};
  set _freq(Map<String, int> value) => _activeDocument?.frequency = value;
  CachedImports? get _cachedImports => _activeDocument?.cachedImports;
  set _cachedImports(CachedImports? value) =>
      _activeDocument?.cachedImports = value;
  IncrementalCheckSession? get _checkSession => _activeDocument?.checkSession;
  set _checkSession(IncrementalCheckSession? value) =>
      _activeDocument?.checkSession = value;

  /// Request IDs that have been cancelled via $/cancelRequest.
  final Set<int> _cancelledIds = {};

  /// Optional intercept for server-initiated notifications. When null,
  /// notifications are framed to stdout via [sendLspMessage]. Protocol
  /// tests set this to capture notifications without spawning a server
  /// process.
  void Function(Map<String, dynamic> message)? onNotification;

  /// Enables persistent-LSP timing output on stderr for local diagnosis.
  static final _traceTiming =
      Platform.environment['DOXA_LSP_TRACE_TIMING'] == '1';

  /// Checks if [id] has been cancelled.  If so, returns a cancellation
  /// error response and clears the cancelled flag.
  Map<String, dynamic>? _checkCancelled(Object? id) {
    if (id is! int || !_cancelledIds.remove(id)) return null;
    return {
      'jsonrpc': '2.0',
      'id': id,
      'error': {'code': -32800, 'message': 'Request cancelled'},
    };
  }

  /// Creates an LSP handler with no open document.
  LspHandler();

  /// The Rumil strategy used for the most recent edit to [uri].
  ///
  /// Exposed for protocol tests and performance telemetry.
  String? lastReparseStrategyFor(String uri) =>
      _documents[uri]?.lastReparseStrategy?.name;

  /// Semantic invalidation metrics for the latest update to [uri].
  ({int start, int reused, int rechecked, String? fallback})?
  lastCheckMetricsFor(String uri) {
    final session = _documents[uri]?.checkSession;
    if (session == null) return null;
    return (
      start: session.lastRecheckStart,
      reused: session.lastReusedDeclarationCount,
      rechecked: session.lastRecheckedDeclarationCount,
      fallback: session.lastFallbackReason,
    );
  }

  /// Process a single incoming LSP message.
  ///
  /// Returns a response to send back, or null for notifications that
  /// produce no response.
  Map<String, dynamic>? handle(Map<String, dynamic> message) {
    final method = message['method'] as String?;
    final id = message['id'];
    final params = message['params'] as Map<String, dynamic>?;

    // Common cancellation check for all request handlers.
    if (id != null) {
      final cancelled = _checkCancelled(id);
      if (cancelled != null) return cancelled;
    }

    if (method?.startsWith('textDocument/') == true &&
        method != 'textDocument/didOpen' &&
        method != 'textDocument/didClose') {
      final uri = _uriFromParams(params);
      final document = uri == null ? null : _documents[uri];
      if (document == null) {
        if (id == null) return null;
        return {
          'jsonrpc': '2.0',
          'id': id,
          'error': {'code': -32602, 'message': 'Document is not open: $uri'},
        };
      }
      _activeDocument = document;
    }

    switch (method) {
      case 'initialize':
        return _handleInitialize(id);

      case 'textDocument/didOpen':
        _handleDidOpen(params!);
        return null;

      case 'textDocument/didChange':
        _handleDidChange(params!);
        return null;

      case 'textDocument/didClose':
        _handleDidClose(params!);
        return null;

      case 'textDocument/hover':
        return _handleHover(id, params!);

      case 'textDocument/definition':
        return _handleDefinition(id, params!);

      case 'textDocument/completion':
        return _handleCompletion(id, params!);

      case 'textDocument/semanticTokens/full':
        return _handleSemanticTokens(id, params!);

      case 'textDocument/references':
        return _handleReferences(id, params!);

      case 'textDocument/rename':
        return _handleRename(id, params!);

      case 'textDocument/prepareRename':
        return _handlePrepareRename(id, params!);

      case 'textDocument/documentSymbol':
        return _handleDocumentSymbol(id, params!);

      case 'textDocument/signatureHelp':
        return _handleSignatureHelp(id, params!);

      case 'textDocument/codeLens':
        return _handleCodeLens(id, params!);

      case 'textDocument/formatting':
        return _handleFormatting(id, params!);

      case 'textDocument/foldingRange':
        return _handleFoldingRange(id, params!);

      case 'textDocument/inlayHint':
        return _handleInlayHint(id, params!);

      case 'doxa/review':
        return _handleReview(id, params);

      case '\$/cancelRequest':
        final cancelId = params?['id'];
        if (cancelId is int) _cancelledIds.add(cancelId);
        return null;

      case 'workspace/didChangeConfiguration':
        return null; // Acknowledged; no configuration to consume yet.

      case 'initialized':
      case 'textDocument/didSave':
        return null;

      case 'workspace/didChangeWatchedFiles':
        _handleWatchedFiles(params);
        return null;

      case 'shutdown':
        if (id == null) return null;
        return {'jsonrpc': '2.0', 'id': id, 'result': null};

      case 'exit':
        return null;

      default:
        if (id == null) return null;
        return {
          'jsonrpc': '2.0',
          'id': id,
          'error': {'code': -32601, 'message': 'Method not found: $method'},
        };
    }
  }

  /// Handle `initialize`.
  Map<String, dynamic> _handleInitialize(Object? id) => {
    'jsonrpc': '2.0',
    'id': id,
    'result': {
      'capabilities': {
        'textDocumentSync': 1, // Full content sync
        'hoverProvider': true,
        'definitionProvider': true,
        'referencesProvider': true,
        'renameProvider': <String, dynamic>{'prepareProvider': true},
        'documentSymbolProvider': true,
        'documentFormattingProvider': true,
        'foldingRangeProvider': true,
        'signatureHelpProvider': <String, dynamic>{
          'triggerCharacters': ['(', ','],
        },
        'completionProvider': <String, dynamic>{
          'triggerCharacters': <String>[],
        },
        'semanticTokensProvider': {
          'legend': {
            'tokenTypes': [
              for (final t in LspSemanticTokenType.values) t.label,
            ],
            'tokenModifiers': [
              for (final m in LspSemanticTokenModifier.values) m.label,
            ],
          },
          'full': true,
        },
      },
      'serverInfo': {'name': 'doxa-lsp', 'version': '0.8.4'},
      'positionEncoding': 'utf-16',
    },
  };

  /// Handle `textDocument/didOpen`.
  void _handleDidOpen(Map<String, dynamic> params) {
    final textDocument = params['textDocument'] as Map<String, dynamic>;
    final uri = textDocument['uri'] as String;
    _activeDocument = _DocumentState(
      uri: uri,
      text: textDocument['text'] as String,
      version: textDocument['version'] as int? ?? 0,
    );
    _documents[uri] = _activeDocument!;
    if (uri.startsWith('file:')) {
      _invalidateImportSnapshotsFor(Uri.parse(uri).toFilePath());
    }
    _activeDocument!.syntaxTree = _syntaxTreeFor(_documentText);
    _freq = <String, int>{};
    _cachedImports = null;
    _checkAndPublish();
    _recheckDependents(uri);
  }

  /// Handle `textDocument/didChange`.
  void _handleDidChange(Map<String, dynamic> params) {
    final textDocument = params['textDocument'] as Map<String, dynamic>;
    final uri = textDocument['uri'] as String;
    final document = _documents[uri];
    if (document == null) return;
    _activeDocument = document;
    final version = textDocument['version'] as int?;
    if (version != null && version <= document.version) return;
    final contentChanges = params['contentChanges'] as List<dynamic>;
    if (contentChanges.isNotEmpty) {
      final change = contentChanges.last as Map<String, dynamic>;
      final newText = change['text'] as String;
      _updateSyntaxTree(document, newText);
      _documentText = newText;
      if (uri.startsWith('file:')) {
        _invalidateImportSnapshotsFor(Uri.parse(uri).toFilePath());
      }
    }
    if (version != null) document.version = version;
    _freq = <String, int>{};
    _checkAndPublish();
    _recheckDependents(uri);
  }

  /// Handle `textDocument/didClose`.
  void _handleDidClose(Map<String, dynamic> params) {
    final textDocument = params['textDocument'] as Map<String, dynamic>;
    final uri = textDocument['uri'] as String;
    final document = _documents.remove(uri);
    if (document == null) return;
    if (uri.startsWith('file:')) {
      _invalidateImportSnapshotsFor(Uri.parse(uri).toFilePath());
    }
    _activeDocument = document;
    _publishDiagnostics(const <LspDiagnostic>[]);
    if (identical(_activeDocument, document)) _activeDocument = null;
    _recheckDependents(uri);
  }

  void _handleWatchedFiles(Map<String, dynamic>? params) {
    final changedPaths = <String>{
      for (final change in (params?['changes'] as List<dynamic>? ?? const []))
        if (change case {'uri': final String uri} when uri.startsWith('file:'))
          Uri.parse(uri).toFilePath(),
    };
    for (final path in changedPaths) {
      _invalidateImportSnapshotsFor(path);
    }
    final previous = _activeDocument;
    for (final document in _documents.values) {
      final session = document.checkSession;
      if (changedPaths.isNotEmpty &&
          !changedPaths.any((path) => _importsPath(document, path))) {
        continue;
      }
      _activeDocument = document;
      // An import baseline retains parsed external files, so it cannot be
      // reused after a dependency changes on disk.
      session?.invalidateImports();
      _checkSession = null;
      _cachedImports = null;
      _checkAndPublish();
    }
    _activeDocument = previous;
  }

  void _recheckDependents(String uri) {
    if (!uri.startsWith('file:')) return;
    final path = Uri.parse(uri).toFilePath();
    final previous = _activeDocument;
    for (final document in _documents.values) {
      if (document.uri == uri || !_importsPath(document, path)) {
        continue;
      }
      _activeDocument = document;
      document.checkSession?.invalidateImports();
      _cachedImports = null;
      _checkAndPublish();
    }
    _activeDocument = previous;
  }

  bool _importsPath(_DocumentState document, String path) =>
      document.importedPaths.contains(path) ||
      document.checkSession?.importsPath(path) == true;

  String? _uriFromParams(Map<String, dynamic>? params) {
    final textDocument = params?['textDocument'] as Map<String, dynamic>?;
    return textDocument?['uri'] as String?;
  }

  void _updateSyntaxTree(_DocumentState document, String newText) {
    final previousTree = document.syntaxTree;
    if (previousTree == null) {
      document.syntaxTree = _syntaxTreeFor(newText);
      document.lastReparseStrategy = IncrementalStrategy.fullReparse;
      return;
    }
    final edit = _minimalEdit(document.text, newText);
    final result = reparse(previousTree, document.text, edit);
    document.syntaxTree = result.tree;
    document.lastReparseStrategy = result.strategy;
  }

  TextEdit _minimalEdit(String previous, String next) {
    var start = 0;
    final sharedLength =
        previous.length < next.length ? previous.length : next.length;
    while (start < sharedLength &&
        previous.codeUnitAt(start) == next.codeUnitAt(start)) {
      start++;
    }
    var previousEnd = previous.length;
    var nextEnd = next.length;
    while (previousEnd > start &&
        nextEnd > start &&
        previous.codeUnitAt(previousEnd - 1) == next.codeUnitAt(nextEnd - 1)) {
      previousEnd--;
      nextEnd--;
    }
    // Rumil's token update anchors an insertion at the token beginning at its
    // offset. Include one shared code unit on the left so an insertion at an
    // identifier's end is checked against that identifier, not its following
    // whitespace token.
    if (start == previousEnd && start > 0) {
      start--;
    }
    return TextEdit(start, previousEnd, next.substring(start, nextEnd));
  }

  DoxaGreen? _syntaxTreeFor(String source) => switch (parseProgramTree(
    source,
  )) {
    Success(:final value) || Partial(:final value) => value.tree,
    _ => null,
  };

  /// Handle `textDocument/hover`.
  Map<String, dynamic> _handleHover(Object? id, Map<String, dynamic> params) {
    final offset = _offsetFromParams(params);
    final info = _infoAt(offset);
    final declaration = info == null ? _declarationAt(offset) : null;
    final builtin =
        info == null && declaration == null ? _builtinHoverAt(offset) : null;
    if (info == null && declaration == null && builtin == null) {
      final scopeHover = _dataScopeHoverAt(offset);
      if (scopeHover == null) {
        return {'jsonrpc': '2.0', 'id': id, 'result': null};
      }
      final pos = _positionAt(offset);
      final result = LspHover(
        contents: scopeHover,
        range: LspRange(
          start: LspPosition(line: pos.line - 1, character: pos.column - 1),
          end: LspPosition(line: pos.line - 1, character: pos.column - 1),
        ),
      );
      return {'jsonrpc': '2.0', 'id': id, 'result': result.toJson()};
    }
    final pos = _positionAt(offset);
    final result = LspHover(
      contents: switch ((info, declaration, builtin)) {
        (final info?, _, _) => '```doxa\n${info.name} : ${info.type}\n```',
        (_, final declaration?, _) =>
          '```doxa\n${declaration.name} : ${declaration.type ?? 'Type'}\n```',
        (_, _, final builtin?) => builtin,
        _ => throw StateError('unreachable'),
      },
      range: LspRange(
        start: LspPosition(line: pos.line - 1, character: pos.column - 1),
        end: LspPosition(line: pos.line - 1, character: pos.column - 1),
      ),
    );
    return {'jsonrpc': '2.0', 'id': id, 'result': result.toJson()};
  }

  /// Handle `textDocument/definition`.
  Map<String, dynamic> _handleDefinition(
    Object? id,
    Map<String, dynamic> params,
  ) {
    final offset = _offsetFromParams(params);
    final importedFile = _importDefinitionAt(offset);
    if (importedFile != null) {
      return {'jsonrpc': '2.0', 'id': id, 'result': importedFile.toJson()};
    }
    final result = _buildResult(id, params, (offset) {
      final info = _infoAt(offset);
      if (info != null) {
        final target = _symbolTargetForInfo(info);
        if (target != null) {
          final definitionDocument = _documentForUri(target.definitionUri);
          if (definitionDocument != null) {
            final defOffset = _definitionNameOffset(
              definitionDocument.text,
              target.definitionSpan,
              target.name,
            );
            final defPos = _positionIn(definitionDocument.text, defOffset);
            return LspLocation(
              uri: target.definitionUri,
              range: LspRange(
                start: LspPosition(
                  line: defPos.line - 1,
                  character: defPos.column - 1,
                ),
                end: LspPosition(
                  line: defPos.line - 1,
                  character: defPos.column - 1,
                ),
              ),
            );
          }
        }
      }
      final importedDefinition =
          info == null ? _importedDefinitionAt(offset) : null;
      if (importedDefinition != null) return importedDefinition;
      final defSpan = info?.defSpan ?? _declarationAt(offset)?.span;
      if (defSpan == null) return _dataScopeDefinitionAt(offset);
      final importState = _cachedImports?.importState;
      final defFile =
          info == null
              ? null
              : importState?.definitionFiles[_unqualifiedName(info.name)] ??
                  info.defFile;
      final defText = defFile == null ? _documentText : _sourceTextFor(defFile);
      if (defText == null) return null;
      final defOffset = _definitionNameOffset(
        defText,
        defSpan,
        info?.name ?? _wordAt(offset) ?? '',
      );
      final defPos = _positionIn(defText, defOffset);
      return LspLocation(
        uri: defFile == null ? _documentUri : Uri.file(defFile).toString(),
        range: LspRange(
          start: LspPosition(
            line: defPos.line - 1,
            character: defPos.column - 1,
          ),
          end: LspPosition(line: defPos.line - 1, character: defPos.column - 1),
        ),
      );
    });
    return {'jsonrpc': '2.0', 'id': id, 'result': result?.toJson()};
  }

  /// Handle `textDocument/completion`.
  Map<String, dynamic> _handleCompletion(
    Object? id,
    Map<String, dynamic> params,
  ) {
    final offset = _offsetFromParams(params);
    // Extract the word prefix the user has typed up to the cursor.
    final prefix = _wordPrefixAt(offset);
    final typeByName = <String, String>{};
    final defKindByName = <String, String>{};
    if (_semantics != null) {
      // Build a type map from SemInfo entries in the checked prefix.
      for (final info in _semantics!.semInfo) {
        if (info.span.start <= offset) {
          typeByName[info.name] = info.type;
        }
      }
      // Also map declaration kinds to decide symbol kind labels.
      for (final decl in _semantics!.declarations) {
        if (decl.span.start <= offset) {
          if (decl.type != null) {
            typeByName.putIfAbsent(decl.name, () => decl.type!);
          }
          defKindByName.putIfAbsent(decl.name, () => decl.kind);
        }
      }
    }
    final items = <LspCompletionItem>[];
    for (final entry in typeByName.entries) {
      final name = entry.key;
      // Filter by prefix if the user has started typing.
      if (prefix.isNotEmpty && !name.startsWith(prefix)) continue;
      final type = entry.value;
      final kindLabel = defKindByName[name];
      final detail = kindLabel != null ? '$kindLabel :: $type' : type;
      items.add(
        LspCompletionItem(label: name, detail: detail, filterText: name),
      );
    }
    // Sort by frequency desc, then alphabetically.
    items.sort((a, b) {
      final fa = _freq[a.label] ?? 0;
      final fb = _freq[b.label] ?? 0;
      if (fa != fb) return fb.compareTo(fa);
      return a.label.compareTo(b.label);
    });
    return {
      'jsonrpc': '2.0',
      'id': id,
      'result': LspCompletionList(isIncomplete: false, items: items).toJson(),
    };
  }

  /// Handle `textDocument/semanticTokens/full`.
  ///
  /// Produces both syntax-level tokens (keywords, comments, numbers,
  /// operators) from the Doxa tokenizer and semantic tokens from the
  /// last type-check result.  All are delta-encoded into a single
  /// LSP semantic tokens array.
  Map<String, dynamic> _handleSemanticTokens(
    Object? id,
    Map<String, dynamic> params,
  ) {
    final tokens =
        <({int line, int char, int length, int typeIndex, int modifierBits})>[];

    // Syntax tokens from the Doxa tokenizer (always available).
    for (final spanned in tokenizeDoxaSpans(_documentText)) {
      final type = _syntaxTokenType(spanned.token);
      if (type == null) continue;
      final pos = _positionAt(spanned.start);
      tokens.add((
        line: pos.line - 1,
        char: pos.column - 1,
        length: spanned.end - spanned.start,
        typeIndex: type.legendIndex,
        modifierBits: 0,
      ));
    }

    // Semantic tokens from the checked prefix.
    if (_semantics != null) {
      for (final info in _semantics!.semInfo) {
        final span = info.span;
        if (span.isSynthetic) continue;
        final length = span.end - span.start;
        if (length <= 0) continue;
        final pos = _positionAt(span.start);
        final type = _semanticTokenType(info.kind);
        final modifier = _semanticTokenModifier(info.kind);
        tokens.add((
          line: pos.line - 1,
          char: pos.column - 1,
          length: length,
          typeIndex: type.legendIndex,
          modifierBits: modifier?.bit ?? 0,
        ));
      }

      // Declaration names are binders, so elaboration does not emit SemInfo
      // for them. Imported data declarations likewise need a source-level
      // fallback when they appear in data-only files.
      final declarationTypes = <String, LspSemanticTokenType>{
        for (final declaration in _semantics!.declarations)
          declaration.name: switch (declaration.kind) {
            'data' => LspSemanticTokenType.type_,
            'ctor' => LspSemanticTokenType.enumMember,
            'fun' => LspSemanticTokenType.function,
            _ => LspSemanticTokenType.variable,
          },
      };
      final importedDataTypes = {
        for (final data in _cachedImports?.dataDecls ?? const <DataDecl>[])
          data.name,
      };
      final importedConstructors = {
        for (final data in _cachedImports?.dataDecls ?? const <DataDecl>[])
          for (final ctor in data.ctors) ctor.name,
      };
      for (final spanned in tokenizeDoxaSpans(_documentText)) {
        if (spanned.token is! Identifier || _infoAt(spanned.start) != null) {
          continue;
        }
        final type =
            declarationTypes[spanned.token.text] ??
            (importedDataTypes.contains(spanned.token.text)
                ? LspSemanticTokenType.type_
                : importedConstructors.contains(spanned.token.text)
                ? LspSemanticTokenType.enumMember
                : null);
        if (type == null) continue;
        final pos = _positionAt(spanned.start);
        tokens.add((
          line: pos.line - 1,
          char: pos.column - 1,
          length: spanned.end - spanned.start,
          typeIndex: type.legendIndex,
          modifierBits: 0,
        ));
      }
    }

    // Sort by (line, char) for correct delta encoding.
    tokens.sort((a, b) {
      final c = a.line.compareTo(b.line);
      return c != 0 ? c : a.char.compareTo(b.char);
    });

    // Delta-encode.
    final data = <int>[];
    var prevLine = 0;
    var prevChar = 0;
    for (final t in tokens) {
      if (t.line == prevLine) {
        data.add(0);
        data.add(t.char - prevChar);
      } else {
        data.add(t.line - prevLine);
        data.add(t.char);
      }
      data.add(t.length);
      data.add(t.typeIndex);
      data.add(t.modifierBits);
      prevLine = t.line;
      prevChar = t.char;
    }

    return {
      'jsonrpc': '2.0',
      'id': id,
      'result': LspSemanticTokens(data: data).toJson(),
    };
  }

  /// Map a syntax [Token] to an [LspSemanticTokenType], or null when the
  /// token kind does not warrant highlighting (whitespace, identifiers, etc.).
  LspSemanticTokenType? _syntaxTokenType(Token token) => switch (token) {
    Keyword _ => LspSemanticTokenType.keyword,
    Comment _ => LspSemanticTokenType.comment,
    NumberLit _ => LspSemanticTokenType.number,
    Operator _ => LspSemanticTokenType.operator_,
    Punctuation _ => null,
    _ => null,
  };

  /// Map a [SemInfoKind] to a [LspSemanticTokenType].
  LspSemanticTokenType _semanticTokenType(SemInfoKind kind) => switch (kind) {
    SemInfoKind.dataType => LspSemanticTokenType.type_,
    SemInfoKind.constructor => LspSemanticTokenType.enumMember,
    SemInfoKind.topBinding => LspSemanticTokenType.variable,
    SemInfoKind.localVar => LspSemanticTokenType.variable,
    SemInfoKind.implicitParam => LspSemanticTokenType.parameter,
    SemInfoKind.fieldProj => LspSemanticTokenType.property,
  };

  /// Map a [SemInfoKind] to a [LspSemanticTokenModifier], or null.
  LspSemanticTokenModifier? _semanticTokenModifier(SemInfoKind kind) =>
      switch (kind) {
        SemInfoKind.topBinding => LspSemanticTokenModifier.readonly,
        _ => null,
      };

  /// Handle `textDocument/references`.
  Map<String, dynamic> _handleReferences(
    Object? id,
    Map<String, dynamic> params,
  ) {
    final result = _buildResult(id, params, (offset) {
      final context = params['context'] as Map<String, dynamic>?;
      final includeDeclaration =
          context?['includeDeclaration'] as bool? ?? true;
      final target = _symbolTargetAt(offset, includeLocal: true);
      final scopeRefs = _dataScopeReferencesAt(
        offset,
        includeDeclaration: includeDeclaration,
      );
      if (target == null && scopeRefs == null) return null;
      final locations = <LspLocation>[
        if (target != null)
          ..._referencesFor(target, includeDeclaration: includeDeclaration),
        ...?scopeRefs,
      ];
      return _mergeReferenceLocations(locations);
    });
    return {
      'jsonrpc': '2.0',
      'id': id,
      'result':
          result == null
              ? null
              : [for (final location in result) location.toJson()],
    };
  }

  /// Handle `textDocument/rename`.
  Map<String, dynamic> _handleRename(Object? id, Map<String, dynamic> params) {
    final newName = params['newName'] as String?;
    if (newName == null || newName.isEmpty) {
      return {
        'jsonrpc': '2.0',
        'id': id,
        'error': {'code': -32602, 'message': 'newName is required'},
      };
    }
    final result = _buildResult(id, params, (offset) {
      final target = _symbolTargetAt(offset);
      final scopeRefs = _dataScopeReferencesAt(
        offset,
        includeDeclaration: true,
        renameSafe: true,
      );
      if (target == null && scopeRefs == null) return null;
      final refs = _mergeReferenceLocations(<LspLocation>[
        if (target != null) ..._referencesFor(target),
        ...?scopeRefs,
      ]);
      if (refs.isEmpty) return null;
      // Build text edits grouped by the document containing each reference.
      final changes = <String, List<LspTextEdit>>{};
      for (final ref in refs) {
        changes
            .putIfAbsent(ref.uri, () => <LspTextEdit>[])
            .add(LspTextEdit(range: ref.range, newText: newName));
      }
      return LspWorkspaceEdit(changes: changes).toJson();
    });
    return {'jsonrpc': '2.0', 'id': id, 'result': result};
  }

  /// Handle `textDocument/prepareRename`.
  Map<String, dynamic> _handlePrepareRename(
    Object? id,
    Map<String, dynamic> params,
  ) {
    final result = _buildResult(id, params, _renameRangeAt);
    return {'jsonrpc': '2.0', 'id': id, 'result': result?.toJson()};
  }

  /// Handle `textDocument/documentSymbol`.
  ///
  /// Returns a flat list of symbols for all top-level declarations.
  Map<String, dynamic> _handleDocumentSymbol(
    Object? id,
    Map<String, dynamic> params,
  ) {
    if (_semantics == null) {
      return {'jsonrpc': '2.0', 'id': id, 'result': <Map<String, dynamic>>[]};
    }
    final symbols = <LspDocumentSymbol>[];
    for (final decl in _semantics!.declarations) {
      final pos = _positionAt(decl.span.start);
      final endPos = _positionAt(decl.span.end);
      final namePos = _positionAt(
        _definitionNameOffset(_documentText, decl.span, decl.name),
      );
      final kind = switch (decl.kind) {
        'data' => LspSymbolKind.struct,
        'ctor' => LspSymbolKind.enumMember,
        'type' => LspSymbolKind.interface,
        'fun' => LspSymbolKind.function,
        'typeclass' => LspSymbolKind.class_,
        'impl' => LspSymbolKind.class_,
        _ => LspSymbolKind.variable, // val, import
      };
      symbols.add(
        LspDocumentSymbol(
          name: decl.name,
          detail: decl.type,
          kind: kind,
          range: LspRange(
            start: LspPosition(line: pos.line - 1, character: 0),
            end: LspPosition(
              line: endPos.line - 1,
              character: endPos.column - 1,
            ),
          ),
          selectionRange: LspRange(
            start: LspPosition(
              line: namePos.line - 1,
              character: namePos.column - 1,
            ),
            end: LspPosition(
              line: namePos.line - 1,
              character: namePos.column - 1 + decl.name.length,
            ),
          ),
        ),
      );
    }
    return {
      'jsonrpc': '2.0',
      'id': id,
      'result': [for (final s in symbols) s.toJson()],
    };
  }

  /// Handle `textDocument/signatureHelp`.
  ///
  /// When the user types `fun_name(`, inspects the text before the cursor
  /// to determine which function is being called, looks up its type, and
  /// extracts the parameter signature.
  Map<String, dynamic> _handleSignatureHelp(
    Object? id,
    Map<String, dynamic> params,
  ) {
    final offset = _offsetFromParams(params);
    // Walk back past whitespace / '(' / ',' to find the function name.
    var pos = offset - 1;
    while (pos >= 0 && !_isIdentChar(_documentText, pos)) {
      pos--;
    }
    // Now pos is at the last char of the identifier before the cursor.
    if (pos < 0) {
      return {'jsonrpc': '2.0', 'id': id, 'result': null};
    }
    final nameEnd = pos + 1;
    var nameStart = pos;
    while (nameStart >= 0 && _isIdentChar(_documentText, nameStart)) {
      nameStart--;
    }
    nameStart++;
    if (nameStart >= nameEnd) {
      return {'jsonrpc': '2.0', 'id': id, 'result': null};
    }
    var funcName = _documentText.substring(nameStart, nameEnd);
    var activeParameter = 0;
    // A parenthesis starts signature help only while it is still open. This
    // avoids mistaking a function declaration's parameter list for a call.
    final parenStart = _unclosedParenBefore(offset);
    var commas = 0;
    if (parenStart != -1) {
      final calledName = _identifierBefore(parenStart);
      if (calledName == null) {
        return {'jsonrpc': '2.0', 'id': id, 'result': null};
      }
      funcName = calledName;
      for (var i = parenStart + 1; i < offset; i++) {
        if (_documentText[i] == ',') commas++;
      }
      activeParameter = commas;
    } else if ((nameEnd < offset &&
            _documentText.substring(nameEnd, offset).trim().isEmpty) ||
        (offset < _documentText.length &&
            (_documentText[offset] == ' ' || _documentText[offset] == '\t'))) {
      // The cursor follows a function head in a whitespace application.
    } else {
      // The cursor may sit after the first argument of an application
      // (`f x|`), where the preceding identifier is an argument rather
      // than the function. Fall back to the identifier before it only
      // when the cursor directly follows this identifier; an operator or
      // keyword between them means there is no application in progress.
      final between = _documentText.substring(nameEnd, offset);
      if (between.trim().isNotEmpty) {
        return {'jsonrpc': '2.0', 'id': id, 'result': null};
      }
      final calledName = _identifierBefore(nameStart);
      if (calledName == null) {
        return {'jsonrpc': '2.0', 'id': id, 'result': null};
      }
      funcName = calledName;
    }

    // Look up the function's type from semInfo or declarations.
    String? funcType;
    if (_semantics != null) {
      for (final info in _semantics!.semInfo) {
        if (info.name == funcName && info.span.start <= offset) {
          funcType = info.type;
          break;
        }
      }
      if (funcType == null) {
        for (final decl in _semantics!.declarations) {
          if (decl.name == funcName && decl.span.start <= offset) {
            funcType = decl.type;
            break;
          }
        }
      }
    }
    if (funcType == null) {
      return {'jsonrpc': '2.0', 'id': id, 'result': null};
    }

    // Parse the Pi-type chain to extract parameter labels.
    final params_ = _parsePiParams(funcType, funcName);
    final signature = LspSignatureInformation(
      label: '$funcName${params_.isNotEmpty ? ' ' : ''}${params_.join(' ')}',
      parameters: [for (final p in params_) LspParameterInformation(label: p)],
    );
    return {
      'jsonrpc': '2.0',
      'id': id,
      'result':
          LspSignatureHelp(
            signatures: [signature],
            activeSignature: 0,
            activeParameter:
                params_.isNotEmpty
                    ? activeParameter.clamp(0, params_.length - 1)
                    : 0,
          ).toJson(),
    };
  }

  int _unclosedParenBefore(int offset) {
    var depth = 0;
    for (var i = offset - 1; i >= 0; i--) {
      final character = _documentText[i];
      if (character == ')') {
        depth++;
      } else if (character == '(') {
        if (depth == 0) return i;
        depth--;
      }
    }
    return -1;
  }

  String? _identifierBefore(int offset) {
    var end = offset;
    while (end > 0 && _documentText[end - 1].trim().isEmpty) {
      end--;
    }
    var start = end;
    while (start > 0 && _isIdentChar(_documentText, start - 1)) {
      start--;
    }
    return start == end ? null : _documentText.substring(start, end);
  }

  /// Handle `textDocument/codeLens`.
  ///
  /// Retained for future actionable Doxa proof tooling. The server does not
  /// currently advertise Code Lens because declaration types duplicate source.
  Map<String, dynamic> _handleCodeLens(
    Object? id,
    Map<String, dynamic> params,
  ) {
    if (_semantics == null) {
      return {'jsonrpc': '2.0', 'id': id, 'result': <Map<String, dynamic>>[]};
    }
    final lenses = <LspCodeLens>[];
    for (final decl in _semantics!.declarations) {
      final pos = _positionAt(decl.span.start);
      final typeStr = decl.type ?? decl.kind;
      lenses.add(
        LspCodeLens(
          range: LspRange(
            start: LspPosition(line: pos.line - 1, character: pos.column - 1),
            end: LspPosition(line: pos.line - 1, character: pos.column - 1),
          ),
          command: LspCommand(title: typeStr, command: ''),
        ),
      );
    }
    return {
      'jsonrpc': '2.0',
      'id': id,
      'result': [for (final l in lenses) l.toJson()],
    };
  }

  /// Handle `textDocument/inlayHint`.
  ///
  /// Returns type annotations for declarations that have type
  /// information available from the last successful check.
  Map<String, dynamic> _handleInlayHint(
    Object? id,
    Map<String, dynamic> params,
  ) {
    final hints = <Map<String, dynamic>>[];
    if (_semantics == null) {
      return {'jsonrpc': '2.0', 'id': id, 'result': hints};
    }

    for (final decl in _semantics!.declarations) {
      final type = decl.type;
      if (type == null) continue;
      final nameOffset = _definitionNameOffset(
        _documentText,
        decl.span,
        decl.name,
      );
      final pos = _positionAt(nameOffset);
      // Show the type as an inlay hint after the declaration name.
      hints.add({
        'position': {
          'line': pos.line - 1,
          'character': pos.column - 1 + decl.name.length,
        },
        'label': ': $type',
        'paddingLeft': true,
        'kind': 1, // Type
      });
    }

    return {'jsonrpc': '2.0', 'id': id, 'result': hints};
  }

  /// Handle `doxa/review`.
  ///
  /// Reviews the declaration at `position` (or the whole file when no
  /// position is given) and returns the `doxa review` JSON together with
  /// the proof-state blocks that cover the position. `reviewFile` reads
  /// the file on disk, so the client saves the document before sending
  /// the request; `saved` reports whether the open buffer matches the
  /// file. The request is explicit and is not sent on edit.
  Map<String, dynamic> _handleReview(Object? id, Map<String, dynamic>? params) {
    final uri =
        params?['uri'] as String? ??
        (params?['textDocument'] as Map<String, dynamic>?)?['uri'] as String?;
    if (uri == null) {
      return _reviewError(id, -32602, 'doxa review: params must name a uri');
    }
    if (!uri.startsWith('file:')) {
      return _reviewError(
        id,
        -32602,
        'doxa review: only file: URIs are supported',
      );
    }
    final path = Uri.parse(uri).toFilePath();
    final document = _documentStateForUri(uri);
    final rawPosition = params?['position'];
    if (rawPosition != null && document == null) {
      return _reviewError(id, -32602, 'Document is not open: $uri');
    }
    final offset =
        rawPosition is Map<String, dynamic> && document != null
            ? _offsetInText(document.text, rawPosition)
            : null;
    final declaration =
        offset == null || document == null
            ? null
            : _declarationSpanning(document, offset);

    final ReviewResult review;
    try {
      review = reviewFile(path: path, declaration: declaration?.name);
    } on ReviewError catch (error) {
      return _reviewError(
        id,
        -32001,
        'doxa review: ${error.kind}: ${error.message}',
      );
    } on FileSystemException catch (error) {
      return _reviewError(id, -32001, 'doxa review: ${error.message}');
    }

    final blocks = _reviewBlocks(document, offset, declaration);
    final source = SourceFile(
      filename: document?.uri ?? path,
      text: document?.text ?? '',
    );
    return {
      'jsonrpc': '2.0',
      'id': id,
      'result': {
        'review': review.json,
        'selected':
            declaration == null
                ? null
                : {
                  'name': declaration.name,
                  'kind': declaration.kind,
                  'span': {
                    'start': _lspPosition(source, declaration.span.start),
                    'end': _lspPosition(source, declaration.span.end),
                  },
                },
        'saved': document == null || !_documentDiffersFromDisk(document, path),
        'proofState': _proofStateJson(source, blocks),
      },
    };
  }

  /// The open document for [uri], matching a canonical `file:` URI when
  /// the exact string differs.
  _DocumentState? _documentStateForUri(String uri) {
    final direct = _documents[uri];
    if (direct != null) return direct;
    final canonical = _canonicalDocumentUri(uri);
    for (final document in _documents.values) {
      if (_canonicalDocumentUri(document.uri) == canonical) return document;
    }
    return null;
  }

  /// Convert an LSP position to a byte offset in [text].
  int _offsetInText(String text, Map<String, dynamic> position) {
    final line = position['line'] as int? ?? 0;
    final character = position['character'] as int? ?? 0;
    var lineStart = 0;
    for (var i = 0; i < line && lineStart < text.length; i++) {
      lineStart = text.indexOf('\n', lineStart) + 1;
      if (lineStart == 0) break;
    }
    return (lineStart + character).clamp(0, text.length);
  }

  /// The innermost declaration whose span contains [offset].
  DeclInfo? _declarationSpanning(_DocumentState document, int offset) {
    DeclInfo? best;
    var bestSize = 1 << 62;
    for (final declaration
        in document.semantics?.declarations ?? const <DeclInfo>[]) {
      final span = declaration.span;
      if (span.isSynthetic || span.start < 0) continue;
      if (offset < span.start || offset >= span.end) continue;
      final size = span.end - span.start;
      if (size < bestSize) {
        best = declaration;
        bestSize = size;
      }
    }
    return best;
  }

  /// The proof-state blocks to return for the review.
  ///
  /// A position inside a `by` block returns the innermost block that
  /// contains it. Otherwise a selected declaration returns its blocks,
  /// and a whole-file review returns every block.
  List<ProofStateBlock> _reviewBlocks(
    _DocumentState? document,
    int? offset,
    DeclInfo? declaration,
  ) {
    if (document == null) return const <ProofStateBlock>[];
    final blocks = document.proofState;
    if (offset != null) {
      ProofStateBlock? best;
      var bestSize = 1 << 62;
      for (final block in blocks) {
        final span = block.span;
        if (span.isSynthetic) continue;
        if (offset < span.start || offset >= span.end) continue;
        final size = span.end - span.start;
        if (size < bestSize) {
          best = block;
          bestSize = size;
        }
      }
      if (best != null) return [best];
    }
    if (declaration != null) {
      final span = declaration.span;
      return [
        for (final block in blocks)
          if (!block.span.isSynthetic &&
              block.span.start >= span.start &&
              block.span.end <= span.end)
            block,
      ];
    }
    return [
      for (final block in blocks)
        if (!block.span.isSynthetic) block,
    ];
  }

  /// Whether the open buffer differs from the file on disk.
  bool _documentDiffersFromDisk(_DocumentState document, String path) {
    try {
      return File(path).readAsStringSync() != document.text;
    } on FileSystemException {
      return true;
    }
  }

  Map<String, dynamic> _reviewError(Object? id, int code, String message) => {
    'jsonrpc': '2.0',
    'id': id,
    'error': {'code': code, 'message': message},
  };

  /// Handle `textDocument/formatting`.
  ///
  /// Delegates to the formatter library and returns a single text edit
  /// replacing the whole document.
  Map<String, dynamic> _handleFormatting(
    Object? id,
    Map<String, dynamic> params,
  ) {
    try {
      final options = params['options'] as Map<String, dynamic>?;
      final lineWidth = options?['lineWidth'] as int? ?? 100;
      final formatted = formatSource(_documentText, lineWidth: lineWidth);
      final edit = LspTextEdit(
        range: LspRange(
          start: const LspPosition(line: 0, character: 0),
          end: _endPosition(),
        ),
        newText: formatted,
      );
      return {
        'jsonrpc': '2.0',
        'id': id,
        'result': [edit.toJson()],
      };
    } catch (e) {
      return {'jsonrpc': '2.0', 'id': id, 'result': <Map<String, dynamic>>[]};
    }
  }

  /// Handle `textDocument/foldingRange`.
  ///
  /// Returns foldable regions: consecutive import lines, data type
  /// definitions, function bodies, and match arms.
  Map<String, dynamic> _handleFoldingRange(
    Object? id,
    Map<String, dynamic> params,
  ) {
    final folds = <LspFoldingRange>[];
    final lines = _documentText.split('\n');
    var i = 0;
    var importStart = -1;

    while (i < lines.length) {
      final trimmed = lines[i].trimLeft();

      // Consecutive import declarations.
      if (trimmed.startsWith('import ')) {
        if (importStart < 0) importStart = i;
        i++;
        continue;
      }
      if (importStart >= 0 && i - importStart >= 2) {
        folds.add(
          LspFoldingRange(
            startLine: importStart,
            endLine: i - 1,
            kind: 'imports',
          ),
        );
      }
      importStart = -1;

      // Multi-line declarations: data, fun, typeclass, impl, match.
      if (trimmed.startsWith('data ') ||
          trimmed.startsWith('fun ') ||
          trimmed.startsWith('typeclass ') ||
          trimmed.startsWith('impl ') ||
          trimmed.startsWith('match ') ||
          trimmed.startsWith('val ') &&
              (trimmed.contains('={') || trimmed.contains(':= {'))) {
        final startLine = i;
        // Find the matching closing brace.
        var depth = 0;
        var started = false;
        while (i < lines.length) {
          for (var j = 0; j < lines[i].length; j++) {
            if (lines[i][j] == '{') {
              depth++;
              started = true;
            } else if (lines[i][j] == '}') {
              depth--;
            }
          }
          i++;
          if (started && depth == 0) break;
        }
        if (i - startLine >= 2) {
          folds.add(
            LspFoldingRange(
              startLine: startLine,
              endLine: i - 1,
              kind: 'region',
            ),
          );
        }
        continue;
      }

      // Block comments spanning multiple lines.
      if (trimmed.contains('/*') && !trimmed.contains('*/')) {
        final startLine = i;
        while (i < lines.length && !lines[i].contains('*/')) {
          i++;
        }
        if (i < lines.length) i++;
        if (i - startLine >= 2) {
          folds.add(
            LspFoldingRange(
              startLine: startLine,
              endLine: i - 1,
              kind: 'comment',
            ),
          );
        }
        continue;
      }

      i++;
    }

    return {
      'jsonrpc': '2.0',
      'id': id,
      'result': [for (final f in folds) f.toJson()],
    };
  }

  /// The position at the very end of the document.
  LspPosition _endPosition() {
    final lines = _documentText.split('\n');
    return LspPosition(line: lines.length - 1, character: lines.last.length);
  }

  /// Extract the word prefix before [offset] (identifier characters only).
  String _wordPrefixAt(int offset) {
    var start = offset - 1;
    while (start >= 0 && _isIdentChar(_documentText, start)) {
      start--;
    }
    start++;
    if (start >= offset) return '';
    return _documentText.substring(start, offset);
  }

  /// Whether the character at [pos] in [_documentText] is an identifier
  /// character (letters, digits, underscores).
  bool _isIdentChar(String text, int pos) {
    if (pos < 0 || pos >= text.length) return false;
    final c = text.codeUnitAt(pos);
    return (c >= 65 && c <= 90) ||
        (c >= 97 && c <= 122) ||
        (c >= 48 && c <= 57) ||
        c == 95;
  }

  /// Parse a pretty-printed Pi-type like `(m: Nat) -> (n: Nat) -> Nat`
  /// into a list of parameter labels `["(m: Nat)", "(n: Nat)"]`.
  static List<String> _parsePiParams(String type, String funcName) {
    final params = <String>[];
    var i = 0;
    // Skip leading spaces.
    while (i < type.length && type[i] == ' ') {
      i++;
    }
    while (i < type.length && type[i] == '(') {
      final start = i;
      var depth = 1;
      i++;
      while (i < type.length && depth > 0) {
        if (type[i] == '(') depth++;
        if (type[i] == ')') depth--;
        if (depth > 0) i++;
      }
      params.add(type.substring(start, i + 1));
      i++;
      // Skip ' -> ' separator.
      while (i < type.length &&
          (type[i] == ' ' || type[i] == '-' || type[i] == '>')) {
        i++;
      }
    }
    return params;
  }

  /// Find all source-backed references to [target] in open documents.
  ///
  /// Returns a list of LspLocation, one per occurrence including the
  /// declaration site when requested.
  List<LspLocation> _referencesFor(
    _SymbolTarget target, {
    bool includeDeclaration = true,
  }) {
    final locations = <LspLocation>[];
    final seen = <String>{};
    if (includeDeclaration) {
      final definitionDocument = _documentForUri(target.definitionUri);
      if (definitionDocument != null) {
        final definition = _definitionNameSpan(target, definitionDocument);
        locations.add(_locationForSpan(definition, definitionDocument));
        seen.add(_spanKey(definitionDocument, definition));
      }
    }
    for (final document in _indexedDocuments()) {
      final tokens = tokenizeDoxaSpans(document.text);
      for (final info in document.semInfo) {
        if (!_matchesTarget(info, document, target)) continue;
        final reference = _referenceNameSpan(info, target.name, tokens);
        if (reference == null || !seen.add(_spanKey(document, reference))) {
          continue;
        }
        locations.add(_locationForSpan(reference, document));
      }
    }
    return locations;
  }

  List<LspLocation> _mergeReferenceLocations(List<LspLocation> locations) {
    final result = <LspLocation>[];
    final seen = <String>{};
    for (final location in locations) {
      final range = location.range;
      final key =
          '${location.uri}:${range.start.line}:${range.start.character}:'
          '${range.end.line}:${range.end.character}';
      if (seen.add(key)) result.add(location);
    }
    result.sort((a, b) {
      final byUri = a.uri.compareTo(b.uri);
      if (byUri != 0) return byUri;
      return a.range.start.line.compareTo(b.range.start.line);
    });
    return result;
  }

  String _spanKey(_IndexedDocument document, DoxaSpan span) =>
      '${_canonicalDocumentUri(document.uri)}:${span.start}:${span.end}';

  LspLocation _locationForSpan(DoxaSpan span, _IndexedDocument document) =>
      LspLocation(uri: document.uri, range: _rangeForSpan(span, document.text));

  LspRange? _renameRangeAt(int offset) {
    final target = _symbolTargetAt(offset);
    if (target != null) {
      final info = _infoAt(offset) ?? _infoAt(offset - 1);
      final span =
          info == null
              ? _definitionNameSpan(target, _activeIndexedDocument!)
              : _referenceNameSpan(
                info,
                target.name,
                tokenizeDoxaSpans(_documentText),
              );
      return span == null ? null : _rangeForSpan(span);
    }
    final scopeRefs = _dataScopeReferencesAt(
      offset,
      includeDeclaration: true,
      renameSafe: true,
    );
    if (scopeRefs == null) return null;
    var start = offset;
    while (start > 0 && _isIdentChar(_documentText, start - 1)) {
      start--;
    }
    var end = offset;
    while (end < _documentText.length && _isIdentChar(_documentText, end)) {
      end++;
    }
    return _rangeForSpan(DoxaSpan(start, end));
  }

  LspRange _rangeForSpan(DoxaSpan span, [String? text]) {
    final pos = _positionIn(text ?? _documentText, span.start);
    final endPos = _positionIn(text ?? _documentText, span.end);
    return LspRange(
      start: LspPosition(line: pos.line - 1, character: pos.column - 1),
      end: LspPosition(line: endPos.line - 1, character: endPos.column - 1),
    );
  }

  _SymbolTarget? _symbolTargetAt(int offset, {bool includeLocal = false}) {
    final info = _infoAt(offset) ?? _infoAt(offset - 1);
    if (info != null) {
      if (info.kind == SemInfoKind.localVar && !includeLocal) return null;
      return _symbolTargetForInfo(info);
    }
    if (includeLocal) {
      final document = _activeIndexedDocument;
      if (document != null) {
        for (final local in document.semInfo) {
          final definition = local.defSpan;
          if (local.kind != SemInfoKind.localVar ||
              definition == null ||
              definition.isSynthetic ||
              offset < definition.start ||
              offset > definition.end) {
            continue;
          }
          return _symbolTargetForInfo(local);
        }
      }
    }
    final declaration = _declarationAt(offset) ?? _declarationAt(offset - 1);
    return declaration == null
        ? null
        : _symbolTargetForDeclaration(declaration);
  }

  _SymbolTarget? _symbolTargetForInfo(SemInfo info) {
    final definitionSpan = info.definitionSpan ?? info.defSpan;
    final definitionName = info.definitionName ?? _unqualifiedName(info.name);
    if (definitionSpan == null || definitionSpan.isSynthetic) {
      return null;
    }
    final definitionUri = _definitionUriFor(info, _activeIndexedDocument!);
    if (info.kind == SemInfoKind.fieldProj) {
      return _SymbolTarget(
        definitionUri: definitionUri,
        kind: SemInfoKind.fieldProj,
        definitionSpan: definitionSpan,
        name: definitionName,
      );
    }
    if (info.kind
        case SemInfoKind.topBinding ||
            SemInfoKind.dataType ||
            SemInfoKind.constructor) {
      final definitionDocument = _documentForUri(definitionUri);
      final declaration = definitionDocument?.declarations.where(
        (declaration) =>
            declaration.span == definitionSpan &&
            declaration.name == definitionName,
      );
      if (declaration == null || declaration.isEmpty) return null;
      final kind = _semanticKindForDeclaration(declaration.first) ?? info.kind;
      return _SymbolTarget(
        definitionUri: definitionUri,
        kind: kind,
        definitionSpan: definitionSpan,
        name: definitionName,
      );
    }
    if (info.kind == SemInfoKind.localVar) {
      return _SymbolTarget(
        definitionUri: definitionUri,
        kind: info.kind,
        definitionSpan: definitionSpan,
        name: definitionName,
      );
    }
    return null;
  }

  _SymbolTarget? _symbolTargetForDeclaration(DeclInfo declaration) {
    final kind = _semanticKindForDeclaration(declaration);
    if (kind == null) return null;
    return _SymbolTarget(
      definitionUri: _canonicalDocumentUri(_documentUri),
      kind: kind,
      definitionSpan: declaration.span,
      name: declaration.name,
    );
  }

  SemInfoKind? _semanticKindForDeclaration(DeclInfo declaration) =>
      switch (declaration.kind) {
        'data' || 'typeclass' => SemInfoKind.dataType,
        'ctor' => SemInfoKind.constructor,
        'val' || 'fun' || 'type' => SemInfoKind.topBinding,
        _ => null,
      };

  DoxaSpan _definitionNameSpan(
    _SymbolTarget target,
    _IndexedDocument document,
  ) {
    final offset = _definitionNameOffset(
      document.text,
      target.definitionSpan,
      target.name,
    );
    return DoxaSpan(offset, offset + target.name.length);
  }

  DoxaSpan? _referenceNameSpan(
    SemInfo info,
    String name,
    List<Spanned<Token>> tokens,
  ) {
    if (info.span.isSynthetic) return null;
    for (final token in tokens.reversed) {
      if (token.end > info.span.end) continue;
      if (token.start < info.span.start) break;
      if (token.token is Identifier && token.token.text == name) {
        return DoxaSpan(token.start, token.end);
      }
    }
    return null;
  }

  bool _matchesTarget(
    SemInfo info,
    _IndexedDocument document,
    _SymbolTarget target,
  ) {
    final definitionSpan = info.definitionSpan ?? info.defSpan;
    final definitionName = info.definitionName ?? _unqualifiedName(info.name);
    return definitionSpan == target.definitionSpan &&
        definitionName == target.name &&
        _definitionUriFor(info, document) == target.definitionUri;
  }

  String _definitionUriFor(SemInfo info, _IndexedDocument document) {
    // A generated constructor or a field sets definitionName; its file is
    // the owning declaration's file, not the file of a same-named top-level
    // binding (defFile is derived from the bare name, which is not unique
    // for fields).
    final file =
        info.definitionName != null
            ? info.definitionFile
            : info.definitionFile ?? info.defFile;
    return file == null
        ? _canonicalDocumentUri(document.uri)
        : _canonicalFileUri(file);
  }

  _IndexedDocument? get _activeIndexedDocument {
    final document = _activeDocument;
    final semantics = document?.semantics;
    return document == null || semantics == null
        ? null
        : _IndexedDocument(
          uri: document.uri,
          text: document.text,
          declarations: semantics.declarations,
          semInfo: semantics.semInfo,
        );
  }

  Iterable<_IndexedDocument> _indexedDocuments() sync* {
    for (final document in _documents.values) {
      final semantics = document.semantics;
      if (semantics == null) continue;
      yield _IndexedDocument(
        uri: document.uri,
        text: document.text,
        declarations: semantics.declarations,
        semInfo: semantics.semInfo,
      );
    }
    yield* _importSnapshots.values;
  }

  _IndexedDocument? _documentForUri(String uri) {
    for (final document in _indexedDocuments()) {
      if (_canonicalDocumentUri(document.uri) == uri) return document;
    }
    return null;
  }

  String _canonicalDocumentUri(String uri) =>
      uri.startsWith('file:')
          ? _canonicalFileUri(Uri.parse(uri).toFilePath())
          : uri;

  String _canonicalFileUri(String path) {
    final file = File(path);
    final canonicalPath =
        file.existsSync()
            ? file.resolveSymbolicLinksSync()
            : file.absolute.path;
    return Uri.file(canonicalPath).toString();
  }

  // ---------------------------------------------------------------------------
  // Helpers
  // ---------------------------------------------------------------------------

  /// Run the check pipeline and publish diagnostics.
  void _checkAndPublish() {
    final stopwatch = Stopwatch()..start();
    final filename =
        _documentUri.startsWith('file://')
            ? Uri.parse(_documentUri).toFilePath()
            : _documentUri;
    final CheckOutput output;
    try {
      final session =
          _checkSession ??= IncrementalCheckSession(
            filename: filename,
            normalForms: false,
          );
      output = session.update(
        _documentText,
        sourceOverrides: _openDocumentSources(),
      );
    } catch (e) {
      _lastSuccess = null;
      _cachedImports = null;
      _checkSession = null;
      _semantics = null;
      _publishDiagnostics([
        LspDiagnostic(
          range: const LspRange(
            start: LspPosition(line: 0, character: 0),
            end: LspPosition(line: 0, character: 0),
          ),
          severity: LspDiagnosticSeverity.error,
          message: 'Internal error: $e',
          source: 'doxa',
        ),
      ]);
      return;
    }
    switch (output) {
      case CheckSuccess _:
        _lastSuccess = output;
        _semantics = _SemanticSource(
          declarations: output.declarations,
          semInfo: output.semInfo,
        );
        // Cache import resolution for subsequent edits.
        if (output.imports != null) {
          _cachedImports = output.imports;
          final document = _activeDocument;
          if (document != null) {
            document.importedPaths
              ..clear()
              ..addAll(
                _cachedImports?.importState.sourceFiles.keys ?? const {},
              );
          }
        }
        // Build frequency map from SemInfo references.
        _freq = <String, int>{};
        for (final info in output.semInfo) {
          _freq[info.name] = (_freq[info.name] ?? 0) + 1;
        }
        _refreshImportSnapshots();
        // Publish empty diagnostics on success.
        _publishDiagnostics(<LspDiagnostic>[]);
      case final CheckFailure failure:
        _lastSuccess = null;
        // Keep the resolved imports: the checked prefix and the failing
        // declaration still refer to imported names. Parse and
        // import-resolution failures carry no cache.
        _cachedImports = failure.imports;
        if (failure.imports != null) {
          final document = _activeDocument;
          if (document != null) {
            document.importedPaths
              ..clear()
              ..addAll(failure.imports!.importState.sourceFiles.keys);
          }
        }
        _semantics =
            failure.declarations.isEmpty && failure.semInfo.isEmpty
                ? null
                : _SemanticSource(
                  declarations: failure.declarations,
                  semInfo: failure.semInfo,
                );
        _freq = <String, int>{};
        for (final info in failure.semInfo) {
          _freq[info.name] = (_freq[info.name] ?? 0) + 1;
        }
        _refreshImportSnapshots();
        final source = SourceFile(filename: _documentUri, text: _documentText);
        final diagnostics = <LspDiagnostic>[];
        for (final error in failure.errors) {
          final pos =
              error.span != null
                  ? source.positionAt(error.span!.start)
                  : source.positionAt(0);
          final endPos =
              error.span != null ? source.positionAt(error.span!.end) : pos;
          diagnostics.add(
            LspDiagnostic(
              range: LspRange(
                start: LspPosition(
                  line: pos.line - 1,
                  character: pos.column - 1,
                ),
                end: LspPosition(
                  line: endPos.line - 1,
                  character: endPos.column - 1,
                ),
              ),
              severity: LspDiagnosticSeverity.error,
              message: error.message,
              source: 'doxa',
            ),
          );
        }
        _publishDiagnostics(diagnostics);
    }
    // Publish the proof state for the document's `by` blocks after
    // every check, success or failure. The same snapshots answer a
    // `doxa/review` request, so keep them on the document.
    final proofState = switch (output) {
      CheckSuccess(:final proofState) => proofState,
      CheckFailure(:final proofState) => proofState,
    };
    _activeDocument?.proofState = proofState;
    _sendProofState(proofState);
    if (_traceTiming) {
      final session = _checkSession;
      stderr.writeln(
        'doxa-lsp check uri=$_documentUri version=${_activeDocument?.version} '
        'reparse=${_activeDocument?.lastReparseStrategy?.name ?? 'open'} '
        'parseMs=${session?.lastParseMilliseconds ?? 0} '
        'checkMs=${session?.lastCheckMilliseconds ?? 0} '
        'start=${session?.lastRecheckStart ?? -1} '
        'reused=${session?.lastReusedDeclarationCount ?? 0} '
        'rechecked=${session?.lastRecheckedDeclarationCount ?? 0} '
        'fallback=${session?.lastFallbackReason ?? 'none'} '
        'elapsedMs=${stopwatch.elapsedMilliseconds}',
      );
    }
  }

  Map<String, String> _openDocumentSources() => {
    for (final document in _documents.values)
      if (document.uri.startsWith('file:'))
        Uri.parse(document.uri).toFilePath(): document.text,
  };

  void _refreshImportSnapshots() {
    final sources = <String, SourceFile>{};
    for (final document in _documents.values) {
      // A failing document has no last success but may still hold the
      // resolved imports from the partial check.
      final imports = document.cachedImports ?? document.lastSuccess?.imports;
      if (imports != null) {
        sources.addAll(imports.importState.sourceFiles);
      }
    }
    final openUris = {
      for (final document in _documents.values)
        _canonicalDocumentUri(document.uri),
    };
    final overrides = _openDocumentSources();
    final next = <String, _IndexedDocument>{};
    for (final entry in sources.entries) {
      final path = entry.key;
      final uri = _canonicalFileUri(path);
      if (openUris.contains(uri)) continue;
      final session = _importSessions.putIfAbsent(
        path,
        () => IncrementalCheckSession(filename: path, normalForms: false),
      );
      final CheckOutput output;
      try {
        output = session.update(entry.value.text, sourceOverrides: overrides);
      } catch (_) {
        // A failed imported check must not abort the document whose open
        // triggered the refresh. The primary document publishes its own
        // diagnostics; this import simply contributes no snapshot.
        continue;
      }
      if (output is CheckSuccess) {
        next[uri] = _IndexedDocument(
          uri: Uri.file(path).toString(),
          text: entry.value.text,
          declarations: output.declarations,
          semInfo: output.semInfo,
        );
      }
    }
    _importSessions.removeWhere((path, _) => !sources.containsKey(path));
    _importSnapshots = next;
  }

  void _invalidateImportSnapshotsFor(String path) {
    for (final session in _importSessions.values) {
      if (session.filename == path || session.importsPath(path)) {
        session.invalidateImports();
      }
    }
  }

  /// Send a server-initiated notification.
  void _sendNotification(String method, Map<String, dynamic> params) {
    final msg = {'jsonrpc': '2.0', 'method': method, 'params': params};
    final sink = onNotification;
    if (sink != null) {
      sink(msg);
      return;
    }
    try {
      sendLspMessage(msg);
    } catch (e) {
      // Silently drop notifications on transport failure.
      // This can happen in piped mode due to a Dart runtime
      // contention issue between stdin.readLineSync and
      // stdout.write. The initialize/hover/definition handlers
      // will still work on the next stdin read cycle.
    }
  }

  /// Send a `textDocument/publishDiagnostics` notification.
  void _publishDiagnostics(List<LspDiagnostic> diagnostics) {
    final params = LspPublishDiagnosticsParams(
      uri: _documentUri,
      diagnostics: diagnostics,
      version: _activeDocument?.version,
    );
    _sendNotification('textDocument/publishDiagnostics', params.toJson());
  }

  /// Send a `doxa/proofState` notification after a document check.
  ///
  /// The payload carries one entry per `by { ... }` block in the
  /// document, with the open goals (binder context and expected type)
  /// or an empty goal list when the block proved its goal. Positions
  /// are UTF-16 code units, consistent with the declared
  /// `positionEncoding`.
  ///
  /// The notification is sent unconditionally rather than gated on
  /// initializationOptions: the VS Code extension is currently the
  /// only client and consumes the method to drive its proof-state
  /// panel. If a second client that does not know the method appears,
  /// gate this on its initializationOptions.
  void _sendProofState(List<ProofStateBlock> blocks) {
    final document = _activeDocument;
    if (document == null) return;
    final source = SourceFile(filename: document.uri, text: document.text);
    _sendNotification('doxa/proofState', {
      'uri': document.uri,
      'version': document.version,
      'blocks': _proofStateJson(source, blocks),
    });
  }

  /// Serialise proof-state blocks for an LSP payload.
  ///
  /// The `doxa/proofState` notification and the `doxa/review` result use
  /// the same shape: one entry per `by` block, with the open goals'
  /// binder context and expected type.
  List<Map<String, dynamic>> _proofStateJson(
    SourceFile source,
    List<ProofStateBlock> blocks,
  ) => [
    for (final block in blocks)
      if (!block.span.isSynthetic)
        {
          'span': {
            'start': _lspPosition(source, block.span.start),
            'end': _lspPosition(source, block.span.end),
          },
          'solved': block.solved,
          'goals': [
            for (final goal in block.goals)
              {
                'context': [
                  for (final binder in goal.context)
                    {'name': binder.name, 'type': binder.type},
                ],
                'target': goal.target,
              },
          ],
        },
  ];

  /// Convert a byte offset into a 0-based LSP position (UTF-16).
  Map<String, int> _lspPosition(SourceFile source, int offset) {
    final pos = source.positionAt(offset);
    return {'line': pos.line - 1, 'character': pos.column - 1};
  }

  /// Look up the [SemInfo] at a given byte [offset].
  SemInfo? _infoAt(int offset) {
    final infos = _semantics?.semInfo;
    if (infos == null) return null;
    // Binary search: find the last SemInfo with span.start <= offset.
    var lo = 0;
    var hi = infos.length - 1;
    var result = -1;
    while (lo <= hi) {
      final mid = lo + ((hi - lo) >> 1);
      if (infos[mid].span.start <= offset) {
        result = mid;
        lo = mid + 1;
      } else {
        hi = mid - 1;
      }
    }
    if (result < 0) return null;
    final candidate = infos[result];
    // Verify the offset falls within the span.
    if (offset >= candidate.span.start && offset < candidate.span.end) {
      return candidate;
    }
    return null;
  }

  /// Returns the declaration whose name occupies [offset]. Declaration names
  /// are binders, so elaboration does not emit SemInfo for their own spans.
  DeclInfo? _declarationAt(int offset) {
    final declarations = _semantics?.declarations;
    if (declarations == null) return null;
    final word = _wordAt(offset);
    if (word == null) return null;
    for (final declaration in declarations) {
      if (declaration.name != word) continue;
      // A generated declaration (a product record's `mk`, a dictionary
      // constructor) has a synthetic span with start -1. It has no source
      // name position, and `indexOf` would throw on the negative start.
      if (declaration.span.isSynthetic) continue;
      final nameOffset = _documentText.indexOf(word, declaration.span.start);
      if (nameOffset >= declaration.span.start &&
          nameOffset < declaration.span.end &&
          offset >= nameOffset &&
          offset < nameOffset + word.length) {
        return declaration;
      }
    }
    return null;
  }

  String? _builtinHoverAt(int offset) => switch (_wordAt(offset)) {
    'Type' => '```doxa\nType : Type 1\n```\n\nThe universe of types.',
    'Prop' => '```doxa\nProp : Type\n```\n\nThe sort of propositions.',
    'fun' => '```doxa\nfun\n```\n\nDeclares a named function.',
    'data' => '```doxa\ndata\n```\n\nDeclares an inductive type.',
    'val' => '```doxa\nval\n```\n\nDeclares a named value.',
    'import' =>
      '```doxa\nimport\n```\n\nLoads declarations from another Doxa file.',
    'match' => '```doxa\nmatch\n```\n\nEliminates an inductive value by cases.',
    'case' =>
      '```doxa\ncase\n```\n\nIntroduces one branch of a match expression.',
    'typeclass' =>
      '```doxa\ntypeclass\n```\n\nDeclares an interface with operations.',
    'impl' => '```doxa\nimpl\n```\n\nDefines an implementation of a typeclass.',
    'by' =>
      '```doxa\nby { ... }\n```\n\nOpens a tactic block that replaces a proof '
          'term with a sequence of steps.',
    'calc' =>
      '```doxa\ncalc(lhs = rhs := proof; _ = rhs := proof)\n```\n\n'
          'Chains equality steps from the first endpoint to the last. A later '
          'step\'s left endpoint may be `_`; the first left and last right '
          'endpoints may be `_` when the chain is checked against an equality '
          'goal.',
    'intro' =>
      '```doxa\nintro\n```\n\nIntroduces a Pi binder, optionally naming it.',
    'exact' =>
      '```doxa\nexact\n```\n\nProvides an explicit proof term for the current '
          'goal.',
    'apply' =>
      '```doxa\napply\n```\n\nApplies a lemma, creating a subgoal for each '
          'explicit argument.',
    'refl' =>
      '```doxa\nrefl\n```\n\nCloses a goal of the form `Eq A x x` by '
          'reflexivity.',
    'rewrite' =>
      '```doxa\nrewrite\n```\n\nRewrites the goal with an equality proof.',
    'induction' =>
      '```doxa\ninduction\n```\n\nPerforms structural induction on a variable, '
          'one goal per constructor.',
    'cases' =>
      '```doxa\ncases\n```\n\nSplits a variable into one goal per constructor, '
          'without an induction hypothesis.',
    'revert' =>
      '```doxa\nrevert\n```\n\nMoves the innermost local binder back into the '
          'goal.',
    'trivial' =>
      '```doxa\ntrivial\n```\n\nTries `refl` and simple context lookups.',
    'simp' =>
      '```doxa\nsimp\n```\n\nNormalises the goal and rewrites with equality '
          'lemmas until no rule applies or the rewrite limit is reached.',
    'auto' =>
      '```doxa\nauto\n```\n\nSearches for a proof with `refl`, `trivial`, and '
          'top-level lemmas, bounded by depth.',
    'omega' =>
      '```doxa\nomega\n```\n\nNormalises both sides of an arithmetic equality '
          'and tries the arithmetic lemmas in scope.',
    'constructor' =>
      '```doxa\nconstructor\n```\n\nApplies the first constructor whose result '
          'type matches the goal.',
    'have' =>
      '```doxa\nhave\n```\n\nAdds a local fact, or leaves its type as a subgoal '
          'when no proof is given.',
    _ => null,
  };

  String? _wordAt(int offset) {
    if (offset < 0 || offset >= _documentText.length) return null;
    var start = offset;
    var end = offset;
    while (start > 0 && _isIdentChar(_documentText, start - 1)) {
      start--;
    }
    while (end < _documentText.length && _isIdentChar(_documentText, end)) {
      end++;
    }
    return start == end ? null : _documentText.substring(start, end);
  }

  String? _sourceTextFor(String path) =>
      _cachedImports?.importState.sourceFiles[path]?.text;

  String _unqualifiedName(String name) =>
      name.contains('.') ? name.substring(name.lastIndexOf('.') + 1) : name;

  /// The recovered declarations plus any leading import that recovery skipped.
  ///
  /// Imports are structural and stay parsable when a later declaration is
  /// incomplete. When recovery does not include a leading import, prepend it
  /// so go-to-definition on an import path still resolves. Declarations are
  /// deduplicated by source span.
  List<SDecl> _withLeadingImports(List<SDecl> recovered) {
    final seen = <(int, int)>{};
    return [
      for (final decl in [...parseLeadingImports(_documentText), ...recovered])
        if (seen.add((decl.span.start, decl.span.end))) decl,
    ];
  }

  LspLocation? _importDefinitionAt(int offset) {
    if (!_documentUri.startsWith('file:')) return null;
    final parsed = parseProgram(_documentText);
    final declarations = switch (parsed) {
      Success<ParseError, SProgram>(:final value) => value.decls,
      Partial<ParseError, SProgram>(:final value) => _withLeadingImports(
        value.decls,
      ),
      Failure<ParseError, SProgram>() => parseLeadingImports(_documentText),
    };
    for (final declaration in declarations) {
      if (offset < declaration.span.start || offset >= declaration.span.end) {
        continue;
      }
      final kind = declaration.kind;
      if (kind is! SImportKind) return null;
      // Resolve relative to the document's canonical path so imports follow
      // a symlink to its target directory, matching the checker's
      // ImportResolver (which canonicalizes every file path it reads).
      final documentPath = Uri.parse(_documentUri).toFilePath();
      final sourcePath =
          File(documentPath).existsSync()
              ? File(documentPath).resolveSymbolicLinksSync()
              : documentPath;
      final target = File(Uri.file(sourcePath).resolve(kind.path).toFilePath());
      final targetPath =
          target.existsSync()
              ? target.resolveSymbolicLinksSync()
              : target.absolute.path;
      return LspLocation(
        uri: Uri.file(targetPath).toString(),
        range: const LspRange(
          start: LspPosition(line: 0, character: 0),
          end: LspPosition(line: 0, character: 0),
        ),
      );
    }
    return null;
  }

  /// Resolve identifiers inside a data declaration's own type-level scope.
  ///
  /// Elaboration emits no [SemInfo] for type-level positions, so the data
  /// name, its constructors, and the binder names of ctor signatures are
  /// invisible to hover/definition. This parses the document and resolves
  /// against the surface AST: a word at offset counts when it is one of
  /// the declaration's own name positions, a binder name position, or an
  /// identifier occurrence inside one of the declared types.
  LspLocation? _dataScopeDefinitionAt(int offset) {
    final word = _wordAt(offset);
    if (word == null || word.isEmpty) return null;
    for (final decl in _parsedDecls()) {
      final scope = _dataScopeContaining(decl, offset);
      if (scope == null) continue;
      final scopeDef = scope.namePositions[word];
      if (scopeDef != null &&
          offset >= scopeDef &&
          offset < scopeDef + word.length) {
        return _locationAt(scopeDef);
      }
      if (scope.identUses.any(
        (use) =>
            use.name == word &&
            offset >= use.start &&
            offset < use.start + word.length,
      )) {
        final def = scope.namePositions[word];
        if (def != null) return _locationAt(def);
        final declaration = _declarationNamed(word);
        if (declaration != null) {
          final nameOffset = _documentText.indexOf(
            word,
            declaration.span.start,
          );
          if (nameOffset >= declaration.span.start &&
              nameOffset < declaration.span.end) {
            return _locationAt(nameOffset);
          }
        }
      }
      return null;
    }
    return null;
  }

  /// Hover contents for type-level names in a data declaration's scope.
  ///
  /// Shows the declaration type for data/ctor names and the annotated
  /// domain slice for binder names.
  String? _dataScopeHoverAt(int offset) {
    final word = _wordAt(offset);
    if (word == null || word.isEmpty) return null;
    for (final decl in _parsedDecls()) {
      final scope = _dataScopeContaining(decl, offset);
      if (scope == null) continue;
      final scopeDef = scope.namePositions[word];
      final isNamePosition =
          scopeDef != null &&
          offset >= scopeDef &&
          offset < scopeDef + word.length;
      final isIdentUse = scope.identUses.any(
        (use) =>
            use.name == word &&
            offset >= use.start &&
            offset < use.start + word.length,
      );
      if (!isNamePosition && !isIdentUse) return null;
      final declaration = _declarationNamed(word);
      if (declaration != null && declaration.type != null) {
        return '```doxa\n$word : ${declaration.type}\n```';
      }
      final typeSlice = scope.binderTypes[word];
      if (typeSlice != null) return '```doxa\n$word : $typeSlice\n```';
      return null;
    }
    return null;
  }

  /// The declarations of the current document.
  ///
  /// A malformed declaration yields a [Partial] whose value holds the
  /// declarations parsed around it, so hover and definition keep working on
  /// the valid parts of a broken file. A failed or wholly unrecoverable parse
  /// yields none.
  List<SDecl> _parsedDecls() => switch (parseProgram(_documentText)) {
    Success<ParseError, SProgram>(:final value) ||
    Partial<ParseError, SProgram>(:final value) => value.decls,
    Failure<ParseError, SProgram>() => const <SDecl>[],
  };

  /// Surface references for names in data declarations: the data name, ctor
  /// names, and type-level binder names. Each identifier use resolves to the
  /// nearest preceding name position of the same word; uses with no local
  /// binder resolve to the declaration of the same name elsewhere in the file.
  /// For the data and ctor names, term-level uses (SemInfo) are merged in as
  /// well, across all open documents.
  List<LspLocation>? _dataScopeReferencesAt(
    int offset, {
    required bool includeDeclaration,
    bool renameSafe = false,
  }) {
    final word = _wordAt(offset);
    if (word == null || word.isEmpty) return null;
    final decls = _parsedDecls();
    _DataScope? containing;
    for (final decl in decls) {
      containing = _dataScopeContaining(decl, offset);
      if (containing != null) break;
    }
    final declarationScopes = <_DataScope>[];
    for (final decl in decls) {
      for (final scope in _dataScopesFor(decl)) {
        if (_isDataScopeDeclarationName(word, scope)) {
          declarationScopes.add(scope);
        }
      }
    }
    int? targetPosition;
    _DataScope? targetScope;
    if (containing != null) {
      final occurrences =
          containing.nameOccurrences.where((o) => o.name == word).toList();
      final uses = containing.identUses.where((u) => u.name == word).toList();
      final namePosition =
          occurrences
              .where((o) => offset >= o.start && offset < o.start + word.length)
              .map((o) => o.start)
              .firstOrNull;
      if (namePosition != null) {
        targetPosition = namePosition;
        targetScope = containing;
      } else {
        final useStart =
            uses
                .where(
                  (u) => offset >= u.start && offset < u.start + word.length,
                )
                .map((u) => u.start)
                .firstOrNull;
        if (useStart != null) {
          final positions = [for (final o in occurrences) o.start]..sort();
          final owner = _nearestPreceding(positions, useStart);
          if (owner != null) {
            targetPosition = owner;
            targetScope = containing;
          } else if (declarationScopes.isNotEmpty) {
            targetPosition = declarationScopes.first.namePositions[word];
            targetScope = declarationScopes.first;
          }
        }
      }
    } else if (declarationScopes.isNotEmpty) {
      targetPosition = declarationScopes.first.namePositions[word];
      targetScope = declarationScopes.first;
    }
    if (targetPosition == null || targetScope == null) return null;
    final targetIsDeclarationName = _isDataScopeDeclarationName(
      word,
      targetScope,
    );
    if (renameSafe && !targetIsDeclarationName) return null;
    final result = <LspLocation>[];
    final seen = <String>{};
    if (includeDeclaration) {
      result.add(_locationForScopeWord(targetPosition, word));
      seen.add('$_documentUri:$targetPosition');
    }
    final targetPositions = [
      for (final o in targetScope.nameOccurrences.where((o) => o.name == word))
        o.start,
    ]..sort();
    for (final use in targetScope.identUses.where((u) => u.name == word)) {
      final owner = _nearestPreceding(targetPositions, use.start);
      if (owner != targetPosition || !seen.add('$_documentUri:${use.start}')) {
        continue;
      }
      result.add(_locationForScopeWord(use.start, word));
    }
    if (targetIsDeclarationName) {
      for (final decl in decls) {
        for (final scope in _dataScopesFor(decl)) {
          if (scope.declSpan == targetScope.declSpan) continue;
          final otherPositions = [
            for (final o in scope.nameOccurrences.where((o) => o.name == word))
              o.start,
          ]..sort();
          for (final use in scope.identUses.where((u) => u.name == word)) {
            if (_nearestPreceding(otherPositions, use.start) != null) {
              continue;
            }
            if (seen.add('$_documentUri:${use.start}')) {
              result.add(_locationForScopeWord(use.start, word));
            }
          }
        }
      }
      final kind =
          word == targetScope.data.name
              ? SemInfoKind.dataType
              : SemInfoKind.constructor;
      final defSpan =
          word == targetScope.data.name
              ? targetScope.declSpan
              : targetScope.data.ctors.firstWhere((c) => c.name == word).span;
      final definitionUri = _canonicalDocumentUri(_documentUri);
      for (final document in _indexedDocuments()) {
        final tokens = tokenizeDoxaSpans(document.text);
        for (final info in document.semInfo) {
          if (info.kind != kind || info.defSpan != defSpan) continue;
          if (_definitionUriFor(info, document) != definitionUri) continue;
          final reference = _referenceNameSpan(info, word, tokens);
          if (reference == null || !seen.add(_spanKey(document, reference))) {
            continue;
          }
          result.add(_locationForSpan(reference, document));
        }
      }
    }
    if (result.isEmpty) return null;
    result.sort((a, b) {
      final byUri = a.uri.compareTo(b.uri);
      if (byUri != 0) return byUri;
      return a.range.start.line.compareTo(b.range.start.line);
    });
    return result;
  }

  bool _isDataScopeDeclarationName(String word, _DataScope scope) =>
      word == scope.data.name ||
      scope.data.ctors.any((ctor) => ctor.name == word);

  int? _nearestPreceding(List<int> positions, int offset) {
    for (final position in positions.reversed) {
      if (position < offset) return position;
    }
    return null;
  }

  LspLocation _locationForScopeWord(int start, String word) {
    final pos = _positionIn(_documentText, start);
    final endPos = _positionIn(_documentText, start + word.length);
    return LspLocation(
      uri: _documentUri,
      range: LspRange(
        start: LspPosition(line: pos.line - 1, character: pos.column - 1),
        end: LspPosition(line: endPos.line - 1, character: endPos.column - 1),
      ),
    );
  }

  List<_DataScope> _dataScopesFor(SDecl decl) => switch (decl.kind) {
    final SDataKind data => [_dataScopeOf(decl.span, data)],
    SDataBlockKind(:final members) => [
      for (final member in members) _dataScopeOf(member.span, member.data),
    ],
    _ => const [],
  };

  _DataScope? _dataScopeContaining(SDecl decl, int offset) {
    for (final scope in _dataScopesFor(decl)) {
      if (offset >= scope.declSpan.start && offset < scope.declSpan.end) {
        return scope;
      }
    }
    return null;
  }

  _DataScope _dataScopeOf(DoxaSpan declSpan, SDataKind data) {
    final positions = <String, int>{};
    final binderTypes = <String, String>{};
    final idents = <({String name, int start})>[];
    final occurrences = <({String name, int start})>[];
    final dataNameOffset = _documentText.indexOf(data.name, declSpan.start);
    if (dataNameOffset >= declSpan.start && dataNameOffset < declSpan.end) {
      positions[data.name] = dataNameOffset;
      occurrences.add((name: data.name, start: dataNameOffset));
    }
    final headerStart =
        dataNameOffset < 0 ? declSpan.start : dataNameOffset + data.name.length;
    final headerEnd =
        data.signature.span.isSynthetic
            ? declSpan.end
            : data.signature.span.start;
    for (final (paramName, paramType) in data.typeParams) {
      final pos = _documentText.indexOf(paramName, headerStart);
      if (pos >= headerStart && pos < headerEnd) {
        positions[paramName] = pos;
        occurrences.add((name: paramName, start: pos));
      }
      if (paramType != null && !paramType.span.isSynthetic) {
        binderTypes[paramName] = _documentText.substring(
          paramType.span.start,
          paramType.span.end,
        );
      }
    }
    _walkExpr(data.signature, positions, binderTypes, idents, occurrences);
    for (final (_, paramType) in data.typeParams) {
      if (paramType != null) {
        _walkExpr(paramType, positions, binderTypes, idents, occurrences);
      }
    }
    for (final field in data.productFields ?? const <SCtorDecl>[]) {
      final nameOffset = _documentText.indexOf(field.name, field.span.start);
      if (nameOffset >= field.span.start && nameOffset < field.span.end) {
        positions[field.name] = nameOffset;
        occurrences.add((name: field.name, start: nameOffset));
      }
      if (!field.type.span.isSynthetic) {
        binderTypes[field.name] = _documentText.substring(
          field.type.span.start,
          field.type.span.end,
        );
      }
      _walkExpr(field.type, positions, binderTypes, idents, occurrences);
    }
    for (final ctor in data.ctors) {
      if (ctor.span.isSynthetic) continue;
      final ctorNameOffset = _documentText.indexOf(ctor.name, ctor.span.start);
      if (ctorNameOffset >= ctor.span.start && ctorNameOffset < ctor.span.end) {
        positions[ctor.name] = ctorNameOffset;
        occurrences.add((name: ctor.name, start: ctorNameOffset));
      }
      _walkExpr(ctor.type, positions, binderTypes, idents, occurrences);
    }
    return _DataScope(
      namePositions: positions,
      binderTypes: binderTypes,
      identUses: idents,
      nameOccurrences: occurrences,
      data: data,
      declSpan: declSpan,
    );
  }

  void _walkExpr(
    SExpr expr,
    Map<String, int> positions,
    Map<String, String> binderTypes,
    List<({String name, int start})> idents,
    List<({String name, int start})> occurrences,
  ) {
    switch (expr.kind) {
      case SCalcHoleKind():
        break;
      case SIdentKind(:final name):
        idents.add((name: name, start: expr.span.start));
      case SLevelAppKind(:final target):
        _walkExpr(target, positions, binderTypes, idents, occurrences);
      case SDotKind(:final qualifier):
        _walkExpr(qualifier, positions, binderTypes, idents, occurrences);
      case SAppKind(:final fn, :final arg):
        _walkExpr(fn, positions, binderTypes, idents, occurrences);
        _walkExpr(arg, positions, binderTypes, idents, occurrences);
      case SEqKind(:final lhs, :final rhs) ||
          SAppendKind(:final lhs, :final rhs):
        _walkExpr(lhs, positions, binderTypes, idents, occurrences);
        _walkExpr(rhs, positions, binderTypes, idents, occurrences);
      case SLamKind(:final param, :final paramSpan, :final domain, :final body):
        _addDataScopeBinder(
          param,
          paramSpan,
          domain,
          positions,
          binderTypes,
          occurrences,
        );
        if (domain != null) {
          _walkExpr(domain, positions, binderTypes, idents, occurrences);
        }
        _walkExpr(body, positions, binderTypes, idents, occurrences);
      case SPiKind(
        :final param,
        :final paramSpan,
        :final domain,
        :final codomain,
      ):
        _addDataScopeBinder(
          param,
          paramSpan,
          domain,
          positions,
          binderTypes,
          occurrences,
        );
        _walkExpr(domain, positions, binderTypes, idents, occurrences);
        _walkExpr(codomain, positions, binderTypes, idents, occurrences);
      case SLetKind(
        :final param,
        :final paramSpan,
        :final domain,
        :final bound,
        :final body,
      ):
        _addDataScopeBinder(
          param,
          paramSpan,
          domain,
          positions,
          binderTypes,
          occurrences,
        );
        if (domain != null) {
          _walkExpr(domain, positions, binderTypes, idents, occurrences);
        }
        _walkExpr(bound, positions, binderTypes, idents, occurrences);
        _walkExpr(body, positions, binderTypes, idents, occurrences);
      case SMatchKind(:final scrutinee, :final motive):
        _walkExpr(scrutinee, positions, binderTypes, idents, occurrences);
        if (motive != null) {
          _walkExpr(motive, positions, binderTypes, idents, occurrences);
        }
      case SQuotKind(:final carrier, :final relation):
        _walkExpr(carrier, positions, binderTypes, idents, occurrences);
        _walkExpr(relation, positions, binderTypes, idents, occurrences);
      case SQuotMkKind(:final arg):
        _walkExpr(arg, positions, binderTypes, idents, occurrences);
      case SQuotLiftKind(:final fn, :final proof):
        _walkExpr(fn, positions, binderTypes, idents, occurrences);
        _walkExpr(proof, positions, binderTypes, idents, occurrences);
      case SQuotSoundKind(:final proof):
        _walkExpr(proof, positions, binderTypes, idents, occurrences);
      case SQuotIndKind(:final proof):
        _walkExpr(proof, positions, binderTypes, idents, occurrences);
      case SIntersectionKind(:final constraints):
        for (final constraint in constraints) {
          _walkExpr(constraint, positions, binderTypes, idents, occurrences);
        }
      case SCalcKind(:final steps):
        for (final step in steps) {
          _walkExpr(step.lhs, positions, binderTypes, idents, occurrences);
          _walkExpr(step.rhs, positions, binderTypes, idents, occurrences);
          _walkExpr(step.proof, positions, binderTypes, idents, occurrences);
        }
      case STypeKind() || SPropKind() || SSPropKind() || SByKind():
        break;
    }
  }

  void _addDataScopeBinder(
    String? param,
    DoxaSpan paramSpan,
    SExpr? domain,
    Map<String, int> positions,
    Map<String, String> binderTypes,
    List<({String name, int start})> occurrences,
  ) {
    if (param == null || paramSpan.isSynthetic) return;
    positions[param] = paramSpan.start;
    occurrences.add((name: param, start: paramSpan.start));
    if (domain != null && !domain.span.isSynthetic) {
      binderTypes[param] = _documentText.substring(
        domain.span.start,
        domain.span.end,
      );
    }
  }

  DeclInfo? _declarationNamed(String name) {
    final declarations = _semantics?.declarations;
    if (declarations == null) return null;
    for (final declaration in declarations) {
      if (declaration.name == name) return declaration;
    }
    return null;
  }

  LspLocation _locationAt(int offset) {
    final pos = _positionIn(_documentText, offset);
    return LspLocation(
      uri: _documentUri,
      range: LspRange(
        start: LspPosition(line: pos.line - 1, character: pos.column - 1),
        end: LspPosition(line: pos.line - 1, character: pos.column - 1),
      ),
    );
  }

  LspLocation? _importedDefinitionAt(int offset) {
    final name = _wordAt(offset);
    if (name == null) return null;
    final importState = _cachedImports?.importState;
    final defFile = importState?.definitionFiles[name];
    final defSpan = importState?.definitionSpans[name];
    if (defFile == null || defSpan == null) return null;
    final defText = _sourceTextFor(defFile);
    if (defText == null) return null;
    final defOffset = _definitionNameOffset(defText, defSpan, name);
    final defPos = _positionIn(defText, defOffset);
    return LspLocation(
      uri: Uri.file(defFile).toString(),
      range: LspRange(
        start: LspPosition(line: defPos.line - 1, character: defPos.column - 1),
        end: LspPosition(
          line: defPos.line - 1,
          character: defPos.column - 1 + name.length,
        ),
      ),
    );
  }

  int _definitionNameOffset(String text, DoxaSpan span, String name) {
    final unqualifiedName = _unqualifiedName(name);
    final offset = text.indexOf(unqualifiedName, span.start);
    return offset >= span.start && offset < span.end ? offset : span.start;
  }

  ({int line, int column}) _positionIn(String text, int offset) =>
      SourceFile(filename: '', text: text).positionAt(offset);

  /// Extract the byte offset from LSP params (position object).
  int _offsetFromParams(Map<String, dynamic> params) {
    final position = params['position'] as Map<String, dynamic>;
    return _offsetInText(_documentText, position);
  }

  /// Resolve a byte offset to a 1-based (line, column) pair.
  ({int line, int column}) _positionAt(int offset) {
    final source = SourceFile(filename: '', text: _documentText);
    return source.positionAt(offset);
  }

  /// Build a result by extracting the offset from [params] and applying
  /// [builder], returning null when [builder] returns null.
  T? _buildResult<T>(
    Object? id,
    Map<String, dynamic> params,
    T? Function(int offset) builder,
  ) {
    if (_semantics == null) return null;
    final offset = _offsetFromParams(params);
    return builder(offset);
  }
}

/// Type-level scope of a data declaration as parsed from the document:
/// the declaration's own name positions (data name, ctor names, binder
/// names, innermost binder winning), the source slice of each binder's
/// annotated type, and every identifier occurrence inside the declared
/// types (including param constraints and ctor signatures).
final class _DataScope {
  final Map<String, int> namePositions;
  final Map<String, String> binderTypes;
  final List<({String name, int start})> identUses;
  final List<({String name, int start})> nameOccurrences;
  final SDataKind data;
  final DoxaSpan declSpan;

  const _DataScope({
    required this.namePositions,
    required this.binderTypes,
    required this.identUses,
    required this.nameOccurrences,
    required this.data,
    required this.declSpan,
  });
}
