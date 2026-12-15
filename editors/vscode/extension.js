const vscode = require('vscode');
const { LanguageClient } = require('vscode-languageclient/node');

let client = null;
let panel = null;
let reviewPanel = null;
let lastReview = null;

// Latest doxa/proofState payload per document uri. The server sends a
// full replacement after every check, so a payload is never patched.
const proofStateByUri = new Map();

function getServerCommand() {
  const config = vscode.workspace.getConfiguration('doxa');
  return config.get('server.path', 'doxa');
}

function createServerOptions(command) {
  return {
    run: {
      command,
      args: ['lsp'],
      options: { env: Object.assign({}, process.env) },
    },
    debug: {
      command,
      args: ['lsp'],
      options: { env: Object.assign({}, process.env) },
    },
  };
}

// True when position lies within span (inclusive of both ends so the
// cursor resting just after the block still shows its goals).
function spanContains(span, position) {
  const start = span.start;
  const end = span.end;
  if (position.line < start.line || position.line > end.line) {
    return false;
  }
  if (position.line === start.line && position.character < start.character) {
    return false;
  }
  if (position.line === end.line && position.character > end.character) {
    return false;
  }
  return true;
}

function spanSize(span) {
  return (span.end.line - span.start.line) * 100000 +
    (span.end.character - span.start.character);
}

// Innermost proof-state block containing the cursor, or null.
function blockAtPosition(payload, position) {
  let best = null;
  let bestSize = 0;
  for (const block of payload.blocks || []) {
    if (!spanContains(block.span, position)) {
      continue;
    }
    const size = spanSize(block.span);
    if (best === null || size < bestSize) {
      best = block;
      bestSize = size;
    }
  }
  return best;
}

function escapeHtml(text) {
  return String(text)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function goalHtml(goal, index) {
  const parts = [];
  const title = (goal.context || []).length > 0 && (goal.context || []).length;
  if (title !== null && title > 1) {
    parts.push(`<div class="goal-heading">goal ${index}</div>`);
  }
  for (const binder of goal.context || []) {
    parts.push(
      `<div class="binder">` +
        `<span class="name">${escapeHtml(binder.name)}</span>` +
        `<span class="type"> : ${escapeHtml(binder.type)}</span>` +
      `</div>`,
    );
  }
  parts.push('<div class="separator">&#8866;</div>');
  parts.push(`<div class="target">${escapeHtml(goal.target)}</div>`);
  return parts.join('\n');
}

function bodyHtml() {
  const editor = vscode.window.activeTextEditor;
  if (!editor || editor.document.languageId !== 'doxa') {
    return '<p class="empty">Open a .doxa file to see its proof state.</p>';
  }
  const payload = proofStateByUri.get(editor.document.uri.toString());
  if (!payload) {
    return '<p class="empty">Waiting for the language server to check this document.</p>';
  }
  const block = blockAtPosition(payload, editor.selection.active);
  if (!block) {
    return '<p class="empty">Place the cursor inside a <code>by { ... }</code> block to see its goals.</p>';
  }
  const goals = block.goals || [];
  if (block.solved || goals.length === 0) {
    return '<p class="solved">No goals.</p>';
  }
  const heading =
    goals.length === 1
      ? '<div class="goal-heading">1 goal</div>'
      : `<div class="goal-heading">${goals.length} goals</div>`;
  return (
    heading +
    goals
      .map((goal, index) =>
        `<div class="goal">${goalHtml(goal, index + 1)}</div>`)
      .join('\n')
  );
}

function renderPanel() {
  if (!panel) {
    return;
  }
  panel.webview.html = `<!DOCTYPE html>
<html>
<head>
<meta charset="utf-8">
<style>
  body {
    font-family: var(--vscode-editor-font-family, monospace);
    font-size: var(--vscode-editor-font-size, 13px);
    color: var(--vscode-editor-foreground);
    background: var(--vscode-editor-background);
    padding: 8px 12px;
  }
  .empty, .solved { color: var(--vscode-descriptionForeground); }
  .solved { color: var(--vscode-testing-iconPassed, #73c991); }
  .goal-heading {
    color: var(--vscode-descriptionForeground);
    font-family: var(--vscode-font-family, sans-serif);
    font-size: 11px;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    margin: 8px 0 4px 0;
  }
  .goal { margin-bottom: 12px; }
  .binder .name { color: var(--vscode-symbolIcon-variableForeground); }
  .binder .type { color: var(--vscode-descriptionForeground); }
  .separator {
    color: var(--vscode-descriptionForeground);
    margin: 2px 0;
  }
  .target { white-space: pre-wrap; }
  code {
    font-family: var(--vscode-editor-font-family, monospace);
    color: var(--vscode-editor-foreground);
  }
</style>
</head>
<body>
${bodyHtml()}
</body>
</html>`;
}

function showPanel() {
  if (panel) {
    panel.reveal(undefined, true);
    renderPanel();
    return;
  }
  panel = vscode.window.createWebviewPanel(
    'doxaProofState',
    'Doxa Proof State',
    { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true },
    { enableScripts: false, localResourceRoots: [] },
  );
  panel.onDidDispose(() => {
    panel = null;
  });
  renderPanel();
}

function outlineStepHtml(step) {
  const kind = step.kind || 'step';
  const name = escapeHtml(step.name || '');
  const type = step.type ? `: <code>${escapeHtml(step.type)}</code>` : '';
  const proof =
    step.proof && step.proof !== 'term'
      ? ` (${escapeHtml(step.proof)})`
      : '';
  return `<span class="step-kind">${escapeHtml(kind)}</span> ${name}${type}${proof}`;
}

function formatTacticBlock(block) {
  if (!block || typeof block !== 'object') {
    return 'unknown';
  }
  const kind = escapeHtml(block.kind || 'unknown');
  const span = block.span;
  if (!span || typeof span !== 'object') {
    return kind;
  }
  return `${kind} ${escapeHtml(span.start)}..${escapeHtml(span.end)}`;
}

function formatRecursion(recursion) {
  if (!recursion || typeof recursion !== 'object') {
    return 'none';
  }
  const parts = [];
  if (recursion.form === 'struct') {
    parts.push(`struct ${recursion.argument ?? '?'}`);
    parts.push(recursion.explicit ? 'explicit' : 'default');
  } else if (recursion.form === 'decreases') {
    parts.push('decreases');
    if (typeof recursion.measure === 'string') {
      parts.push(`measure ${recursion.measure}`);
    }
    const decreasingBy = recursion.decreasingBy;
    if (decreasingBy && typeof decreasingBy === 'object') {
      parts.push(
        `decreasing_by ${decreasingBy.start}..${decreasingBy.end}`,
      );
    }
    if (typeof recursion.encoding === 'string') {
      parts.push(`encoding ${recursion.encoding}`);
    }
    if (recursion.nestedMeasuredMatch === true) {
      parts.push('nested measured match');
    }
  } else {
    parts.push(`${recursion.form ?? 'unknown'}`);
  }
  if (typeof recursion.group === 'string') {
    parts.push(`group ${recursion.group}`);
    if (recursion.decreasingArg !== null && recursion.decreasingArg !== undefined) {
      parts.push(`decreasingArg ${recursion.decreasingArg}`);
    }
    if (recursion.arity !== null && recursion.arity !== undefined) {
      parts.push(`arity ${recursion.arity}`);
    }
  }
  return parts.join(', ');
}

function formatRestsOn(entry) {
  if (!entry || typeof entry !== 'object') {
    return 'unknown';
  }
  const id = escapeHtml(entry.id || 'unknown');
  const kinds = Array.isArray(entry.kinds)
    ? entry.kinds.map(escapeHtml).join(', ')
    : '';
  return `${id} (${kinds || '?'})`;
}

function reviewBodyHtml(result) {
  if (!result || !result.review) {
    return '<p class="empty">No review data. Place the cursor in a declaration and run the command again.</p>';
  }
  const review = result.review;
  const exportInfo = review.export || {};
  const parts = [];
  parts.push(`<div class="review-header">${escapeHtml(review.file || '')}</div>`);
  parts.push(
    `<div class="review-meta">fragment ${escapeHtml(review.fragment || '?')} \u00b7 ` +
      `${exportInfo.declarations ?? '?'} declarations</div>`,
  );
  if (result.saved === false) {
    parts.push(
      '<p class="warning">The document has unsaved changes. This review is ' +
        'for the saved file; save and run the command again to match the buffer.</p>',
    );
  }

  const declarations = review.declarations || [];
  for (const declaration of declarations) {
    parts.push('<div class="declaration">');
    parts.push(
      `<div class="declaration-heading">${escapeHtml(
        declaration.id || declaration.kind || 'declaration',
      )}</div>`,
    );
    const statement = declaration.statement || {};
    parts.push(
      `<div class="field"><span class="label">statement</span> ` +
        `<code>${escapeHtml(statement.type ?? 'unknown')}</code></div>`,
    );
    if (statement.hash) {
      parts.push(
        `<div class="field"><span class="label">hash</span> ` +
          `<code class="hash">${escapeHtml(statement.hash)}</code></div>`,
      );
    }
    const trust = declaration.trust || {};
    parts.push(
      '<div class="field"><span class="label">trust</span> ' +
        ['opaque', 'quotient', 'sprop', 'tacticBlockHeadline']
          .map(flag => `${escapeHtml(flag)} ${trust[flag] ? 'yes' : 'no'}`)
          .join(' \u00b7 ') +
        '</div>',
    );
    const tacticBlocks = declaration.tacticBlocks || [];
    parts.push(
      '<div class="field"><span class="label">tactic blocks</span> ' +
        (tacticBlocks.length
          ? tacticBlocks.map(formatTacticBlock).join(', ')
          : 'none') +
        '</div>',
    );
    parts.push(
      '<div class="field"><span class="label">recursion</span> ' +
        escapeHtml(formatRecursion(declaration.recursion)) +
        '</div>',
    );
    const restsOn = declaration.restsOn || [];
    parts.push(
      '<div class="field"><span class="label">restsOn</span> ' +
        (restsOn.length
          ? restsOn.map(formatRestsOn).join(', ')
          : 'none') +
        '</div>',
    );
    const dependencies = declaration.dependencies || [];
    parts.push(
      '<div class="field"><span class="label">dependencies</span> ' +
        (dependencies.length
          ? dependencies.map(escapeHtml).join(', ')
          : 'none') +
        '</div>',
    );
    const scc = declaration.scc;
    if (Array.isArray(scc) && scc.length > 0) {
      parts.push(
        `<div class="field"><span class="label">scc</span> ` +
          `${scc.map(escapeHtml).join(', ')}</div>`,
      );
    }
    if (declaration.group) {
      parts.push(
        `<div class="field"><span class="label">group</span> ` +
          `${escapeHtml(declaration.group)}</div>`,
      );
    }
    const outline = declaration.outline || {};
    const steps = outline.steps || [];
    if (steps.length > 0) {
      parts.push('<div class="field"><span class="label">outline</span></div>');
      parts.push('<ul class="outline">');
      for (const step of steps) {
        parts.push(`<li>${outlineStepHtml(step)}</li>`);
      }
      parts.push('</ul>');
    } else {
      parts.push('<div class="field"><span class="label">outline</span> none</div>');
    }
    parts.push('</div>');
  }

  const blocks = result.proofState || [];
  if (blocks.length === 0) {
    parts.push('<p class="empty">No goals at the cursor.</p>');
  } else {
    parts.push('<div class="declaration-heading">Goals</div>');
    for (const block of blocks) {
      const goals = block.goals || [];
      if (block.solved || goals.length === 0) {
        parts.push('<p class="solved">No goals.</p>');
      } else {
        const heading =
          goals.length === 1
            ? '<div class="goal-heading">1 goal</div>'
            : `<div class="goal-heading">${goals.length} goals</div>`;
        parts.push(heading);
        parts.push(
          goals
            .map(
              (goal, index) =>
                `<div class="goal">${goalHtml(goal, index + 1)}</div>`,
            )
            .join('\n'),
        );
      }
    }
  }

  const diff = review.diff || {};
  if (diff.status && diff.status !== 'skipped') {
    parts.push(
      `<div class="review-meta">diff: ${escapeHtml(diff.status)}</div>`,
    );
  }
  return parts.join('\n');
}

function renderReviewPanel() {
  if (!reviewPanel) {
    return;
  }
  reviewPanel.webview.html = `<!DOCTYPE html>
<html>
<head>
<meta charset="utf-8">
<style>
  body {
    font-family: var(--vscode-editor-font-family, monospace);
    font-size: var(--vscode-editor-font-size, 13px);
    color: var(--vscode-editor-foreground);
    background: var(--vscode-editor-background);
    padding: 8px 12px;
  }
  .empty, .review-meta { color: var(--vscode-descriptionForeground); }
  .warning { color: var(--vscode-editorWarning-foreground, #cca700); }
  .solved { color: var(--vscode-testing-iconPassed, #73c991); }
  .review-header { font-weight: 600; margin-bottom: 2px; }
  .declaration { margin: 12px 0 16px 0; }
  .declaration-heading {
    font-family: var(--vscode-font-family, sans-serif);
    font-size: 12px;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    color: var(--vscode-descriptionForeground);
    margin: 10px 0 4px 0;
  }
  .field { margin: 2px 0; }
  .label {
    display: inline-block;
    min-width: 88px;
    color: var(--vscode-descriptionForeground);
    font-family: var(--vscode-font-family, sans-serif);
    font-size: 11px;
  }
  .hash { word-break: break-all; }
  .outline { margin: 2px 0 2px 16px; padding: 0; }
  .outline li { margin: 1px 0; }
  .step-kind { color: var(--vscode-descriptionForeground); }
  code {
    font-family: var(--vscode-editor-font-family, monospace);
    color: var(--vscode-editor-foreground);
  }
  .goal-heading {
    color: var(--vscode-descriptionForeground);
    font-family: var(--vscode-font-family, sans-serif);
    font-size: 11px;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    margin: 8px 0 4px 0;
  }
  .goal { margin-bottom: 12px; }
  .binder .name { color: var(--vscode-symbolIcon-variableForeground); }
  .binder .type { color: var(--vscode-descriptionForeground); }
  .separator {
    color: var(--vscode-descriptionForeground);
    margin: 2px 0;
  }
  .target { white-space: pre-wrap; }
</style>
</head>
<body>
${reviewBodyHtml(lastReview)}
</body>
</html>`;
}

async function showReviewPanel() {
  const editor = vscode.window.activeTextEditor;
  if (!editor || editor.document.languageId !== 'doxa') {
    vscode.window.showInformationMessage(
      'Open a .doxa file to review its declarations.',
    );
    return;
  }
  // The review reads the saved file, so save the buffer first.
  if (editor.document.isDirty && typeof editor.document.save === 'function') {
    const saved = await editor.document.save();
    if (saved === false) {
      vscode.window.showErrorMessage(
        'Doxa review: the document could not be saved.',
      );
      return;
    }
  }
  if (!client) {
    vscode.window.showErrorMessage(
      'Doxa review: the language server is not running.',
    );
    return;
  }
  const params = {
    uri: editor.document.uri.toString(),
    position: {
      line: editor.selection.active.line,
      character: editor.selection.active.character,
    },
  };
  let result;
  try {
    result = await client.sendRequest('doxa/review', params);
  } catch (error) {
    const detail = error && error.message ? error.message : error;
    vscode.window.showErrorMessage(`Doxa review failed: ${detail}`);
    return;
  }
  lastReview = result;
  if (!reviewPanel) {
    reviewPanel = vscode.window.createWebviewPanel(
      'doxaReview',
      'Doxa Review',
      { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true },
      { enableScripts: false, localResourceRoots: [] },
    );
    reviewPanel.onDidDispose(() => {
      reviewPanel = null;
      lastReview = null;
    });
  } else {
    reviewPanel.reveal(undefined, true);
  }
  renderReviewPanel();
}

function activate(context) {
  const serverCommand = getServerCommand();

  const workspaceFolders = vscode.workspace.workspaceFolders;
  const fileEvents = workspaceFolders
    ? workspaceFolders.map(f =>
        vscode.workspace.createFileSystemWatcher(
          new vscode.RelativePattern(f, '**/*.doxa'),
        ))
    : [];

  const clientOptions = {
    documentSelector: [{ scheme: 'file', language: 'doxa' }],
    synchronize: { fileEvents },
  };

  client = new LanguageClient(
    'doxa-lsp',
    'Doxa Language Server',
    createServerOptions(serverCommand),
    clientOptions,
  );

  // Server-pushed proof state: one payload per document, replaced in
  // full after every check. No server round-trip happens on cursor
  // movement; the panel picks the block under the cursor locally.
  client.onNotification('doxa/proofState', params => {
    if (params && typeof params.uri === 'string') {
      proofStateByUri.set(params.uri, params);
      renderPanel();
    }
  });

  context.subscriptions.push(
    client,
    vscode.commands.registerCommand('doxa.proofState.show', showPanel),
    vscode.commands.registerCommand('doxa.review.show', showReviewPanel),
    vscode.window.onDidChangeTextEditorSelection(event => {
      if (panel && event.textEditor.document.languageId === 'doxa') {
        renderPanel();
      }
    }),
    vscode.window.onDidChangeActiveTextEditor(() => renderPanel()),
    vscode.workspace.onDidCloseTextDocument(document => {
      proofStateByUri.delete(document.uri.toString());
    }),
    vscode.workspace.onDidChangeConfiguration(event => {
      if (event.affectsConfiguration('doxa.server.path')) {
        vscode.window.showInformationMessage(
          'Restart the language server for the new Doxa server path to take effect.',
        );
      }
    }),
  );
  client.start();
}

function deactivate() {
  proofStateByUri.clear();
  lastReview = null;
  if (client) {
    return client.stop();
  }
}

module.exports = { activate, deactivate };
