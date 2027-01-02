const assert = require('node:assert/strict');
const fs = require('node:fs');
const Module = require('node:module');
const path = require('node:path');
const { runTokenizationTests } = require('./tokenization.test.js');

const extensionPath = path.resolve(__dirname, '..', 'extension.js');

function loadExtension({ serverPath, workspaceFolders }) {
  const watchers = [];
  const clients = [];
  const commands = [];
  const notifications = [];
  const panels = [];
  const selectionHandlers = [];
  const messages = [];
  const vscode = {
    commands: {
      registerCommand: (command, handler) => {
        commands.push({ command, handler });
        return { command, handler };
      },
    },
    window: {
      createWebviewPanel: (viewType, title, showOptions, options) => {
        const panel = {
          viewType,
          title,
          showOptions,
          options,
          html: '',
          visible: true,
          revealed: false,
          webview: {},
          onDidDispose(handler) {
            this.disposeHandler = handler;
          },
          reveal(_column, preserveFocus) {
            this.revealed = true;
            this.preserveFocus = preserveFocus;
          },
          dispose() {
            if (this.disposeHandler) this.disposeHandler();
          },
        };
        panels.push(panel);
        return panel;
      },
      onDidChangeTextEditorSelection: handler => {
        selectionHandlers.push(handler);
        return { handler };
      },
      onDidChangeActiveTextEditor: handler => ({ handler }),
      showInformationMessage: message => {
        messages.push({ kind: 'info', message });
        return Promise.resolve();
      },
      showErrorMessage: message => {
        messages.push({ kind: 'error', message });
        return Promise.resolve();
      },
    },
    workspace: {
      getConfiguration: section => {
        assert.equal(section, 'doxa');
        return { get: () => serverPath };
      },
      workspaceFolders,
      createFileSystemWatcher: pattern => {
        const watcher = { pattern };
        watchers.push(watcher);
        return watcher;
      },
      onDidCloseTextDocument: handler => ({ handler }),
      onDidChangeConfiguration: handler => ({ handler }),
    },
    RelativePattern: class RelativePattern {
      constructor(folder, glob) {
        this.folder = folder;
        this.glob = glob;
      }
    },
    ViewColumn: { Beside: 2 },
  };
  class LanguageClient {
    constructor(...args) {
      this.args = args;
      this.notificationHandlers = new Map();
      this.requests = [];
      this.reviewResult = null;
      clients.push(this);
    }

    onNotification(method, handler) {
      this.notificationHandlers.set(method, handler);
      notifications.push({ method, handler });
    }

    async sendRequest(method, params) {
      this.requests.push({ method, params });
      return this.reviewResult;
    }

    start() {
      this.started = true;
    }

    stop() {
      this.stopped = true;
      return Promise.resolve();
    }
  }

  const originalLoad = Module._load;
  Module._load = (request, parent, isMain) => {
    if (request === 'vscode') return vscode;
    if (request === 'vscode-languageclient/node') return { LanguageClient };
    return originalLoad(request, parent, isMain);
  };
  delete require.cache[extensionPath];
  try {
    return {
      extension: require(extensionPath),
      clients,
      watchers,
      commands,
      notifications,
      panels,
      selectionHandlers,
      messages,
      vscode,
    };
  } finally {
    Module._load = originalLoad;
  }
}

async function main() {
  // The grammar scopes the six surface operators, and the operator rule
  // is included after the keyword rule so comments and strings stay first.
  const grammar = JSON.parse(
    fs.readFileSync(
      path.resolve(__dirname, '..', 'syntaxes', 'doxa.tmLanguage.json'),
      'utf8',
    ),
  );
  const includes = grammar.patterns.map(entry => entry.include);
  const keywordIndex = includes.indexOf('#keywords');
  assert.notEqual(keywordIndex, -1);
  assert.equal(includes.indexOf('#operators'), keywordIndex + 1);
  const operatorMatch = new RegExp(
    grammar.repository.operators.patterns
      .map(pattern => pattern.match)
      .join('|'),
  );
  for (const operator of ['->', '=>', '<=', '==', '+', '*']) {
    assert.match(operator, operatorMatch);
  }

  const folders = [{ uri: 'file:///workspace' }];
  const loaded = loadExtension({
    serverPath: '/opt/doxa',
    workspaceFolders: folders,
  });
  const { extension, clients, watchers, commands, notifications, panels } =
    loaded;
  const context = { subscriptions: [] };

  extension.activate(context);

  assert.equal(clients.length, 1);
  assert.equal(clients[0].started, true);
  assert.deepEqual(clients[0].args[1], 'Doxa Language Server');
  assert.equal(clients[0].args[2].run.command, '/opt/doxa');
  assert.deepEqual(clients[0].args[2].run.args, ['lsp']);
  assert.deepEqual(clients[0].args[3].documentSelector, [
    { scheme: 'file', language: 'doxa' },
  ]);
  assert.equal(watchers.length, 1);
  assert.equal(watchers[0].pattern.folder, folders[0]);
  assert.equal(watchers[0].pattern.glob, '**/*.doxa');
  assert.equal(context.subscriptions[0], clients[0]);
  assert.equal(context.subscriptions.length, 7);

  // The proof-state and review commands are registered.
  assert.equal(commands.length, 2);
  const proofStateCommand = commands.find(c => c.command === 'doxa.proofState.show');
  const reviewCommand = commands.find(c => c.command === 'doxa.review.show');
  assert.ok(proofStateCommand);
  assert.ok(reviewCommand);

  proofStateCommand.handler();
  assert.equal(panels.length, 1);
  assert.equal(panels[0].viewType, 'doxaProofState');
  assert.equal(panels[0].title, 'Doxa Proof State');

  // The client consumes the server's doxa/proofState notification.
  assert.equal(notifications.length, 1);
  assert.equal(notifications[0].method, 'doxa/proofState');

  // A payload for the active document re-renders the panel with goals.
  const params = {
    uri: 'file:///workspace/proof.doxa',
    version: 3,
    blocks: [
      {
        span: {
          start: { line: 0, character: 30 },
          end: { line: 0, character: 44 },
        },
        solved: false,
        goals: [
          {
            context: [{ name: 'n', type: 'Nat' }],
            target: 'Eq Nat (plus zero n) n',
          },
        ],
      },
    ],
  };
  const fakeEditor = {
    document: {
      uri: { toString: () => params.uri },
      languageId: 'doxa',
      isDirty: false,
      save: async () => true,
    },
    selection: { active: { line: 0, character: 35 } },
  };
  loaded.vscode.window.activeTextEditor = fakeEditor;
  notifications[0].handler(params);
  assert.match(panels[0].webview.html, /<span class="name">n<\/span>/);
  assert.match(panels[0].webview.html, / : Nat<\/span>/);
  assert.match(panels[0].webview.html, /Eq Nat \(plus zero n\) n/);

  // A cursor outside every block renders the neutral empty state.
  fakeEditor.selection.active = { line: 0, character: 5 };
  loaded.selectionHandlers[0]({ textEditor: fakeEditor });
  assert.match(panels[0].webview.html, /Place the cursor inside/);

  // HTML-escaped types cannot inject markup.
  fakeEditor.selection.active = { line: 0, character: 35 };
  notifications[0].handler({
    ...params,
    blocks: [
      {
        ...params.blocks[0],
        goals: [{ context: [], target: '<script>alert(1)</script>' }],
      },
    ],
  });
  loaded.selectionHandlers[0]({ textEditor: fakeEditor });
  assert.ok(!panels[0].webview.html.includes('<script>alert(1)'));
  assert.match(panels[0].webview.html, /&lt;script&gt;/);

  // A solved block renders the closed state.
  notifications[0].handler({
    ...params,
    blocks: [{ ...params.blocks[0], solved: true, goals: [] }],
  });
  loaded.selectionHandlers[0]({ textEditor: fakeEditor });
  assert.match(panels[0].webview.html, /No goals\./);

  // The review command asks the server for the declaration at the cursor
  // and renders the review data plus the goals from the same response.
  const reviewResult = {
    saved: true,
    selected: {
      name: 'id',
      kind: 'val',
      span: {
        start: { line: 0, character: 26 },
        end: { line: 0, character: 60 },
      },
    },
    review: {
      formatVersion: 1,
      file: params.uri,
      fragment: 'review-v1',
      export: { declarations: 4 },
      audit: { source: 'skipped', findings: null, reason: 'registry not found' },
      declarations: [
        {
          id: 'proof/id',
          kind: 'val',
          statement: {
            type: '(A: Type) -> A -> A',
            hash: 'a'.repeat(64),
          },
          dependencies: ['doxa_stdlib/stdlib/prelude/Eq'],
          scc: null,
          group: null,
          trust: {
            opaque: false,
            quotient: false,
            sprop: false,
            tacticBlockHeadline: true,
          },
          tacticBlocks: [
            {
              kind: 'headline',
              span: { start: 36, end: 60 },
            },
          ],
          recursion: {
            form: 'struct',
            argument: 'n',
            explicit: false,
            group: 'proof/group/id',
            decreasingArg: 0,
            arity: 1,
          },
          restsOn: [
            {
              id: 'proof/helper',
              kinds: ['tacticBlock', 'decreasingBy'],
            },
          ],
          outline: {
            source: 'source',
            steps: [
              { kind: 'have', name: 'hRefl', type: 'Eq A x x', proof: 'term' },
            ],
          },
        },
        {
          id: 'proof/subMeasure',
          kind: 'fun',
          statement: {
            type: '(m: Nat) -> Nat',
            hash: 'b'.repeat(64),
          },
          dependencies: ['doxa_stdlib/stdlib/nat/Nat'],
          scc: null,
          group: null,
          trust: {
            opaque: false,
            quotient: false,
            sprop: false,
            tacticBlockHeadline: false,
          },
          tacticBlocks: [
            {
              kind: 'decreasing_by',
              span: { start: 10, end: 20 },
            },
          ],
          recursion: {
            form: 'decreases',
            argument: null,
            explicit: null,
            measure: 'sub m (succ zero)',
            decreasingBy: { start: 10, end: 20 },
            encoding: 'acc-rect',
            nestedMeasuredMatch: true,
            group: null,
            decreasingArg: null,
            arity: null,
          },
          restsOn: [],
          outline: { source: 'none', steps: [] },
        },
      ],
      diff: { status: 'present' },
    },
    proofState: [
      {
        span: {
          start: { line: 0, character: 30 },
          end: { line: 0, character: 44 },
        },
        solved: false,
        goals: [
          {
            context: [{ name: 'A', type: 'Type' }],
            target: 'A -> A',
          },
        ],
      },
    ],
  };
  clients[0].reviewResult = reviewResult;
  await reviewCommand.handler();

  const reviewPanel = panels.find(p => p.viewType === 'doxaReview');
  assert.ok(reviewPanel);
  assert.equal(reviewPanel.title, 'Doxa Review');
  assert.equal(clients[0].requests.length, 1);
  assert.equal(clients[0].requests[0].method, 'doxa/review');
  assert.deepEqual(clients[0].requests[0].params, {
    uri: params.uri,
    position: { line: 0, character: 35 },
  });
  assert.match(reviewPanel.webview.html, /\(A: Type\) -&gt; A -&gt; A/);
  assert.match(reviewPanel.webview.html, /hRefl/);
  assert.match(reviewPanel.webview.html, /doxa_stdlib\/stdlib\/prelude\/Eq/);
  assert.match(reviewPanel.webview.html, /tacticBlockHeadline yes/);
  assert.match(reviewPanel.webview.html, /headline 36\.\.60/);
  assert.match(reviewPanel.webview.html, /struct n, default/);
  assert.match(reviewPanel.webview.html, /proof\/helper \(tacticBlock, decreasingBy\)/);
  assert.match(reviewPanel.webview.html, /encoding acc-rect, nested measured match/);
  assert.match(reviewPanel.webview.html, /diff: present/);
  assert.match(reviewPanel.webview.html, /<span class="name">A<\/span>/);
  assert.match(reviewPanel.webview.html, /A -&gt; A/);

  await extension.deactivate();
  assert.equal(clients[0].stopped, true);
}

main()
  .then(runTokenizationTests)
  .catch(error => {
  console.error(error);
  process.exitCode = 1;
});
