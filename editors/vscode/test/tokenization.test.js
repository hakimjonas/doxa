const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');

const fixturePath = path.resolve(
  __dirname,
  '..',
  '..',
  'test-fixtures',
  'doxa-corpus.txt',
);
const grammarPath = path.resolve(
  __dirname,
  '..',
  'syntaxes',
  'doxa.tmLanguage.json',
);
const fixtureSha256 =
  '7cd85ed29ad81d0a2a0bcb76f4bd952221e45e2e2ada414252210aef0c6c9160';

function extractCorpus(text) {
  const lines = text.split('\n');
  const cases = [];
  let i = 0;
  while (i < lines.length) {
    if (lines[i] !== '==================') {
      i += 1;
      continue;
    }
    assert.equal(lines[i + 2], '==================', `header at line ${i + 1}`);
    const title = lines[i + 1];
    let j = i + 3;
    while (j < lines.length && lines[j] === '') j += 1;
    const codeLines = [];
    while (j < lines.length && lines[j] !== '---') {
      codeLines.push(lines[j]);
      j += 1;
    }
    assert.ok(j < lines.length, `missing --- after ${title}`);
    while (codeLines.length > 0 && codeLines[codeLines.length - 1] === '') {
      codeLines.pop();
    }
    cases.push({ title, code: codeLines.join('\n') });
    i = j + 1;
  }
  return cases;
}

function compileRule(def, repository, fallbackName) {
  if (def.include !== undefined) {
    assert.ok(def.include.startsWith('#'), `unsupported include ${def.include}`);
    const target = repository[def.include.slice(1)];
    assert.ok(target, `unknown include ${def.include}`);
    return compileDefinition(target, repository, fallbackName);
  }
  return compileDefinition(def, repository, fallbackName);
}

function compileDefinition(def, repository, fallbackName) {
  const name = def.name ?? fallbackName;
  if (def.patterns !== undefined && def.match === undefined && def.begin === undefined) {
    return def.patterns.flatMap(pattern => compileRule(pattern, repository, name));
  }
  if (def.match !== undefined) {
    return [{
      kind: 'match',
      name,
      regex: new RegExp(def.match, 'my'),
    }];
  }
  if (def.begin !== undefined) {
    return [{
      kind: 'beginEnd',
      name,
      beginRegex: new RegExp(def.begin, 'my'),
      endRegex: new RegExp(def.end, 'my'),
      inner: (def.patterns ?? []).flatMap(pattern =>
        compileRule(pattern, repository, name),
      ),
    }];
  }
  assert.fail(`unsupported grammar rule ${JSON.stringify(def)}`);
}

// Local evaluator of the TextMate grammar JSON. It applies the included
// patterns in order and handles `match` and `begin`/`end` rules. It uses
// JavaScript regular expressions and is not VS Code's vscode-textmate or
// Oniguruma engine.
function compileGrammar(grammar) {
  const repository = grammar.repository;
  return grammar.patterns.flatMap(pattern =>
    compileRule(pattern, repository, grammar.scopeName),
  );
}

function evaluate(grammar, text) {
  const rules = compileGrammar(grammar);
  const scopeName = grammar.scopeName;
  const tokens = [];
  let pos = 0;
  while (pos < text.length) {
    let matched = false;
    for (const rule of rules) {
      if (rule.kind === 'match') {
        rule.regex.lastIndex = pos;
        const match = rule.regex.exec(text);
        if (match !== null && match[0].length > 0) {
          tokens.push({
            start: pos,
            end: pos + match[0].length,
            scopes: [scopeName, rule.name],
          });
          pos += match[0].length;
          matched = true;
          break;
        }
        continue;
      }

      rule.beginRegex.lastIndex = pos;
      const begin = rule.beginRegex.exec(text);
      if (begin === null || begin[0].length === 0) continue;

      const tokenStart = pos;
      let innerPos = pos + begin[0].length;
      const innerMatches = [];
      let closed = false;
      while (innerPos <= text.length) {
        rule.endRegex.lastIndex = innerPos;
        const end = rule.endRegex.exec(text);
        if (end !== null && end.index === innerPos) {
          const endPos = innerPos + end[0].length;
          let segmentStart = tokenStart;
          for (const inner of innerMatches) {
            if (inner.start > segmentStart) {
              tokens.push({
                start: segmentStart,
                end: inner.start,
                scopes: [scopeName, rule.name],
              });
            }
            tokens.push({
              start: inner.start,
              end: inner.end,
              scopes: [scopeName, rule.name, inner.name],
            });
            segmentStart = inner.end;
          }
          if (endPos > segmentStart) {
            tokens.push({
              start: segmentStart,
              end: endPos,
              scopes: [scopeName, rule.name],
            });
          }
          pos = endPos;
          matched = true;
          closed = true;
          break;
        }

        let innerMatched = false;
        for (const inner of rule.inner) {
          assert.equal(inner.kind, 'match', 'nested begin/end is not used');
          inner.regex.lastIndex = innerPos;
          const match = inner.regex.exec(text);
          if (match !== null && match[0].length > 0) {
            innerMatches.push({
              start: innerPos,
              end: innerPos + match[0].length,
              name: inner.name,
            });
            innerPos += match[0].length;
            innerMatched = true;
            break;
          }
        }
        if (innerMatched) continue;
        if (innerPos === text.length) break;
        innerPos += 1;
      }

      if (!closed) {
        tokens.push({
          start: tokenStart,
          end: text.length,
          scopes: [scopeName, rule.name],
        });
        pos = text.length;
        matched = true;
      }
      break;
    }
    if (!matched) pos += 1;
  }
  return tokens;
}

function hasScope(token, scope) {
  return token.scopes.includes(scope);
}

function tokensWithScope(tokens, scope) {
  return tokens.filter(token => hasScope(token, scope));
}

function tokenText(text, token) {
  return text.slice(token.start, token.end);
}

function assertScopeText(grammar, text, scope, expected) {
  const tokens = evaluate(grammar, text);
  const matches = tokensWithScope(tokens, scope);
  assert.deepEqual(
    matches.map(token => tokenText(text, token)),
    expected,
    `${scope} tokens in ${JSON.stringify(text)}`,
  );
}

function runTokenizationTests() {
  const fixture = fs.readFileSync(fixturePath);
  assert.equal(
    crypto.createHash('sha256').update(fixture).digest('hex'),
    fixtureSha256,
  );
  const cases = extractCorpus(fixture.toString('utf8'));
  assert.equal(cases.length, 65);

  const grammar = JSON.parse(fs.readFileSync(grammarPath, 'utf8'));
  const byTitle = new Map(cases.map(entry => [entry.title, entry.code]));
  for (const entry of cases) {
    const tokens = evaluate(grammar, entry.code);
    for (const token of tokens) {
      assert.ok(token.start >= 0 && token.end <= entry.code.length);
      assert.ok(token.end > token.start);
    }
  }

  // Line comments and block comments. Block comments end at the first */,
  // matching the JetBrains visitor and diverging from the nesting Doxa parser.
  const lineComment = byTitle.get('line comment');
  assert.equal(lineComment, '// line comment\nval x := zero');
  assertScopeText(grammar, lineComment, 'comment.line.double-slash.doxa', [
    '// line comment',
  ]);
  assertScopeText(grammar, lineComment, 'keyword.control.doxa', ['val']);

  const inlineNested = byTitle.get('inline nested block comment');
  assertScopeText(grammar, inlineNested, 'comment.block.doxa', [
    '/* trailing /* nested */',
  ]);
  const nestedBlock = byTitle.get('nested block comments');
  assertScopeText(grammar, nestedBlock, 'comment.block.doxa', [
    '/* outer /* inner */',
  ]);

  // Strings, keywords, numbers, types, and builtins from corpus inputs.
  const plainImport = byTitle.get('plain import');
  assert.equal(plainImport, 'import "nat.doxa"');
  assertScopeText(grammar, plainImport, 'string.quoted.double.doxa', [
    '"nat.doxa"',
  ]);
  assertScopeText(grammar, plainImport, 'keyword.control.doxa', ['import']);

  const valWithType = byTitle.get('val declaration with type');
  assertScopeText(grammar, valWithType, 'keyword.control.doxa', ['val']);
  assertScopeText(grammar, valWithType, 'keyword.operator.definition.doxa', [
    ':=',
  ]);

  const levelExpression = byTitle.get('level expressions');
  assert.ok(
    tokensWithScope(
      evaluate(grammar, levelExpression),
      'constant.numeric.doxa',
    ).some(token => tokenText(levelExpression, token) === '5'),
  );

  assertScopeText(grammar, byTitle.get('Prop sort'), 'entity.name.type.doxa', [
    'Prop',
  ]);
  assertScopeText(grammar, byTitle.get('SProp sort'), 'entity.name.type.doxa', [
    'SProp',
  ]);
  assertScopeText(
    grammar,
    byTitle.get('universe level'),
    'entity.name.type.doxa',
    ['Type', 'Type'],
  );

  const quotient = byTitle.get('quotient and mk');
  assertScopeText(grammar, quotient, 'support.type.doxa', ['Quot']);
  assertScopeText(grammar, quotient, 'support.function.doxa', ['mk']);
  assertScopeText(grammar, byTitle.get('lift expression'), 'support.function.doxa', [
    'lift',
  ]);
  assertScopeText(grammar, byTitle.get('theorem with direct proof'), 'support.function.doxa', [
    'refl',
  ]);

  // Arrow, arithmetic, and definition operators from corpus inputs.
  assertScopeText(
    grammar,
    byTitle.get('right-associative arrows'),
    'keyword.operator.arrow.doxa',
    ['->', '->'],
  );
  assertScopeText(
    grammar,
    byTitle.get('append notation'),
    'keyword.operator.arithmetic.doxa',
    ['++', '++'],
  );
  assertScopeText(
    grammar,
    byTitle.get('definition separator'),
    'keyword.operator.definition.doxa',
    [':='],
  );
  assertScopeText(
    grammar,
    byTitle.get('equality type'),
    'keyword.operator.definition.doxa',
    ['=', ':='],
  );
  assertScopeText(
    grammar,
    byTitle.get('match expression'),
    'keyword.operator.arrow.doxa',
    ['=>', '=>'],
  );

  // The pinned corpus has no <= or == input. These examples check the grammar
  // rule without asserting that chained relations parse in Doxa.
  assertScopeText(grammar, 'a <= b', 'keyword.operator.comparison.doxa', ['<=']);
  assertScopeText(grammar, 'a == b', 'keyword.operator.comparison.doxa', ['==']);

  // No keyword, operator, or number token overlaps a comment or string range.
  const guardedScopes = new Set([
    'keyword.control.doxa',
    'keyword.operator.arrow.doxa',
    'keyword.operator.comparison.doxa',
    'keyword.operator.arithmetic.doxa',
    'keyword.operator.definition.doxa',
    'constant.numeric.doxa',
  ]);
  const shieldScopes = new Set([
    'comment.block.doxa',
    'comment.line.double-slash.doxa',
    'string.quoted.double.doxa',
  ]);
  for (const entry of cases) {
    const tokens = evaluate(grammar, entry.code);
    const shields = tokens.filter(token =>
      token.scopes.some(scope => shieldScopes.has(scope)),
    );
    const guarded = tokens.filter(token =>
      token.scopes.some(scope => guardedScopes.has(scope)),
    );
    for (const token of guarded) {
      for (const shield of shields) {
        const overlaps = token.start < shield.end && shield.start < token.end;
        assert.ok(
          !overlaps,
          `token ${JSON.stringify(tokenText(entry.code, token))} overlaps ` +
            `${JSON.stringify(tokenText(entry.code, shield))} in ${entry.title}`,
        );
      }
    }
  }

  console.log(
    `TextMate tokenization harness: ${cases.length} corpus cases passed`,
  );
}

module.exports = { runTokenizationTests, evaluate, extractCorpus };
