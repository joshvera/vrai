import { describe, expect, test } from 'bun:test';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { builtins, keywords, punctuation, root, types } from '../scripts/generate';

// The Tree-sitter grammar's literal tokens, read from its generated grammar.json so that a
// grammar.js edit without `tree-sitter generate` can't pass either.
const grammarDir = resolve(root, 'tree-sitter-spock');
const grammar: unknown = JSON.parse(readFileSync(resolve(grammarDir, 'src/grammar.json'), 'utf8'));
const highlights = readFileSync(resolve(grammarDir, 'queries/highlights.scm'), 'utf8');

// Words the grammar reads only in one place, which the lexer leaves as names: `refines = [..]`
// and `via` in a model, `random x in S { .. }` and `sum x in S { .. }`, and top-level `test`
// (parser.rs `model_item`, `refinement`, `primary`, `test_item`).
const contextual = ['effect', 'law', 'random', 'refines', 'sum', 'test', 'via'];
// Tokens the lexer makes of two: adjacent `<` `<` and `>` `>` shift (parser.rs `infix`).
// `//` starts a line comment, which the lexer skips.
const composed = ['<<', '>>', '//'];

const isRule = (node: unknown): node is Record<string, unknown> =>
  typeof node === 'object' && node !== null && !Array.isArray(node);

function literals(node: unknown, out = new Set<string>()): Set<string> {
  if (Array.isArray(node)) for (const item of node) literals(item, out);
  else if (isRule(node)) {
    const rule = node;
    if (rule.type === 'STRING' && typeof rule.value === 'string') out.add(rule.value);
    // `alias($.identifier, 'random')`: an anonymous node named by a word.
    if (rule.type === 'ALIAS' && rule.named === false && typeof rule.value === 'string') out.add(rule.value);
    for (const value of Object.values(rule)) literals(value, out);
  }
  return out;
}

const tokens = [...literals(grammar)];
const isWord = (token: string) => /^[A-Za-z_][A-Za-z0-9_]*$/.test(token) && token !== '_';
const byText = (a: string, b: string) => a < b ? -1 : a > b ? 1 : 0;
const sorted = (values: Iterable<string>) => [...new Set(values)].sort(byText);

/** The names after `(#any-of? @capture` in highlights.scm, each list as written. */
function anyOf(capture: string): string[][] {
  const lists = [...highlights.matchAll(new RegExp(`#(?:not-)?any-of\\? @${capture.replace('.', '\\.')}\\s([^)]*)\\)`, 'g'))];
  return lists.map(m => [...m[1].matchAll(/"([^"]+)"/g)].map(n => n[1]));
}

describe('Tree-sitter grammar', () => {
  test("its keywords are the lexer's, and the contextual words", () => {
    expect(sorted(tokens.filter(isWord))).toEqual(sorted([...keywords, ...contextual]));
    for (const word of contextual) expect(keywords).not.toContain(word);
  });

  test("it reserves the lexer's keywords and no other word", () => {
    const reserved = isRule(grammar) && isRule(grammar.reserved) ? grammar.reserved.global : undefined;
    expect(sorted(literals(reserved))).toEqual(sorted(keywords));
  });

  test("its scanner's keywords, which never name a sum's binder, are the lexer's", () => {
    const scanner = readFileSync(resolve(grammarDir, 'src/scanner.c'), 'utf8');
    const table = /static const char \*const keywords\[\] = \{([^}]*)\}/.exec(scanner)?.[1];
    expect(table).toBeDefined();
    expect(sorted([...(table ?? '').matchAll(/"([^"]+)"/g)].map(m => m[1]))).toEqual(sorted(keywords));
  });

  test("its punctuation is the lexer's", () => {
    expect(sorted(tokens.filter(t => !isWord(t)))).toEqual(sorted([...punctuation, ...composed]));
  });

  test('each constructor declaration has exactly one highlight', () => {
    const source = 'type E = | A | None | Some\n';
    // Inspect raw captures before an editor chooses between overlapping highlights.
    const output = execFileSync('tree-sitter', ['query', 'queries/highlights.scm'], {
      cwd: grammarDir, input: source, encoding: 'utf8',
    });
    const captures = [...output.matchAll(/capture: \d+ - ([\w.]+), start: \(0, (\d+)\), end: \(0, (\d+)\)/g)];
    for (const name of ['A', 'None', 'Some']) {
      const groups = captures
        .filter(([, , start, end]) => source.slice(Number(start), Number(end)) === name)
        .map(([, group]) => group);
      expect(groups, name).toEqual([name === 'A' ? 'constructor' : 'constant.builtin']);
    }
  });

  test('highlights every keyword', () => {
    for (const word of [...keywords, ...contextual]) {
      if (['true', 'false', 'self'].includes(word)) continue; // (boolean_literal) and (self)
      expect(highlights, word).toContain(`"${word}"`);
    }
  });

  test('highlights the builtin types and temporal functions that the other editors do', () => {
    for (const [capture, names] of [['type', types], ['type.builtin', types], ['function.builtin', builtins],
      ['function.call', builtins]] as const) {
      const lists = anyOf(capture);
      expect(lists.length, capture).toBeGreaterThan(0);
      for (const list of lists) expect(sorted(list), capture).toEqual(sorted(names));
    }
  });
});
