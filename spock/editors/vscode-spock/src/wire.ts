import { createHash } from 'node:crypto';

/** JSON with integers kept exact: spock's Int is an i64, which a double cannot hold. */
export type Json = null | boolean | number | bigint | string | Json[] | { [key: string]: Json };
export type JsonObject = { [key: string]: Json };

export function isObject(value: Json | undefined): value is JsonObject {
  return typeof value === 'object' && value !== null && !Array.isArray(value);
}

/** An integer small enough to be exact as a number (versions, offsets, indexes). */
export function smallInt(value: Json | undefined): number | undefined {
  if (typeof value === 'bigint') return value >= 0n && value <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(value) : undefined;
  return undefined;
}

const NUMBER = /-?(?:0|[1-9]\d*)(\.\d+)?([eE][+-]?\d+)?/y;

/** Strict JSON parse whose integer literals are bigint. Undefined for anything that is not one JSON document. */
export function parseJson(source: string): Json | undefined {
  let at = 0;
  const skip = (): void => {
    while (at < source.length && ' \t\n\r'.includes(source.charAt(at))) at++;
  };
  const string = (): string | undefined => {
    const start = at;
    at++;
    while (at < source.length && source.charAt(at) !== '"') at += source.charAt(at) === '\\' ? 2 : 1;
    if (at >= source.length) return undefined;
    at++;
    try {
      const parsed: unknown = JSON.parse(source.slice(start, at));
      return typeof parsed === 'string' ? parsed : undefined;
    } catch {
      return undefined;
    }
  };
  const value = (depth: number): Json | undefined => {
    skip();
    if (depth > 64 || at >= source.length) return undefined;
    const c = source.charAt(at);
    if (c === '"') return string();
    if (c === '[') {
      at++;
      const items: Json[] = [];
      skip();
      if (source.charAt(at) === ']') return (at++, items);
      for (;;) {
        const item = value(depth + 1);
        if (item === undefined) return undefined;
        items.push(item);
        skip();
        const next = source.charAt(at++);
        if (next === ']') return items;
        if (next !== ',') return undefined;
      }
    }
    if (c === '{') {
      at++;
      const entries = new Map<string, Json>();
      skip();
      if (source.charAt(at) === '}') return (at++, {});
      for (;;) {
        skip();
        if (source.charAt(at) !== '"') return undefined;
        const key = string();
        skip();
        if (key === undefined || source.charAt(at++) !== ':') return undefined;
        const item = value(depth + 1);
        if (item === undefined) return undefined;
        if (entries.has(key)) return undefined;
        entries.set(key, item);
        skip();
        const next = source.charAt(at++);
        if (next === '}') return Object.fromEntries(entries);
        if (next !== ',') return undefined;
      }
    }
    const words: [string, boolean | null][] = [['true', true], ['false', false], ['null', null]];
    for (const [word, literal] of words) {
      if (source.startsWith(word, at)) return (at += word.length, literal);
    }
    NUMBER.lastIndex = at;
    const match = NUMBER.exec(source);
    if (match === null) return undefined;
    at += match[0].length;
    return match[1] === undefined && match[2] === undefined ? BigInt(match[0]) : Number(match[0]);
  };
  const parsed = value(0);
  skip();
  return at === source.length ? parsed : undefined;
}

export function text(value: Json | undefined): string | undefined {
  return typeof value === 'string' ? value : undefined;
}

export function sha256(bytes: Uint8Array | string): string {
  return createHash('sha256').update(bytes).digest('hex');
}
