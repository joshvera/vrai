// Drives the write-behind cache from tests/drive/cache.spock in spock_trace (F0022).
// Run: SPOCK_BIN=... node --test cache.test.ts

import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { Cache, type Fault } from "./cache.ts";
import { type Adapter, DriveFailure, drive, took } from "./spock-drive.ts";

const SPEC = fileURLToPath(new URL("../../../crates/spock_trace/tests/drive/cache.spock", import.meta.url));
const KEYS = ["a", "b", "c"];

/** One method per input the model gives, and an observation: no log in the cache. */
function adapter(cache: Cache): Adapter {
  return {
    apply(action, args) {
      if (action === "State::put") cache.put(args[0] as string, args[1] as string);
      if (action === "State::flush") cache.flush();
      return took();
    },
    observe() {
      const read = (m: Map<string, string>) =>
        Object.fromEntries(KEYS.map((k) => [k, m.get(k) ?? null]));
      return { durable: read(cache.disk), pending: read(cache.held) };
    },
  };
}

const seeds = { start: 0, end: 100 };
const background = (fault?: Fault) =>
  drive(SPEC, "background", () => adapter(new Cache(2, fault)), { seeds, steps: 20 });
const hook = (fault?: Fault) =>
  drive(SPEC, "hook", () => adapter(new Cache(undefined, fault)), { seeds, steps: 20 });

test("write-backs on its own match hidden steps", async () => {
  const driven = await background();
  assert.equal(driven.seedsRun, 100);
  assert.equal(driven.taken["State::put"], 2000);
});

test("a write-back that loses the value diverges", async () => {
  await assert.rejects(background("write_back_loses"), (e: unknown) =>
    e instanceof DriveFailure && e.why === "diverged");
});

test("write-backs on flush match the hook", async () => {
  assert.ok(((await hook()).taken["State::flush"] ?? 0) > 0);
});

test("a flush that skips a key diverges", async () => {
  await assert.rejects(hook("flush_skips_last"), (e: unknown) =>
    e instanceof DriveFailure && e.why === "diverged" && e.inputs.at(-1)?.action === "State::flush");
});
