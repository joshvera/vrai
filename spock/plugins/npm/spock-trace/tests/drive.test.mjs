// `drive`: the write-behind cache in drive-cache.mjs against the models of
// crates/spock_trace/tests/drive/cache.spock (F0022). Needs SPOCK_BIN or `spock` on the PATH.

import assert from "node:assert/strict";
import { resolve } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  DriveFailure,
  SpockConformanceError,
  drive,
  getActiveRecorder,
  took,
  unsupported,
} from "../dist/esm/index.js";
import { Cache } from "./drive-cache.mjs";

const __dirname = fileURLToPath(new URL(".", import.meta.url));
const SPEC = resolve(__dirname, "../../../..", "crates/spock_trace/tests/drive/cache.spock");
const KEYS = ["a", "b", "c"];

/** One method per input the model gives, and an observation: no log in the cache. */
function adapter(cache) {
  return {
    apply(action, args) {
      if (action === "State::put") cache.put(args[0], args[1]);
      if (action === "State::flush") cache.flush();
      return took();
    },
    observe() {
      const read = (m) => Object.fromEntries(KEYS.map((k) => [k, m.get(k) ?? null]));
      return { durable: read(cache.disk), pending: read(cache.held) };
    },
  };
}

/** Reports each write-back it makes during a call on the active recorder, as a listener in
 * the system would. */
function reporting(cache) {
  const inner = adapter(cache);
  const writes = cache.writeBackOldest.bind(cache);
  cache.writeBackOldest = () => {
    writes();
    getActiveRecorder()?.observe(inner.observe());
  };
  return inner;
}

const seeds = { start: 0, end: 100 };
const background = (fault) =>
  drive(SPEC, () => adapter(new Cache(2, fault)), { model: "background", seeds });
const hook = (fault) =>
  drive(SPEC, () => adapter(new Cache(undefined, fault)), { model: "hook", seeds });

test("write-backs on its own match hidden steps", async () => {
  const report = await background();
  assert.equal(report.seedsRun, 100);
  assert.equal(report.taken["State::put"], 2000);
});

test("a write-back that loses the value diverges", async () => {
  await assert.rejects(background("write_back_loses"), (e) =>
    e instanceof DriveFailure && e.failure === "conformance");
});

test("write-backs on flush match the hook", async () => {
  assert.ok(((await hook()).taken["State::flush"] ?? 0) > 0);
});

test("a flush that skips a key diverges", async () => {
  await assert.rejects(hook("flush_skips_last"), (e) =>
    e instanceof DriveFailure && e.failure === "conformance" && e.inputs.at(-1)?.action === "State::flush");
});

test("a failure is a conformance error with the report", async () => {
  await assert.rejects(hook("flush_skips_last"), (e) =>
    e instanceof SpockConformanceError && e.report.outcome.kind === "diverges" &&
      e.trace.trim().split("\n").length === e.report.states);
});

test("coverage gates cover every action and field", async () => {
  const coverage = { requireAllActions: true, requireAllFields: true, maxStutters: 0 };
  await drive(SPEC, () => adapter(new Cache()), { model: "hook", seeds: { start: 0, end: 20 }, coverage });
});

test("a missing action fails the coverage gate", async () => {
  const putsOnly = () => {
    const inner = adapter(new Cache());
    return { ...inner, apply: (a, args) => (a === "State::flush" ? unsupported("no flush") : inner.apply(a, args)) };
  };
  await assert.rejects(
    drive(SPEC, putsOnly, { model: "hook", seeds: { start: 0, end: 5 }, coverage: { requireAllActions: true } }),
    (e) => e instanceof DriveFailure && e.failure === "coverage" && e.message.includes("State::flush"));
});

test("a hidden step seen during a call conforms", async () => {
  await drive(SPEC, () => reporting(new Cache(2)), { model: "background", seeds: { start: 0, end: 50 } });
});

test("a state seen during a call that no behavior passes through fails", async () => {
  await assert.rejects(
    drive(SPEC, () => reporting(new Cache()), { model: "hook", seeds: { start: 0, end: 20 } }),
    (e) => e instanceof DriveFailure && e.failure === "conformance" &&
      e.message.includes("seen during State::flush"));
});

/** Its listeners see a put publish every held-back write to disk, which the put then takes
 * back: each state is the model's (a flush, then the put from before it), but the second
 * doesn't follow from the first, as durable writes stay durable. */
function retracts(cache) {
  const inner = adapter(cache);
  return {
    ...inner,
    apply(action, args) {
      if (action === "State::put") {
        const now = inner.observe();
        const durable = Object.fromEntries(KEYS.map((k) => [k, now.pending[k] ?? now.durable[k]]));
        getActiveRecorder()?.observe({ durable, pending: Object.fromEntries(KEYS.map((k) => [k, null])) });
      }
      return inner.apply(action, args);
    },
  };
}

test("a state after the call that doesn't follow from those seen during it fails", async () => {
  await assert.rejects(
    drive(SPEC, () => retracts(new Cache()), { model: "hook", seeds }),
    (e) => e instanceof DriveFailure && e.failure === "conformance" &&
      e.message.includes("doesn't follow from those seen during"));
});
