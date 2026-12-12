// The same write-behind cache under quint-connect-ts and under spock-trace `drive`, one test
// per difference between them (F0022). Each test runs both tools on the same system and
// asserts what each says. Needs `npm install` here, the npm package built
// (../../npm/spock-trace: npm run build), SPOCK_BIN or `spock` on the PATH, and `quint` from
// node_modules/.bin on the PATH.

import assert from "node:assert/strict";
import { resolve } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { defineDriver, run, stateCheck } from "@firfi/quint-connect";
import { z } from "zod";

import { DriveFailure, drive, getActiveRecorder, refused, took } from "../../npm/spock-trace/dist/esm/index.js";
import { Cache } from "./cache.mjs";

const HERE = fileURLToPath(new URL(".", import.meta.url));
const SPOCK_SPEC = resolve(HERE, "../../..", "crates/spock_trace/tests/drive/cache.spock");
const QUINT_SPEC = resolve(HERE, "cache.qnt");
const KEYS = ["a", "b", "c"];
const RUNS = 50;
const STEPS = 20;

// ---- quint-connect-ts: replay traces Quint generated, compare states after each step ----

const QuintState = z.object({
  durable: z.map(z.string(), z.string()),
  pending: z.map(z.string(), z.string()),
});
const sameMap = (a, b) => a.size === b.size && [...a].every(([k, v]) => b.get(k) === v);

/** quint-connect-ts's verdict on the cache `start()` makes, as `{ ok, message }`. `writeBack`
 * is the driver's handler for the spec's `WriteBack`, given the cache. */
async function quint(step, start, writeBack = () => () => {}) {
  const driver = defineDriver(
    {
      init: {},
      Put: { k: z.string(), v: z.string() },
      PutBounded: { k: z.string(), v: z.string() },
      Flush: {},
      WriteBack: { k: z.string() },
    },
    () => {
      const cache = start();
      const put = ({ k, v }) => {
        if (!cache.put(k, v)) throw new Error(`put ${k} refused`);
      };
      return {
        init: () => {},
        Put: put,
        PutBounded: put,
        Flush: () => cache.flush(),
        WriteBack: writeBack(cache),
        getState: () => ({ durable: cache.disk, pending: cache.held }),
      };
    },
  );
  try {
    await run({
      spec: QUINT_SPEC, step, nTraces: RUNS, maxSteps: STEPS, seed: "1", driver,
      stateCheck: stateCheck((raw) => QuintState.parse(raw),
        (spec, impl) => sameMap(spec.durable, impl.durable) && sameMap(spec.pending, impl.pending)),
    });
    return { ok: true, message: "" };
  } catch (e) {
    return { ok: false, message: String(e?.message ?? e) };
  }
}

/** The spec's `WriteBack(k)`, forced on the cache from outside: the only way to replay it. */
const forcedWriteBack = (cache) => ({ k }) => {
  cache.disk.set(k, cache.held.get(k));
  cache.held.delete(k);
};

// ---- spock-trace drive: the model picks enabled inputs; some behavior must match ----

const read = (m) => Object.fromEntries(KEYS.map((k) => [k, m.get(k) ?? null]));
const observe = (cache) => ({ durable: read(cache.disk), pending: read(cache.held) });

/** An adapter for the cache; `hear` runs on each write-back it makes, mid-call. */
function adapter(cache, hear = () => {}) {
  cache.onWriteBack = () => hear(cache);
  return {
    apply(action, args) {
      if (action === "State::flush") {
        cache.flush();
        return took();
      }
      return cache.put(args[0], args[1]) ? took() : refused("full");
    },
    observe: () => observe(cache),
  };
}

/** A listener on the cache's write-back event, reporting each state it hears. */
const listener = (cache) => getActiveRecorder()?.observe(observe(cache));

/** drive's verdict, as `{ ok, report, failure }`. */
async function spock(model, start, options = {}) {
  try {
    const report = await drive(SPOCK_SPEC, start, {
      model, seeds: { start: 0, end: RUNS }, steps: STEPS, ...options,
    });
    return { ok: true, report };
  } catch (e) {
    if (!(e instanceof DriveFailure)) throw e;
    return { ok: false, failure: e };
  }
}

// ---- the differences ----

test("a correct system that takes steps of its own: quint-connect rejects it, drive accepts it", async () => {
  // The capacity-2 cache writes the oldest key back when a third arrives. Quint's traces say
  // which key is written back and when; the cache decides for itself.
  const q = await quint("onItsOwn", () => new Cache({ capacity: 2 }));
  assert.equal(q.ok, false);
  assert.match(q.message, /State mismatch/);
  // In the spock model the write-back is a hidden step: any number may come between two
  // observations, and the cache picks.
  const s = await spock("background", () => adapter(new Cache({ capacity: 2 })));
  assert.equal(s.ok, true, s.failure?.message);
});

test("a fault in the system's own steps: quint-connect can't see it, drive catches it", async () => {
  // To replay WriteBack at all, the quint driver must do the write-back itself, so the
  // cache's own write-back code, and its fault, never runs.
  const faulty = () => new Cache({ fault: "write_back_loses" });
  const q = await quint("onItsOwn", faulty, forcedWriteBack);
  assert.equal(q.ok, true, q.message);
  const s = await spock("background", () => adapter(new Cache({ capacity: 2, fault: "write_back_loses" })));
  assert.equal(s.ok, false);
  assert.equal(s.failure.failure, "conformance");
});

test("an input the model disables: quint-connect never gives it, drive probes it", async () => {
  // The bounded model refuses a put of a third key. Quint generates only enabled steps, so a
  // cache that takes the third key passes.
  const overfills = () => new Cache();
  const q = await quint("onBounded", overfills);
  assert.equal(q.ok, true, q.message);
  // drive gives a disabled input every few steps: the system must refuse it.
  const s = await spock("bounded", () => adapter(overfills()), { disabledEvery: 3 });
  assert.equal(s.ok, false);
  assert.equal(s.failure.failure, "conformance");
  assert.equal(s.failure.inputs.at(-1).action, "State::put");
  // A cache that refuses it conforms, and the refusals are counted.
  const ok = await spock("bounded", () => adapter(new Cache({ capacity: 2, refuse: true })), { disabledEvery: 3 });
  assert.equal(ok.ok, true, ok.failure?.message);
  assert.ok(ok.report.refused > 0);
});

test("a state inside a call: quint-connect checks only after it, drive checks the listener's states", async () => {
  // `flush` is one step in both models, so a flush half done is in no behavior. A listener
  // hears it; the state after the flush is right.
  const q = await quint("onRequest", () => new Cache());
  assert.equal(q.ok, true, q.message);
  const s = await spock("hook", () => adapter(new Cache(), listener));
  assert.equal(s.ok, false);
  assert.match(s.failure.message, /seen during State::flush/);
  // Without the listener, drive accepts it too.
  const after = await spock("hook", () => adapter(new Cache()));
  assert.equal(after.ok, true, after.failure?.message);
});

test("a state after a call that contradicts one seen during it: drive rejects it", async () => {
  // A put that publishes every held-back write to disk, then takes it back: each state is a
  // state of the model, but durable writes stay durable.
  const retracts = () => {
    const cache = new Cache();
    const inner = adapter(cache);
    return {
      ...inner,
      apply(action, args) {
        if (action === "State::put") {
          const now = observe(cache);
          const durable = Object.fromEntries(KEYS.map((k) => [k, now.pending[k] ?? now.durable[k]]));
          getActiveRecorder()?.observe({ durable, pending: read(new Map()) });
        }
        return inner.apply(action, args);
      },
    };
  };
  // quint-connect sees only the state after each put, which is a plain cache's.
  const q = await quint("onRequest", () => new Cache());
  assert.equal(q.ok, true, q.message);
  const s = await spock("hook", retracts);
  assert.equal(s.ok, false);
  assert.match(s.failure.message, /doesn't follow from those seen during/);
});

test("both catch a wrong state after an input both give", async () => {
  const faulty = () => new Cache({ fault: "flush_skips_last" });
  const q = await quint("onRequest", faulty);
  assert.equal(q.ok, false);
  const s = await spock("hook", () => adapter(faulty()));
  assert.equal(s.ok, false);
  assert.equal(s.failure.inputs.at(-1).action, "State::flush");
});
