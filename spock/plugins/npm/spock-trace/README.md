# spock-trace

Zero-dependency TypeScript/Node core bridging JavaScript & TypeScript tests to [`spock trace`](https://github.com/leostera/spock) conformance checking. Works with `node:test`, Bun, Jest (via `jest-spock`), Vitest, or standalone scripts.

- Record transitions from Node's `node:diagnostics_channel`, an `EventEmitter`, Yjs `ObservableV2` or an `EventTarget`. Hooks can map structured logs (including Pino and slog conventions), `console` output and OpenTelemetry spans to trace lines. Check that sanitizing non-JSON values preserves the fields your spec needs.
- Trace checks default to `requireAllActions: true`, `requireAllFields: true` and `maxStutters: 0`.
- Failure reports can include field differences, state history and coverage hints.

## Install

```sh
npm install --save-dev spock-trace spock-cli
```

Use a compatible local Spock executable. The runner checks `options.spockBin`, then
`SPOCK_BIN`, then the binary bundled with `spock-cli`, then `spock` on `PATH`.
A missing explicitly selected binary stops lookup.

Trace validation runs locally. Omit `daemon` or set it to `false`, and omit `socket`.
`checkTrace` rejects `daemon: true` or a nonempty socket with `SpockProtocolError`
before normalizing the trace or looking up the binary. Even `daemon: false` cannot
override a nonempty socket. An empty string counts as omitted. With `expectConforms`,
the recording callback runs and the recorder closes before validation.

## Usage

Use separate modules for the snippets. Run the ledger examples from [`examples/stock_ledger`](examples/stock_ledger/).
The pool and room snippets assume your application's `pool` or `adapter`, a `snap()`
function returning the current model fields, and the corresponding spec.

### 1. Record a diagnostics channel without importing Spock in production

```ts
import { expectConforms } from "spock-trace";
import { StockLedger } from "./ledger.mjs";

await expectConforms("spec/stock_ledger.spock", "conserved", { channel: "stock_ledger:transitions" }, () => {
  const ledger = new StockLedger(2);
  ledger.reserve();
  ledger.cancel();
});
```

You can also map individual channels to actions and snapshots.

```ts
import { expectConforms } from "spock-trace";

await expectConforms("spec/http_pool.spock", "keepalive", {
  init: snap(),
  channels: {
    "undici:request:create": () => ({ action: "request_create", state: snap() }),
    "undici:client:connected": () => ({ action: "connected", state: snap() }),
    "undici:request:headers": () => ({ action: "request_headers", state: snap() }),
  },
}, async () => {
  await pool.request({ path: "/", method: "GET" });
});
```

### 2. Observe an `EventEmitter`, Yjs `ObservableV2` or `EventTarget`

```ts
import { expectConforms } from "spock-trace";

await expectConforms("spec/rooms.spock", "room_lifecycle", { init: snap() }, (rec) => {
  rec.observeEmitter(adapter, {
    "create-room": () => ({ action: "create_room", state: snap() }),
    "join-room": () => ({ action: "join_room", state: snap() }),
    "leave-room": () => ({ action: "leave_room", state: snap() }),
    "delete-room": () => ({ action: "delete_room", state: snap() }),
  });
  adapter.addAll("sock-1", new Set(["lobby"]));
  adapter.del("sock-1", "lobby");
});
```

### 3. Record steps explicitly

```ts
import { expectConforms } from "spock-trace";

await expectConforms("spec/stock_ledger.spock", "conserved", (rec) => {
  rec.init({ free: 2, held: 0 });
  rec.step("reserve", { free: 1, held: 1 });
  rec.step("cancel", { free: 2, held: 0 });
});
```

### Recording and validation options

- When `partial` is omitted or `false`, `actions: false` turns off the default
  all-actions check and `fields: false` turns off the default all-fields check.
  Explicit `requireAllActions` and `requireAllFields` values take precedence.
- With `partial: true`, the runner skips all three coverage defaults.
  `actions: false` overrides even `requireAllActions: true`, and `fields: false`
  overrides even `requireAllFields: true`. Each switch affects only its own
  check. If you omit the switch, the runner honors the explicit requirement.
- In either mode, the runner forwards nonempty `requireActions` and `requireFields`
  lists and any numeric `maxStutters` limit, including zero.
- A recorder created with `fields: false` records empty state objects for
  action-only checks, even if you require field coverage during validation.
- `init` supplies the initial state if the system emits only transitions. It leaves the coverage defaults in place.
- `channel` and `channels` subscribe to diagnostics channels with `AsyncLocalStorage` filtering. The default `isolateAsync: "auto"` also accepts events outside any active recorder context. Use `"strict"` to accept events only in this recorder's async context.
- Pass a `createCoverageTracker()` result as `coverage` to accumulate matching traces across tests. Requiring all actions or fields fails if no conforming trace was recorded.

## Drive a system from its spec (`drive`)

`drive` starts a fresh adapter per seed. The local `spock trace drive` process
selects inputs and checks observations as the run progresses. The adapter can
read the system through getters without requiring it to log transitions.

```ts
import { drive, refused, took, unsupported } from "spock-trace";
import { StockLedger } from "./ledger.mjs";

const report = await drive("spec/stock_ledger.spock", () => {
  const ledger = new StockLedger(2);
  return {
    apply(action) {
      switch (action) {
        case "State::reserve":
          if (ledger.free === 0) return refused("sold out");
          ledger.reserve();
          return took();
        case "State::cancel":
          if (ledger.held === 0) return refused("nothing held");
          ledger.cancel();
          return took();
        default:
          return unsupported(action);
      }
    },
    observe: () => ledger.snapshot(),
  };
}, { model: "conserved", seeds: { start: 0, end: 100 }, steps: 30, coverage: { requireAllActions: true } });
```

`apply(action, args)` returns `took()` for an applied input, `refused(why)` when
the system's guard leaves state unchanged, or `unsupported(why)` when the adapter
cannot supply that input. Return a state object from `observe()` even after a refusal.
With no hidden steps, refusing an input enabled in every possible current model
state fails the run. Observations recorded via `getActiveRecorder()` during
`apply` and those returned by the optional `saw()` must fit a model behavior in order.

For ordinary drive, the local checker warns about actions it cannot enumerate
and continues with the remaining inputs. If omissions leave no inputs, it
rejects the run before starting the adapter. The `coverage` option here takes
requirements across seeds, separate from the recorder's coverage tracker.

A reported drive failure rejects with `DriveFailure` (a `SpockConformanceError`).
Inspect `seed`, `inputs` and the JSON lines in `trace` when available. Check
`hasReport` before using the conformance report. `SPOCK_DRIVE_SEED=<seed>`
selects one seed for replay. `SPOCK_DRIVE_DUMP=<dir>` writes recorded lines
to `<dir>/<seed>.jsonl`. The checker shares the Rust driver's input selection.
Replaying a seed still depends on the model, settings and system responses.

### Experimental `spock test` worker

For `mode = drive`, the host starts the worker. Use `runDrive(spec)` (also
exported as `serveDrive`) with a `DriveSpec`. Its `reset` and action handlers
return state objects. The dispatcher tries the qualified action name first,
then its short name, then the optional `step(shortName, args)`. Use
`createDriveDispatcher(spec)` to handle individual protocol lines.
Keep this worker protocol separate from the `drive` adapter above.

## Experimental deterministic simulation testing (`spock-trace/dst`)

The `spock-trace/dst` entry point has no Node runtime imports. The following
`spock test` example assumes `mode = dst; runtime = wasm;` and a compatible
host such as SpiderMonkey WASI P2 with `spock-dst-wasm`. The example requires
`fetch` and the host’s HTTP control plane for mocks, faults and virtual time. Importing the
helpers alone does not change the system clock.

```ts
import { runDst } from "spock-trace/dst";

runDst(async ({ ctl, rng, emit, steps }) => {
  await ctl.httpMock({ prefix: "https://api.example/v1", status: 200, json: { ok: true } });
  await ctl.faultsChaos("medium", ["http"]);
  await ctl.timeAdvanceMs(60_000);

  emit.init({ count: 0 });
  for (let i = 0; i < steps; i++) {
    emit.step("Model::tick", [rng.int(4)], { count: i + 1 });
  }
});
```

For a local test, use a spy to script a failure and a barrier to control when
the retry runs.

```ts
import { Spy, createBarrier, createSpy } from "spock-trace/dst";

const increment = createSpy((x: number) => x + 1)
  .sequence([Spy.throwError(new Error("flaky")), Spy.callThrough()]);
const barrier = createBarrier();
async function retryOnce() {
  try {
    return increment(1);
  } catch {
    await barrier.wait("retry");
    return increment(1);
  }
}

const pending = retryOnce();
barrier.release("retry");
await pending; // 2
```

The subpath also exports `DstCtl`, `DstCtlError`, `DST_CTL_URL`, `DstRng`,
`DstEmitter` and `flushMicrotasks`.

## Example

The [stock ledger](examples/stock_ledger/) uses the local package. Start with
the package built and a compatible checker available. The last command runs
intentionally failing cases.

```sh
cd examples/stock_ledger
npm install --package-lock=false --no-audit --no-fund
npm test
npm run test:failing
```
