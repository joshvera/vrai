# spock-trace

Zero-dependency TypeScript/Node core bridging JavaScript & TypeScript tests to [`spock trace`](https://github.com/leostera/spock) conformance checking. Works with `node:test`, Bun, Jest (via `jest-spock`), Vitest, or standalone scripts.

- **Zero-annotation production code**: capture state transitions from Node's built-in `node:diagnostics_channel` (e.g. `undici`, `http`, custom channels), `EventEmitter` / Yjs `ObservableV2` / `EventTarget`, structured loggers (Pino, slog, `console`), or structural OpenTelemetry `SpanProcessor` — with automatic sanitization of non-JSON runtime values and `AsyncLocalStorage` isolation for concurrent tests.
- **Strict coverage by default**: `requireAllActions: true`, `requireAllFields: true`, and `maxStutters: 0` are enabled automatically. Opt out with `{ partial: true }`, `{ fields: false }` (action-only mode), or `{ init: { ... } }` pre-seeding.
- **Rich multi-line diagnostics**: reports `why:` field diffs, `trace:` state history, and coverage `hint:` guidance.

## Install

```sh
npm install --save-dev spock-trace spock-cli
```

Binary resolution order: `options.spockBin` → `SPOCK_BIN` → vendored `spock-cli` → `spock` on `PATH`.

## Usage

### 1. With `node:diagnostics_channel` (zero Spock import in prod code)

```ts
import { expectConforms } from "spock-trace";

await expectConforms("spec/stock_ledger.spock", "conserved", { channel: "stock_ledger:transitions" }, () => {
  const ledger = new StockLedger(2);
  ledger.reserve();
  ledger.cancel();
});
```

Or map multiple existing library channels (e.g. `undici:request:*` / `undici:client:*`):

```ts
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

### 2. With `EventEmitter`, Yjs `ObservableV2`, or `EventTarget`

```ts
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

### 3. With a structured logger or explicit recorder

```ts
await expectConforms("spec/stock_ledger.spock", "conserved", (rec) => {
  rec.init({ free: 2, held: 0 });
  rec.step("reserve", { free: 1, held: 1 });
  rec.step("cancel", { free: 2, held: 0 });
});
```

### 4. Drive the system from the spec, with no logs in it (`drive`)

The recorder checks a run the system logged. `drive` makes the run instead: the model picks
each input from those it enables, an adapter gives it to the system, and the adapter reads the
state back through getters. Each step is checked as it happens.

```ts
import { drive, refused, took } from "spock-trace";

const report = await drive("ledger.spock", () => {
  const ledger = new Ledger(2);
  return {
    // one input, through the system's own API
    apply: (action) =>
      action === "State::reserve" ? (ledger.reserve() ? took() : refused("sold out")) : (ledger.cancel(), took()),
    // the state, in the model's shape
    observe: () => ({ free: ledger.free, held: ledger.held }),
  };
}, { model: "conserved", seeds: { start: 0, end: 100 }, steps: 30, coverage: { requireAllActions: true } });
```

`apply` returns `took()`, `refused(why)` (the system's own guard; nothing changed) or
`unsupported(why)` (the adapter can't give that input). A refusal of an input the model
enables in every state the run could be in fails, when the model has no hidden steps. States
the system reports on `getActiveRecorder()` during `apply`, and those an optional `saw()` returns,
are checked too: some behavior must pass through each. A failure rejects with `DriveFailure` (a
`SpockConformanceError`) with the seed, the inputs and the run as JSON lines;
`SPOCK_DRIVE_SEED=<seed>` replays one seed, and `SPOCK_DRIVE_DUMP=<dir>` writes every run. `spock trace drive`
runs the loop and picks the inputs, so a seed gives the same run as Rust's `spock_trace::drive`
and the other packages'.

### Options

- `partial: true` — relax strict coverage defaults for intentional partial scenarios
- `fields: false` — action-only mode (emits `{}` states and disables `requireAllFields`)
- `init: { ... }` — pre-seed initial state for systems that only emit transition events
- `channel` / `channels` — auto-subscribe to `node:diagnostics_channel` with `AsyncLocalStorage` isolation
- `coverage` — attach a suite-wide `createCoverageTracker()`

## Example

See [`examples/stock_ledger`](examples/stock_ledger/) for a standalone runnable example with both passing and intentionally failing tests:

```sh
cd examples/stock_ledger
npm install --package-lock=false --no-audit --no-fund
npm test
npm run test:failing
```
