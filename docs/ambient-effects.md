# Ambient effect fields: a front-end desugar into explicit handles

- Status: spike, implemented on top of vrai `0d4ecfc`. It follows the handle-design verdict
  (design C, narrowed: an ambient shorthand desugared into today's explicit form, F0014 §1). No
  TLC, Apalache or fuzztla run is involved.
- Scope: the `.spock` surface and `spock_types` only. The IR, both Rust effect checks, the
  engine, traces, certificates and Lean (`formal/Discipline`, `formal/Composed`) are unchanged.

## Surface

A struct field written `effect net: Net` is **ambient** inside the struct's own actions.

```rust
struct State { has: Map<Node, Bool>, effect net: Net }
impl State {
    action init() -> State { State { has: {n -> n == 0 for n: Node} } }  // net filled in
    action pass(self, n: Node) -> State {
        require self.has[n];
        let sent = net.send((n + 1) % N, Msg::Token);    // result only
        match sent {
            Sent::Delivered => State { ..self, has: self.has.update(n, false) },
            Sent::Lost => self,
        }
    }
}
```

- `let r = net.op(a);` binds the operation's result. An operation that returns only the
  handler (`-> Net`) is a statement: `net.broadcast(p, m);` (the one parser addition,
  `Stmt::Expr`). A result-returning operation may also be a statement; its result is dropped.
- A per-key field `effect logs: Map<Node, Log>` is called `logs[k].append(x);` with `k` a local.
- Functions and properties read handler state as `self.net`, as before
  (`fn bounded_network(self) -> Bool { ... self.network.ch[p][q] ... }`).
- A plain `net: Net` field keeps the explicit form. A model binds the interface with
  `type Net = Bag;` in both forms.

## The desugar (`spock_types/src/effects/ambient.rs`)

`effects::resolve` calls `ambient::desugar` first; its output is ordinary explicit-form code,
which then goes through every existing check. Per action of an `impl` whose struct has
ambient fields:

| written | desugared |
|---|---|
| first `let r = net.op(a);` on a path | `let (net, r) = self.net.op(a);` |
| later `let r = net.op(a);` | `let (net, r) = net.op(a);` |
| `net.op(a);` (returns `Net`) | `let net = self.net.op(a);` (or `net.op(a)`) |
| `logs[k].op(a);`, then again | `let logs = self.logs[k].op(a);`, then `logs.op(a)` |
| yield `State { .. }` / `Self { .. }` after an op | the literal with `net` (or `logs: self.logs.update(k, logs)`) added last |
| yield `self` after an op | `State { ..self, net }` |
| action without `self` (`init`) | `let net = Net::new();` before the tail; every `State { .. }` it builds without `..base` gets `net` (or `logs: { k -> logs for k: Node }`) |

Each new handler local is named after its field. A user local may not take that name, so the
rewrite cannot capture a name.

Ambient-only refusals, all pointing at text the user wrote:

- an operation not the whole value of a `let` or a statement (`1 + net.send(1).0`);
- the bare field name anywhere else, or `self.net` in an action;
- giving the field in a literal (`State { ..self, net: .. }`);
- after an operation, a yield that is not `self` or a literal (`self.other()`, a local);
- a path that both binds a sub-action's state (`let t = self.pinged();`) and runs an
  operation, in either order;
- a second key of a per-key field on one path, or a key that is not a local;
- an operation in a constructor, or a type annotation on an operation's result.

## Results

### IR equality (`spock_types/tests/ambient.rs`, run in `cargo test`)

All nine effect files of `ci/discipline.sh` were written in ambient form (`*_ambient.spock`,
next to each original). The test lowers every model both ways and pins how close the IRs are.
Spans and file names are always ignored.

| file | models | IR equal up to |
|---|---|---|
| examples/effects/token_ring | bag, fifo, lossy, live | spans only (exact) |
| examples/effects/keyed_log | mem, tail | local names (`h`, `g` vs `logs`) |
| bench/effects/token_ring | 6 | exact |
| bench/effects/two_phase | 2 | exact |
| bench/effects/chang_roberts | 2 | local names + update order |
| bench/effects/echo | 1 | local names + update order |
| bench/effects/huang | 1 | update order |
| bench/effects/lamport_mutex | 1 | update order |
| bench/effects/voucher_transaction | 4 | update order |

10 of 23 models are exact, 2 differ only in local names, 11 also in the order of a struct
update's fields. The last difference is the only structural one: lowering keeps a struct
update's fields in the order written (`lower.rs` `struct_expr`), the desugar puts the handler
last, and the hand-threaded files put it anywhere (lamport_mutex `request` writes `req,
network, ack`). The test only reorders updates whose paths are disjoint (no path a prefix of
another), so the reordered updates commute. The `op` marks are equal in every model.

`spock check --workers 1` on both twins of all 23 models (release build, JIT): the same
outcome, distinct states, generated states and depth in every model. Search time over 5
alternating runs, median: lamport_mutex/three_procs 2.10 s explicit vs 2.01 s ambient,
chang_roberts/seven 2.39 s vs 2.06 s; the spread within one form is larger than the gap.

Lean Discipline: `ci/discipline.sh` now also dumps and checks the 23 ambient twins (47 models,
the twins' bridge pins mirrored). In CI (`discipline` workflow on this branch) every action of
every twin is accepted, and the IR bridge gives the twins the same verdicts as the originals:
25 pass and 22 too big over all 47 models, none failing.

### Diagnostics through the rewrite

Synthesized nodes take the span of the operation they come from, and the desugar's own
errors point at user text. `tests/ambient.rs` pins the message and the exact text each error
covers, 16 cases. Two kinds:

- **Errors in ambient terms** (the desugar's): for example `let s = net.send(1);
  self.other()` gives "after `net.send`, an action yields `self` or a `State { .. }` literal,
  which get the handler back; this yield would drop it", at `self.other()`.
- **Errors from the explicit checks** on desugared code, which point at what was written but
  use the explicit form's words. The commit check (`require` after an operation) and type
  errors in arguments read the same in both forms. `let t = self.other(); self` gives "this
  is a state whose handler moved to t", at `self`: correct, but it names a handler the user
  never wrote. Before this spike added the sub-action rule above, the explicit check's hint for
  `let s = net.send(1); let t = self.pinged(); ..` was "put it back with `Self { net: h, ..self }`",
  which an ambient user cannot write; the desugar now refuses that path first.

No error in the 16 cases points into synthesized code. The remaining explicit wording is a
rewording task, not a mapping one: a message that names `net` as a value could say "a state
that a sub-action returned" when the field is ambient.

### `self` after an operation

In ambient code `self` in a yield after an operation means the current state (the handler
the operation returned), where the explicit form's `self` is the state before it. This is the
implicit rebinding rev 1 of `user-effects.md` was faulted for. It is unobservable under the
carrier rules, which the desugared code still goes through:

- an action reads no handler state, directly or through a function (`let b = self.small();`
  with `small` reading `self.net.flight` is refused by opacity, at `self.net` in `small`);
- a carrier state is never a value (`self == self`, `let t = self; t` are refused);
- the other fields of `self` are the same before and after an operation.

So every expression an action can evaluate has the same value under both readings of `self`.
The invariant this rests on: **a carrier state is never a value in an action.** If the carrier
rules are ever relaxed (state as a value, handler reads in guards), ambient `self` must be
revisited first.

## Not yet

- One key per path for per-key fields (as in the explicit form and the Discipline translator).
- Operations in constructors; a type annotation on an operation's result.
- Ambient fields of a struct other than the `impl`'s own (nested carriers), as in the explicit
  form.
- The F0019 surface elaborator (`formal/Pipeline`) does not read `effect` fields or operation
  statements; the `pipeline` workflow leaves the `*_ambient.spock` twins out of its corpus.
- Lean: `WT (desugar p)` and `trans (desugar p) = p` for the surface semantics (F0019) are not
  stated. The IR claim needs neither: the desugared program goes through `typed.rs` and, in
  CI, Discipline.

## Decisions for Josh

1. Whether the gate should be exact IR equality. Canonicalizing a struct update's disjoint
   fields by field index in lowering would make all 23 exact (up to names), at the cost of an
   IR change for every program (no semantic change).
2. One documented form (ambient), with the explicit form internal, or both.
3. Whether the explicit checks' messages should switch to ambient wording for ambient fields.
