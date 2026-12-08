# User-defined effects for Spock, on Velvet's effect core

- Status: Draft design note (rev 4: rev 1 reviewed 2.5/5; the follow-up theorems reviewed 3/5
  and revised; rev 4 moves the prototype onto loop-core's `Act` with loops, adds error results
  to events, labelled lines, log-directed replay and a program-level frame rule). Lean
  prototype; not proposed upstream.
- Author: Josh Vera
- Date: 2026-12-08
- Builds on: [F0013](F0013-composed-semantics.md) (step layer `Act`), Spock RFD0001 (language
  and IR), RFD0005 (refinement), RFD0008 (trace validation)
- Code: `formal/Composed/Composed/{Effects,EffectLift,EffectReplay}.lean`,
  `formal/Composed/Composed/Examples/NetEffect.lean` (branch `claude/project-thread-f65t4m` of
  joshvera/spock-composed-semantics, merged with `main` bba57cf, the loop core; Lean 4.36; no
  `sorry`; only Lean's three standard axioms)
- References pinned: Velvet ce0dc5c (Lean 4.35), leostera/spock 03be43c

## Summary

An **effect** is a set of operations (`send`, `recv`) with no fixed meaning. A **handler**
gives it one. In a Spock model a handler is an ordinary struct with actions, and its state is
part of the model's state; the model picks a handler per model, as it picks constants. Outside
Lean, a driver for a component such as a network layer or a storage engine is another handler of
the same effect.

The semantic core is Velvet's (`Velvet/Core/FreerMonad`): a free monad over a signature, a
specification per operation, an interpretation per operation, and one obligation between them.
The surface needs almost nothing new, because Spock already has actions on any struct, branching
action calls, and per-model type bindings. The one addition is an `interface` declaration, so
that a model can name an effect without naming a handler, and drivers get a generated type.

Programs are `Prog E σ ε α`: step-layer programs (`act`, any `Act` of the loop core), operations
(`op`), `bind`, and `loop` (Velvet's `iter`). `handle h` maps `op c` to `h β c` and is otherwise
the identity on structure, so a handled program is an ordinary loop-core `Act`. What is proved:

| Theorem | File | Says |
|---|---|---|
| `soundness` | Effects | a precondition proved against a specification (`Prog.wlp`, loops by invariant) holds under every handler that `Refines` it |
| `wlp_specOf` | Effects | for a handler-defined specification, `Prog.wlp` is exactly the handled program's `wlp` |
| `refines_specOf_iff` | Effects | refining the specification another handler defines is outcome inclusion (`Within`), so a contract can be a handler |
| `run_handle`, `toTransition_handle`, `wpA_handle` | Effects | the handled program's runs are exactly the logged runs (`RunL`); every event carries the operation's result, an error included |
| `runL_mono`, `runL_monoOn` | Effects | a handler within another, everywhere or at the call sites reached (`CallAt`), only produces logs the other explains |
| `runL_ok_covers`, `toTransition_covers` | Effects | `Covers` (keeps every good outcome) transfers enabledness; `live_within_not_enough` shows `Within` plus liveness does not |
| `steps_iff` | Effects | logged behaviours of a labelled family of actions (`acts : Lab → Prog`) are the handled system's reachability |
| `runL_frame` | Effects | the program-level frame rule: if the program's own steps and every operation keep `f`, every run keeps `f` |
| `run_liftAct`, `run_zoom`, `at_keeps`, `within_at`, `covers_at` | EffectLift | a handler written over its own state runs inside the model's through a lawful lens, cannot touch the rest, and its contracts move with it |
| `run_replay` | EffectReplay | log-directed replay: a replayed run from `(s, L)` is a logged run whose encoded log is a prefix of `L` |
| `checkLines_sound`, `verdict_exact`, `checkLines_complete` | EffectReplay | the executable validator over a wire log of labelled lines is sound; when no search gave up its answer is exact, so an empty answer is a rejection; with enough loop fuel, for listed handlers, it finds every behaviour |
| `stuck_refines` | Effects | the limit: `Refines` is safety only; a handler with no outcomes refines everything |

`NetEffect.lean` proves a token-ring invariant once against a network contract, including for a
`drain` loop, and gets it for a bag network and a FIFO network. `wire_log` replays a three-line
driver log under the bag handler by kernel evaluation; the delivery line names the message, so
replay follows only that branch.

## Velvet's core, and where this departs from it

Velvet's `FreerMonad e` (`ret`, `vis`, `iter`; `Defs.lean`) is a free monad over a signature
`e`. Each effect has a specification `WP (e α) α Pred EPred` with a monotonicity field
(`wp_trans_monotone`), an interpretation `HasInterpreter e m`, and one obligation,
`LawfulEffWP.ewp_le_wp_interp`: the specification's precondition implies the interpretation's
(`Effects.lean:14-20`). `FreerMonad.soundness` (`WP.lean`) lifts it to every program, loops
included. Signatures add with `EffSum`, and `BaseEff m` makes the base monad a signature.
Velvet re-derives its nondeterminism this way (`NonDet.lean`: `NonDetF = FreerMonad (EffSum
(BaseEff m) (PickEff mode m))`, demonic soundness as `instLawfulEffWPPickDemonic`, the old WP
equal to the new by `NonDetT.wp_toFreer`).

Here: `Prog E σ ε = FreerMonad (EffSum (BaseEff (Act σ ε)) E)`, with `loop` as `iter`; `Handler` is
`HasInterpreter E (Act σ ε)`; `OpSpec` is the specification; `Refines` is `LawfulEffWP` with
`Pred = σ → Prop`, `EPred = ε → σ → Prop`, in the same direction. Four departures:

1. **Interpretation target.** Velvet interprets into an executable monad that picks one
   witness of a choice, so its soundness is demonic only. A model checker needs every outcome,
   and trace validation the angelic reading. So handlers target `Act`, whose evaluator is sound, and exact when no
   search gave up (`Act.eval_exact`). Velvet's `interp` and `soundness` need `CCPO`, `MonoBind` and `WPPartial`
   on the target, which a syntax tree like `Act` has no instance of; relating the two formally
   goes through a semantic monad (`σ → Set (Out σ ε α)`), not through `Act` directly.
2. **Guards.** Velvet's empty pick is divergence, priced by `div_pre` (`NonDet.lean`). `Act`'s
   empty `choose` has no outcome at all, so a guard is a miracle for `wp`. Both are standard;
   they differ on what a disabled guard proves.
3. **Monotonicity.** `OpSpec` has no monotonicity field, and no theorem needs one yet: the
   example proofs compute `Prog.wlp` directly. A consequence rule for `Prog.wlp` would need it as
   a hypothesis or, as in Velvet, a field of a specification structure.
4. **Loops by invariant.** `Prog.wlp` of a `loop` asks for an invariant (Velvet's partial
   `iter` rule), and `soundness` discharges it with the loop core's `wlp_loop_inv`. There is no
   total-correctness (variant) rule for `Prog` loops yet.

`Prog` is a second free monad over `Act`, which is already free over get/set/fail/choose. That
keeps this change out of `Act.lean` (owned by the loop-core work). The merged design is one tree:
an `op` constructor in `Act`, or a single Freer over a sum signature as Velvet does.

## Spock surface

Spock already has what handlers need: actions on any struct, called as `self.net.recv(n)`
(lowered in `spock_types/src/lower.rs` `action_call`); `let x = self.other(..)` branching once
per successor (RFD0001, Actions); and per-model type bindings (`type Proc = {a, b}`). An
action must return a struct (`lower.rs`, "action ... must return a state, a struct"), so an op
with a result returns a small struct.

```rust
// The effect: an interface of action signatures. New: the `interface` declaration.
interface Net {
    action send(self, to: Node, m: Msg) -> Net;
    action recv(self, at: Node) -> Recv;
}
struct Recv { net: Net, m: Msg }

// A handler: an ordinary struct, with ordinary actions. Nothing new.
struct Bag { flight: Seq<(Node, Msg)> }

impl Bag {
    action send(self, to: Node, m: Msg) -> Bag {
        Bag { flight: self.flight.push((to, m)) }
    }
    action recv(self, at: Node) -> Recv {
        let i = one_of(0..self.flight.len());           // a branch for each message
        let (t, m) = self.flight[i];
        require t == at;
        Recv { net: Bag { flight: self.flight.slice(0, i) ++ self.flight.slice(i + 1, self.flight.len()) }, m }
    }
}

struct State { tok: Map<Node, Bool>, net: Net }

impl State {
    action pass(self, i: Node) -> State {
        require self.tok[i];
        let net = self.net.send(other(i), Token);
        Self { ..self, net, tok: self.tok.update(i, false) }
    }
    action deliver(self, n: Node) -> State {
        let r = self.net.recv(n);
        require let Token = r.m;
        Self { ..self, net: r.net, tok: self.tok.update(n, true) }
    }
}

model ring {
    type Net = Bag;            // or Fifo; the front end checks Bag implements Net
}
```

Rules, all existing except the first:

- `interface` declares action signatures; `type I = H;` in a model binds it, and the front end
  checks `H` has each action with that signature. After binding, `I` is `H` (monomorphised):
  nothing downstream of the front end sees interfaces.
- State passing stays explicit: an op returns the new handler value, and the action puts it
  back with `Self { ..self, net, .. }`. No implicit rebinding of `self`; a state is a value.
- Op calls go in `let` position only, where action calls already go. That settles guards,
  `fn` bodies and quantifiers: none of them can perform an op.
- Handler actions see only their own struct, so a handler cannot touch the rest of the model,
  and the model touches the handler only through its fields. That is the frame property, for
  free from Spock's typing. In Lean, a handler over its own state runs through a lawful lens
  (`Handler.at`, `run_zoom`, `at_keeps`; `runL_frame` for whole programs), and `within_at`/`covers_at` move contracts from the
  handler's state to the model's.
- Instances are fields: one network per node is `nets: Map<Node, Net>`.

Invariants may read handler state (`self.net.flight`), because the model checker must and most
protocols need it (messages in flight). A model that should hold for every handler states its
properties over its own fields.

Optional sugar, later: tuple returns (`-> (Net, Msg)` and `let (net, m) = ..`) instead of the
`Recv` struct. That is the one front-end change in rev 1; it is not needed.

## Contracts are handlers

A specification several handlers satisfy needs no contract language: it is another handler.
`refines_specOf_iff` proves `Refines h₁ (specOf h₂) ↔ Within h₁ h₂`: every outcome of every
operation under `h₁` is one under `h₂`. With the same handler struct, Spock checks that as
successor inclusion op by op; with different structs it is a refinement mapping, which RFD0005
checks. `Within` quantifies over all states. The invariant-relative version is `WithinOn I`, and
the catch is what `I` must cover: the **call sites**, the mid-action states where operations
run, reached under the specification handler (`CallAt`),
not just the reachable model states. A counterexample from the review: a handler that misbehaves
only in a state an action writes and then immediately calls an op from passes a check on model
states. With call sites covered, `runL_monoOn` carries it to logs (a `Steps` version is not proved yet). So Spock's
check enumerates op calls at call sites during the search, which it visits anyway.

What `Refines` transfers is safety only (`stuck_refines`): a handler that never returns refines
every specification. The condition that transfers enabledness and deadlock freedom is coverage,
`Covers h₁ h₂`: every good outcome of `h₂` is one of `h₁` (`runL_ok_covers`,
`toTransition_covers`). Per-operation liveness is not enough, even with `Within`
(`live_within_not_enough`: a biased coin is within a fair one and never stuck, but `flip; assume
heads` is disabled under it). So "FIFO refines bag" keeps invariants, and FIFO's deadlocks are
checked on the FIFO model itself.

## How the engine runs it

Nothing new reaches the engine. After `type Net = Bag`, an op call is an action call on a
struct field, which the IR already has: a `Step::Bind` whose bound action yields its own struct
type (`spock_ir/src/lib.rs`, "An action of another struct ... yields values of its `self`'s
type"). The JIT moves any yielded value (`Yield::Cont` in `spock_engine/src/compile.rs`).
Handler state is part of the state vector like any field, so the packed seen set and symmetry
need nothing.

Two cautions. First, `Step::Bind` is walked by more than the JIT: the SMT, GPU, write-coverage,
requires, trace and probability passes. Models already bind actions of other structs
(refinement's `enabled`), but these passes have not been audited for that case on the step path.
Second, rev 1 compared this to Koka's tail-resumptive operations; that was wrong. `Bag.recv`
returns once per message, which is multi-shot. The right statement: operations are generic
effects in a monad that already has choice, so no continuation is ever captured, and the engine
enumerates the branches as it does for `one_of`.

## Drivers and traces

Rev 1 said a driver is a handler of `Net`. That is only true when the implementation **is** the
handler. In a token ring the system under test is `pass` and `deliver`, the nodes' logic, so a
driver that handled `Net` ops would run the model's logic over real sockets and test the network.
So there are two boundaries, and effects add the second without replacing the first:

1. **Action boundary (today, RFD0008).** The implementation is the model's actions. The driver
   binds to actions; log lines carry `action`, `args` and `state`.
2. **Effect boundary (new).** The implementation is a handler: a storage engine, a network
   layer, a lock service, a KV client. The Spock program is the workload. The driver implements
   the generated interface, for example in Rust

   ```rust
   pub trait Net {
       fn send(&mut self, to: Node, m: Msg) -> Result<(), DriverError>;
       fn recv(&mut self, at: Node) -> Result<Msg, DriverError>;
   }
   ```

   and in TypeScript or Ruby the same signatures. The model chooses the op and its arguments; the
   implementation's result is observed, and must be one the model handler allows from the current
   handler state (`Within` / `runL_mono`, read angelically).

For trace validation, ops refine RFD0008 lines rather than replace them: a line becomes
`{action, args, ops: [{op, args, res}], state?}`. The action and state keep checking base-layer
writes (`tok`), which op events alone never see. Each line is still written atomically with its
step (RFD0008's rule), so an action's ops are contiguous even when nodes interleave. An op the
implementation initiates on its own (a node that decides to `recv`) is an observed action, and
steps the log cannot see go in `hidden`, as today.

The Lean side. `RunL` logs each operation with its result, `Except ε β`, so a driver error is
a logged event, not a silent end of the run. A line is `(label, ops)`, and `WStep h M acts`
checks it against the labelled action `acts label`; a line may end well or in a logged error,
which keeps the state it was raised in (a lossy network's failed send is accepted in
`NetEffect.lean`). Lines that end well are the handled system's steps (`wStep_of_lStep`,
`steps_iff`). `replay h M x` runs `x` on the state paired
with the wire log still to be matched: each operation runs its handler, keeps only outcomes
whose result is the next entry, and consumes it (errors are matched where they arise, since an
error ends the action). The wire format is a `Type` `W` with an injective encoding `enc : Event → W` and
a decidable test, both supplied per effect (`Matcher`); events themselves live in `Type 1`,
since an event carries its result type, so the log on the state has to be wire data. Injectivity
makes a wire line determine its events (`wStep_iff`); without it a blind encoding would accept
every branch. `checkLines` folds a frontier of states over a multi-line log with `Act.eval`.
`verdict` returns `none` when some search gave up (a loop out of fuel, a choice over a
predicate), and otherwise the end states, exactly (`verdict_exact`): an empty list is then a
rejection. `countHeads_log` and `wire_log` are proved by running it in the kernel. Replay prunes
at each operation: an operation's own outcomes are all computed, and only those matching the log
continue. Not modelled yet: the line's observed state (RFD0008's `state?`, which is what catches
base-layer writes such as `tok`), hidden steps, and a theorem that a driver simulating the model
handler produces only accepted logs.

## Which effects

| Effect | Ops | Model handler | Effect-boundary driver |
|---|---|---|---|
| `Net` | `send`, `recv` | bag, FIFO, lossy, duplicating | a network layer or in-process bus |
| `Disk` | `write`, `fsync`, `read`, `crash` | buffer + durable map; `crash` drops unsynced writes | a storage engine or file system |
| `Clock` | `now`, `sleep_until` | ghost time with a skew bound | real or fake clock |
| `Crash` | `crash`, `restart` | resets volatile fields | kill and restart a process |
| `Fail` | `refuse` | the `Unmodelled` result | maps `DriverError` |
| `Random` | `sample(d)` | today's `Step::Random` | seeded RNG |

`Random`'s specification is a distribution, not a predicate transformer, so it stays built in
until `TypedTLA/Probability.lean` moves onto the step layer.

## What the handler languages teach

- **Unison** (abilities; handlers swapped between tests and production). The lesson applies to
  the effect boundary only: Unison's handled program is the production code, so a swapped handler
  tests the program. In Spock the handled program is the model, so swapping in a driver tests the
  handler. Unison's `Request` pattern match over operations is the `Event` list.
- **Eff** (first-class effect instances). Per-node effects matter; fields give instances without
  `new`.
- **Koka** (row-typed effects). An effect row on actions is the set of interface-typed fields an
  action touches, which the front end can infer; it is documentation, not machinery.
- Not adopted: `resume`, deep or shallow handlers, handlers of handlers, effect polymorphism.
  Each would add something the checker must enumerate or the driver generator must explain.

## Next steps

1. Lean (done: the effect layer runs on the loop core, with error results, labelled lines,
   log-directed replay with an exact verdict, and frames). Next, in order: the line's observed
   state on `WStep`; the driver theorem (a driver whose handler simulates the model's produces
   only accepted logs, connecting `Within`/`CallAt` to `verdict`); `Covers` and a
   total-correctness example in `NetEffect`, since `Refines` alone is satisfied by a handler
   that never returns; a variant rule for `Prog` loops; frontier deduplication; and merging
   `op` into `Act`, which removes `Prog`'s copy of `bind`/`loop` and the replay's `Sim`.
2. Velvet: relate `Prog.wlp` to `FreerMonad.wp` through a semantic monad, pinned to Velvet's Lean
   version (the analogue of `NonDetT.wp_toFreer`).
3. Front end: `interface` and model binding; audit the `Step::Bind` passes; rewrite the token
   ring and one corpus model with `Net`.
4. Driver generator: one trait per interface; testbed: one effect-boundary driver (a storage
   engine is the cleanest first target) and RFD0008 lines with `ops`.
5. Translation validation: engine successors of the bound model vs `Act.enum` of `Prog.handle`.

## Open questions

- Does Spock want generic interfaces (`Net<M>`)? RFD0001's grammar has no generic structs, so
  rev 2 drops them; one interface per message type works meanwhile.
- Should a wire entry carry the state after the operation, so replay can prune on it? The
  current `Matcher` matches results only; state checks stay on the line (RFD0008's `state?`).
