# User-defined effects for Spock, on Velvet's effect core

- Status: Draft design note, rev 12. Rev 1 reviewed 2.5/5, the follow-up theorems 3/5, rev 4's
  port 3/5, and adversarially against Velvet rev 4 3.5/5, rev 5 4/5, rev 6 4.5/5, rev 7 4.75/5,
  rev 8 4.9/5; each review's fixes are applied. Rev 5 separated the workload's state from the handler's (a world `ρ × τ`)
  and proved the driver theorem by simulation. Rev 6 made errors results the model handles
  (`(Self, Result<T, E>)`; lines end well). Rev 7 carries that through: failures are not events,
  simulation is on good outcomes (so drivers that can fail qualify), an action commits at its
  first op, and the driver theorem has a positive form. Rev 8 states where a log ends and makes
  the commit rule a checker error; rev 9 makes both precise and instantiates the driver theorem
  for a driver with its own state. Rev 10 added per-key instances, hidden steps and abort
  lines ("Extensions"), reviewed 4/5; rev 11 applied that review (hidden steps inside an
  action, a bounded verdict, a reason on the abort line, a checker for logs with abort lines)
  and was reviewed 4.5/5. Rev 12 applies that review: a gap before a line's observation, abort
  reasons derived from where the driver's run failed, `workload` and `not_enabled` as reports
  the validator classifies instead of accepted reasons, the attempted op on the abort line,
  fuel theorems with hidden steps inside actions, closures up to an equivalence, and the
  Typed TLA witness-path corollary. Lean prototype; not proposed upstream.
- Author: Josh Vera
- Date: 2026-12-08
- Builds on: [F0013](F0013-composed-semantics.md) (step layer `Act`), Spock RFD0001 (language
  and IR), RFD0005 (refinement), RFD0008 (trace validation)
- Code: `formal/Composed/Composed/{Effects,EffectLift,EffectReplay}.lean`, the extensions
  `{EffectKeyed,EffectHidden,EffectAbort}.lean` (per-key instances, hidden steps, abort lines;
  see "Extensions"), `formal/Composed/Composed/Examples/NetEffect.lean` (branch
  `claude/project-thread-r5bcni` of joshvera/spock-composed-semantics, on `main` d5f4622; rev 11
  is commit 730c4fd, and rev 12 is the working tree on top of it; Lean 4.36; no `sorry`; only
  Lean's three standard axioms)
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
the identity on structure, so a handled program is an ordinary loop-core `Act`. A workload is a
`Prog` over its own state `ρ`; a handler is over its own state `τ`; they run together in the
world `ρ × τ` (`inWorld`, `Handler.at` with `Lens.snd`). So the workload cannot read or write
the handler's state, which is what makes a driver a handler. What is proved:

| Theorem | File | Says |
|---|---|---|
| `soundness`, `wlp_mono` | Effects | a precondition proved against a specification (`Prog.wlp`, loops by invariant, operations up to consequence) holds under every handler that `Refines` it |
| `wlp_specOf` | Effects | for a handler-defined specification, `Prog.wlp` is exactly the handled program's `wlp` |
| `refines_specOf_iff` | Effects | refining the specification another handler defines is outcome inclusion (`Within`), so a contract can be a handler |
| `run_handle`, `toTransition_handle`, `wpA_handle` | Effects | the handled program's runs are exactly the logged runs (`RunL`); an event is an operation and the result it returned; a failure ends the run and is not an event |
| `runL_sim`, `psim_refl`, `runL_mono` | Effects | a forward simulation on good outcomes (`HSim`) between two state types carries good logged runs, with the same log; `runL_mono` (`Within` carries runs) is derived from it |
| `hsim_inv` | Effects | inclusion on an invariant of the handler's own state, kept by its operations, is a simulation |
| `runL_ok_covers`, `covers_iff_wpA`, `covers_iff_hsim` | Effects | `Covers` (keeps every good outcome) is the angelic obligation, is `HSim Eq` read the other way, and transfers enabledness; `live_within_not_enough` (EffectReplay) shows `Within` plus liveness does not |
| `steps_iff` | Effects | logged behaviours of a labelled family of actions (`acts : Lab → Prog`) are the handled system's reachability |
| `run_zoom`, `refines_at`, `within_at`, `covers_at` | EffectLift | a handler written over its own state runs inside the world through a lawful lens, and its contracts move with it |
| `psim_world`, `hsim_fst`, `hsim_snd`, `hsim_world` | EffectLift | the frame, by construction: a workload simulates itself across worlds whose handler parts are related, and simulating handlers simulate in any world |
| `refines_sum`, `hsim_sum`, `hsim_pair` | EffectLift | handlers of two signatures combine (`Handler.sum`, Velvet's `EffSum`); refinement and simulation hold componentwise, and two drivers with their own states and relations combine |
| `run_replay` | EffectReplay | log-directed replay: a replayed run from `(s, L)` is a logged run whose encoded log is a prefix of `L` |
| `checkLines_sound`, `verdict_exact`, `checkLines_complete` | EffectReplay | the executable validator over a wire log of lines (action, ops, observation) is sound; when no search gave up its answer is exact, so an empty answer is a rejection; with enough loop fuel, for listed handlers, it finds every behaviour |
| `wStep_lStep`, `steps_reach` | EffectReplay | every accepted line is a step of the model, so accepted logs end in states the model checker explores |
| `steps_sim`, `verdict_accepts`, `driver_accepted` | EffectReplay | **the driver theorem**: a log written by a driver whose handler simulates the model's is never rejected, and with listed handlers and enough fuel it is accepted, ending in a related state |
| `refines_keyed`, `within_keyed`, `covers_keyed`, `hsim_keyed`, `keyed_frame`, `keyed_frame_prog`, `keyed_verdict_accepts`, `keyed_driver_accepted` | EffectKeyed | one handler instance per key (`K → τ`): contracts and simulation lift pointwise, an op or program at one key leaves the others unchanged, and the driver theorem holds per key from the unkeyed obligation |
| `gverdict_exact`, `gverdict_exact_in`, `hverdict_exact`, `hverdictK_exact`, `gverdict_complete_in`, `close_nodup`, `hsteps_reach` | EffectHidden | the validator with its frontier closed under hidden steps, between lines, before every op and before every observation, is exact when it answers; for any number of hidden steps it answers only where their reach is finite (up to an equivalence the model respects, if one is given), and for at most `k` per gap it answers whenever no search gave up |
| `hsim_hid`, `gverdict_accepts`, `gverdict_accepts_in`, `gverdict_accepts_up`, `hverdictK_accepts_mul`, `hdriver_accepted`, `hdriverIn_accepted`, `hdriverKIn_accepted` | EffectHidden | **the driver theorem with hidden steps**, between lines and inside actions: the log is never rejected when the model's hidden steps simulate the driver's, stutters allowed, and with enough fuel it is accepted |
| `hsteps_iff_frontier`, `hsteps_iff_witness`, `hsteps_iff_conforms` | EffectHidden | a log with hidden steps between lines is accepted from an initial state exactly if Typed TLA has a witness path for its lines padded with unlabelled observations, in the system whose unlabelled steps are the hidden relation |
| `abort_ends`, `acheck_exact`, `acheck_exact_in`, `acheck_after_abort`, `acheck_only_harness` | EffectAbort | the checker for a log of lines and abort lines is exact when it answers, also with hidden steps inside actions; it accepts an abort line only with reason `harness`, at least one op, and nothing after it |
| `errL_iff`, `errL_sim`, `acheck_harness`, `acheck_at_end`, `acheck_fault`, `adriver_accepted`, `adriver_fault_found`, `rollback_related` | EffectAbort | **the driver theorem for aborted logs**, from the driver's failed run and `HSim` alone: a run that failed at an op after one that returned is an accepted abort line; a run that failed in a step-layer part is reported as an error of the model; a run that failed with no op returned leaves the driver related to the model once the workload's state is put back |
| `stuck_refines` | Effects | the limit: `Refines` is safety only; a handler with no outcomes refines everything |

`NetEffect.lean` proves a token-ring invariant once against a network contract, including for a
`drain` loop that asks the network with a `pending` operation, and gets it for a bag network and
a FIFO network. `bag_driver` (never rejected) and `bag_driver_accepted` (accepted) instantiate
the driver theorem for any network driver, over any state, that simulates the bag: `fifo_driver`
from `fifo_within_bag` alone, `flakyFifo_driver` for a FIFO whose harness may also fail a
`recv`, and `countFifo`, which keeps its own count of deliveries. `send` returns `Except NetErr
Unit`, and `pass` keeps the token when a send is dropped; a lossy network refines the same
contract (`lossy_refines`), so the same invariant proofs cover it. `wire_log` replays a
three-line log under the bag handler by kernel evaluation; the examples accept a dropped send
under the lossy network as an ordinary line, and reject a wrong delivery, a wrong observation, a
dropped send under the bag, and a model failure.

## Velvet's core, and where this departs from it

Velvet's `FreerMonad e` (`ret`, `vis`, `iter`; `Defs.lean`) is a free monad over a signature
`e`. Each effect has a specification `WP (e α) α Pred EPred` with a monotonicity field
(`wp_trans_monotone`), an interpretation `HasInterpreter e m`, and one obligation,
`LawfulEffWP.ewp_le_wp_interp`: the specification's precondition implies the interpretation's
(`Effects.lean:14-20`). `FreerMonad.soundness` (`WP.lean`) lifts it to every program, loops
included. Signatures add with `EffSum` (here `ESum`, with `Handler.sum` and `OpSpec.sum`), and
`BaseEff m` makes the base monad a signature.
Velvet re-derives its nondeterminism this way (`NonDet.lean`: `NonDetF = FreerMonad (EffSum
(BaseEff m) (PickEff mode m))`, demonic soundness as `instLawfulEffWPPickDemonic`, the old WP
equal to the new by `NonDetT.wp_toFreer`).

Here `Prog E σ ε` corresponds to `FreerMonad (EffSum (BaseEff (Act σ ε)) E)`, with `loop` as
`iter`; no translation is proved, and `Prog` is a syntax tree with a `bind` node, not a lawful
monad up to equality as `FreerMonad` is. Writing `soundness` directly takes 15 lines, where
Velvet's needs `CCPO`, `MonoBind` and `WPPartial` on the target. `Handler` is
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
3. **Monotonicity without a field.** `Prog.wlp` reads an operation up to consequence (some
   `Q' ≤ Q` with `sp c Q'`), so `wlp_mono` holds for every `OpSpec`, and specifications need no
   `wp_trans_monotone` field.
4. **Loops by invariant.** `Prog.wlp` of a `loop` asks for an invariant (Velvet's partial
   `iter` rule), and `soundness` discharges it with the loop core's `wlp_loop_inv`. A
   total-correctness rule is not pursued: an empty choice halts, so a handler with no outcomes
   satisfies `wp` too, and the obligation that rules it out is `Covers`.

`Prog` is a second tree over `Act`. Merging `op` into `Act` would thread `E` through the loop
core and give `Run` a handler, so it is not planned. If the loop core is ever generalised, the
shape is one leaf-parametric tree (`Act := Tree (Step σ ε)`, `Prog := Tree (Step ⊕ E)`), which is
Velvet's `EffSum` literally.

## Spock surface

Spock already has what handlers need: actions on any struct, called as `self.net.recv(n)`
(lowered in `spock_types/src/lower.rs` `action_call`); `let x = self.other(..)` branching once
per successor (RFD0001, Actions); and per-model type bindings (`type Proc = {a, b}`). Today an
action must return a struct (`lower.rs`, "action ... must return a state, a struct"). Ops with a
result need one change there: a tuple return `(Self, T)`, below.

```rust
// The effect: an interface of action signatures. New: the `interface` declaration.
enum Msg { Token }
enum NetErr { Dropped }

interface Net {
    action send(self, to: Node, m: Msg) -> (Net, Result<(), NetErr>);
    action recv(self, at: Node) -> (Net, Msg);
    action pending(self, at: Node) -> (Net, Bool);
}

// A handler: an ordinary struct, with ordinary actions. Nothing new.
struct Bag { flight: Seq<(Node, Msg)> }

impl Bag {
    action send(self, to: Node, m: Msg) -> (Bag, Result<(), NetErr>) {
        (Bag { flight: self.flight.push((to, m)) }, Ok(()))
    }
    action recv(self, at: Node) -> (Bag, Msg) {
        let i = one_of(0..self.flight.len());           // a branch for each message
        let (t, m) = self.flight[i];
        require t == at;
        (Bag { flight: self.flight.slice(0, i) ++ self.flight.slice(i + 1, self.flight.len()) }, m)
    }
    action pending(self, at: Node) -> (Bag, Bool) {
        (self, self.flight.any(|(t, _)| t == at))
    }
}

struct State { tok: Map<Node, Bool>, net: Net }

impl State {
    action pass(self, i: Node) -> State {
        require self.tok[i];
        let (net, r) = self.net.send(other(i), Token);
        match r {
            Ok(()) => Self { ..self, net, tok: self.tok.update(i, false) },
            Err(Dropped) => Self { ..self, net },   // node i keeps the token
        }
    }
    action deliver(self, n: Node) -> State {
        let (net, m) = self.net.recv(n);       // committed: no guard after this op
        match m {
            Token => Self { ..self, net, tok: self.tok.update(n, true) },
        }
    }
}

model ring {
    type Net = Bag;            // or Fifo, or Lossy; the front end checks Bag implements Net
}
```

Rules. The first and the last five are new:

- `interface` declares action signatures; `type I = H;` in a model binds it, and the front end
  checks `H` has each action with that signature. After binding, `I` is `H` (monomorphised):
  nothing downstream of the front end sees interfaces.
- State passing stays explicit: an op returns the new handler value, alone (`-> Self`) or with a
  result (`-> (Self, T)`), and the action puts it back with `Self { ..self, net, .. }`. No
  implicit rebinding of `self`; a state is a value. Tuple returns are therefore required, and
  they make the driver trait derivable: `-> (Self, T)` becomes `-> Result<T, DriverError>`.
- Op calls go in `let` position only, where action calls already go. That settles guards,
  `fn` bodies and quantifiers: none of them can perform an op.
- Handler actions see only their own struct, so a handler cannot touch the rest of the model.
- **Opacity (new).** Actions reach an interface-typed field only through its ops: no field
  access, no construction, no comparison. Invariants and properties may read it, since the
  model checker must and most protocols need it (messages in flight).
- **Linearity (new).** An interface-typed field is used linearly in an action: each op's
  returned handler value is the one the next op on that field receives, and the last one is
  put back. An action cannot drop, duplicate or restore an old handler value (without this rule
  a model could send and then put the old network back, and no driver could follow).
- **Commit (new).** After its first op an action cannot block. At the effect boundary the
  implementation has already performed the op, so a branch with no successor would leave the
  implementation moved and no line to describe it. Two checks enforce it, each covering what
  the other cannot. The front end rejects the action's own guards after an op: no `require`,
  refutable `let` or `one_of` over a possibly empty set. The model checker reports a branch that
  performed an op and then has no successor as a model error, as it reports a deadlock; this
  catches a handler's guards on a later op (two `recv`s with one message in flight). A handler's
  guards on the action's first op stay (`Bag.recv`'s `require t == at`): they disable the action
  before anything happened. `no_line` in `NetEffect.lean` is the run the checker reports: the
  first receive happens and no line describes it.
- **Errors are results (new).** A fallible op says so in its signature, `(Self, Result<T, E>)`,
  and the model handles the error as a value (`pass` keeps the token on `Dropped`). There is no
  `raise` and no error ending. An action has three endings: it ends well (a line), it is
  disabled before its first op (no successor, nothing happened), or it fails. In Lean the error
  is part of the op's result type (`send : Net (Except NetErr Unit)`). `ε` is left for
  failures, of the model or of a driver's harness (`DriverError`); a failure is not an event and
  ends no line.
- **Instances (new).** An instance is a field. For one per node, a container is allowed under
  one rule: an op runs on `self.nets[k]` only, and its returned value goes back at the same key
  (`nets.update(k, net)`) before the next op on `nets[k]`; no element is read, copied or moved
  otherwise. Opacity and linearity are then per key. In Lean this is a handler state `K → τ`
  with a lens per key (`Handler.keyed`, `keyed_frame`; see "Extensions").

Opacity and linearity are what the Lean world `ρ × τ` models: the workload is a program over
`ρ` (`inWorld`) and cannot name `τ`, so the frame holds by construction (`psim_world`), not as a
side condition.

A model that should hold for every handler states its properties over its own fields.

## Contracts are handlers

A specification several handlers satisfy needs no contract language: it is another handler.
`refines_specOf_iff` proves `Refines h₁ (specOf h₂) ↔ Within h₁ h₂`: every outcome of every
operation under `h₁` is one under `h₂`. With the same handler struct, Spock checks that as
successor inclusion op by op; with different structs it is a refinement mapping, which RFD0005
checks. `Within` quantifies over all handler states. The invariant-relative version needs only
an invariant of the handler's own state preserved by each operation: `hsim_inv` gives the
simulation `R a b := a = b ∧ I a`, which carries logs (`runL_sim`). It is not a `Refines`, so
`soundness` does not use it. Because the workload cannot write the handler's state,
the handler states an operation runs in are exactly those its own operations reach, so there
is no separate call-site condition (rev 4 needed one, `CallAt`, because programs could write the
handler's state).

What `Refines` transfers is safety only (`stuck_refines`): a handler that never returns refines
every specification. The condition that transfers enabledness and deadlock freedom is coverage,
`Covers h₁ h₂`: every good outcome of `h₂` is one of `h₁` (`runL_ok_covers`,
`toTransition_covers`). Per-operation liveness is not enough, even with `Within`
(`live_within_not_enough`: a biased coin is within a fair one and never stuck, but the program
`flip; assume heads` is disabled under it. The witness is a `Prog`, not a legal action under
the commit rule; its point is that liveness per operation says nothing about which results an
action needs). `covers_iff_wpA` says `Covers` is exactly the
angelic obligation. `covers_iff_hsim` says `Covers h₁ h₂` is `HSim Eq h₂ h₁`: good-outcome
inclusion is one relation read two ways. `Within` implies it (`hsim_of_within`) and also
includes failures.
In `NetEffect.lean`, `bag_covers_fifo` holds and `fifo_not_covers_bag` fails, so "FIFO refines
bag" keeps invariants, and FIFO's deadlocks are checked on the FIFO model itself.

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
       fn send(&mut self, to: Node, m: Msg) -> Result<Result<(), NetErr>, DriverError>;
       fn recv(&mut self, at: Node) -> Result<Msg, DriverError>;
       fn pending(&mut self, at: Node) -> Result<bool, DriverError>;
   }
   ```

   and in TypeScript or Ruby the same signatures. The inner `Result` is the model's: a dropped
   send is a result the model allows. The outer `DriverError` has two cases: `NotEnabled`, the
   op cannot happen now (a `recv` with nothing to deliver; allowed on an action's first op only,
   with the implementation unchanged), and a harness failure. No line accepts either. The model chooses the op and its arguments; the
   implementation's result is observed, and must be one the model handler allows from a related
   handler state. That is `HSim R driver model`, with `R` relating the implementation's state to
   the model handler's, and the driver theorem turns it into acceptance of every log the driver
   writes (`driver_accepted`).

For trace validation, ops refine RFD0008 lines rather than replace them: a line becomes
`{action, args, ops: [{on, op, args, res}], state?}`, where `on` names the instance (the field,
or the field and key: `net`, `nets[k]`); in Lean it is part of the op, as an `ESum` tag or a key. The action and state keep checking base-layer
writes (`tok`), which op events alone never see. Each line is still written atomically with its
step (RFD0008's rule), so an action's ops are contiguous even when nodes interleave. An op the
implementation initiates on its own (a node that decides to `recv`) is an observed action, and
steps the log cannot see go in `hidden`, as today.

The Lean side. `RunL` logs each operation with the result it returned; a failure ends the run
and logs nothing, so the wire encodes results only. A `Line` is `{lab, ops, obs}`: the action, its operations
as written to the wire, and optionally an observation of the state after, read through a `view`
(RFD0008's `state?`; in `NetEffect.lean` it is the workload's state, which catches base-layer
writes such as `tok`). `WStep` is what a line means: a run of the action, performing those
operations, that ends well. Errors the model names are results, so they replay as ordinary
entries (`dropped d`); a run that ends in `ε` is never a line.

`replay h M x` runs `x` on the state paired with the wire log still to be matched: each
operation runs its handler, keeps only outcomes whose result is the next entry, and consumes it.
An operation's own outcomes are all computed; only those matching the log continue. The wire
format is a `Type` `W` with decidable equality and an injective encoding `enc : Event → W`
(`Matcher`); events live in `Type 1`, since an event carries its result type, so the log on the
state has to be wire data. Injectivity makes a wire line determine its events (`wStep_iff`).
`verdict` folds a frontier over a log with `Act.eval`: `none` when some search gave up (a loop
out of fuel, a choice over a predicate), and otherwise exactly the end states (`verdict_exact`),
so an empty list is a rejection. `countHeads_log` and `wire_log` are proved by running it in the
kernel.

The driver theorem. `HSim R h₁ h₂` asks that every good outcome of a driver's operation be one
of the model's from related states; the driver's failures need no counterpart, since they end no
line. If it holds, the actions simulate (`PSim R`), the views agree on related states, and the
driver's log is a behaviour of `h₁`, then the log is never rejected: whenever the validator for
`h₂` answers, some end state it lists is related to the driver's (`verdict_accepts`). With listed
model handlers and enough fuel, the validator does list one (`driver_accepted`); `verdict` itself
can still be `none` when another branch of a line never stops. In a world, `hsim_world` and
`psim_world` supply the hypotheses from `HSim R` on the handlers alone, so a driver's whole
obligation is to simulate the model handler (`bag_driver`). Hidden steps and actions aborted
after an op are modelled in "Extensions" below. Not modelled yet: lines whose action the
implementation initiated.

Where a log ends. Between lines the implementation's state must not change, except by hidden
steps ("Extensions"). An action whose first op is not enabled, or fails before changing
anything, writes no line and the action did not happen. The step-layer parts before that op may
have written the workload's state (`kpass` clears `tok` before its send), so the generated
runner puts the workload's state back; the driver is then related to the model's state before
the action and the log goes on (`rollback_related`; `flaky_rollback`, `log_continues` in
`NetEffect.lean`). The log ends when an action that has already performed an op does not
complete, or when a first op fails and may have changed the implementation: no line follows
(`stranded`: a logged send, then a failed receive). The driver theorem covers the lines before
that, which is what `Steps` states. With the proposed abort line ("Extensions") an action
stopped after an op is written too, and the theorem covers it (`acheck_harness`); the log still
ends there (`abort_ends`, `acheck_after_abort`).

The Lean `Net` has one unaddressed network (`recv` and `pending` take no node), where the
surface example addresses nodes; an address is one more argument of the op and changes nothing
above.

## Extensions: instances, hidden steps, abort lines

Three extensions of the proofs above. Each is proved in Lean (no `sorry`, the three standard
axioms) and instantiated in `NetEffect.lean`. None changes a definition of the base layer; the
only surface change is the abort line, which is a proposal. "Not proved" paragraphs list what
is missing.

**Per-key instances** (`EffectKeyed.lean`). `Lens.key τ k` is the lawful lens from `K → τ` to
the instance at `k` (`K` with decidable equality). `Keyed K E β := K × E β` puts a key on every
op, and `Handler.keyed h` runs `(k, c)` as `h c` zoomed to `k`. This is the instance rule as a
construction: the op runs on the instance at `k` and its value goes back at the same key.

- Contracts lift pointwise: `refines_keyed` (with `OpSpec.keyed`), `within_keyed`,
  `covers_keyed`. Simulation lifts through "related at every key": `hsim_keyed`.
- Frame: `keyed_frame` (an op at `k`, however it ends, leaves every `j ≠ k` unchanged) and
  `keyed_frame_prog` (a workload whose ops all name keys in `P` leaves every key outside `P`
  unchanged on every logged run, good or failed). `runL_keeps` is the general lemma: a predicate
  kept by every step-layer part and every op is kept by every logged run.
- Driver theorem: `keyed_verdict_accepts`, `keyed_driver_accepted`. The obligation is the
  unkeyed driver's, `HSim R h₁ h₂` on one instance; `hsim_keyed` and `hsim_world` do the rest.
  This is the case of independent instances: the driver is `Handler.keyed h₁`. A driver with
  one shared medium behind all keys is not of that form; it is covered by the base
  `verdict_accepts`, with an `HSim` against `Handler.keyed h₂` proved for that driver.
  `Matcher.keyed` writes the key with each wire entry (the `on` of the line format).
- `NetEffect.lean`: one `Net` per node (`Keyed Nat Net`), `keyed_bag_driver` and
  `keyed_bag_driver_accepted` from `bag_driver`'s obligation, `kdeliver_frame`, and a replayed
  keyed log. Keyed worlds compose with the other two extensions: `keyed_hidden_log`,
  `keyed_bag_driver_hidden`, `keyed_bag_driver_aborted`.

Not proved: that a program on one key runs exactly as the unkeyed program on that instance (a
projection theorem), and instances with different handlers or relations per key. `K → τ` is
total: every instance exists from the start, which fits one network per node and not instances
created at run time.

**Hidden steps** (`EffectHidden.lean`). A *gap* is a relation `G` on states: what the
implementation may do where the log says nothing. `Reach H` is any number of steps of a hidden
relation `H`; `ReachK H k` is at most `k`. Hidden steps happen in two places.

- Between lines. `HSteps G r` is a behaviour of lines of `r` with a gap before each line and
  after the last; a line never stutters (`hsteps_eq`: with the gap `Eq` it is `Steps`).
- Inside an action. An effect-boundary action spans several ops, and background work (a
  wire-to-inbox move, a timer) runs between them, and between the last op and the moment the
  harness takes the line's observation. `Handler.hid G h` is `h` with a gap before every op
  (`run_hid`), and `WStepIn G h M acts view` is a line with those gaps and one more before the
  observation. The log of an implementation with hidden steps is
  `HSteps G (WStepIn G h M acts view)`.

Rev 11 had no gap before the observation, and rejected a conforming log whose view reads state
a hidden step writes (`obs_after_hidden_rejected`: send 1, a hidden move, observe the inbox as
`[1]`; now `obs_after_hidden_accepted`). When no hidden step changes the view, the trailing gap
commutes with the observation and the rev 11 form is equivalent (`wStepIn_view`,
`hstepsIn_iff_of_view`). The step-layer parts of an action get no gap of their own. For hidden
steps that act on the handler's state only, a hidden step between two step-layer parts is one
before the next op or before the observation; that commutation is not proved, and a hidden step
that writes the workload's state between two step-layer parts is not modelled.

- Closure. A `Hidden σ eqv` packages the relation with a fuelled successor function, a gave-up
  flag, and a membership test on states (`Member`), sound up to a preorder `eqv` that the
  relation respects (default `Eq`). Tests: decidable equality (`Member.dec`), an injective key,
  a decidable relation (`Member.ofRel`), or `Member.never`, which needs nothing and suffices
  when hidden steps terminate. `Hidden.ofActs` builds a `Hidden` from a list of hidden actions
  with `Act.eval` (their ops are not logged); `Hidden.ofActsUp` does so up to `eqv`.
  `Hidden.close n k` is a breadth-first closure of `k` rounds. It lists only reachable states
  (`close_sound`) and, when saturated (`Hidden.closed`), a state that stands for every
  reachable one (`close_complete_up`). For `eqv := Eq` it lists exactly the states at most `k`
  listed steps away (`mem_close`), is exact for `ReachK` when no successor search gave up
  (`closeK_exact`) and for `Reach` when also saturated (`close_exact`), and with a test that
  finds every member lists each state once (`close_nodup`, for `Member.dec`).
  Keyed worlds have no decidable equality. With `eqv` "same workload state, same instance at
  each key in use" and a handler restricted to those keys (`Handler.keyedOn`, `hsim_keyedOn`)
  they deduplicate: 145 entries where `Member.never` keeps 1957 (`keyed_dedup`), and the
  unbounded verdict answers for hidden steps that do not terminate (`keyed_ring_saturates`).
- Validator. A `Closer` is a gap with a closure and an exactness flag. `gverdict C` closes the
  frontier before each line and after the last, and reuses `checkLines` per line; with
  `C.handler h` as the model's handler (the closure of one state before every op, with the
  same runs as `Handler.hid`: `Closer.run_handler`) and `C.acts acts` as its actions (the
  closure before the end of each) it also closes before every op and every observation. It
  answers `none` when a closure is not exact or a line search gave up. When it answers it is
  sound and, up to `eqv`, complete (`gverdict_sound_in`, `gverdict_complete_in`); for `eqv := Eq`
  that is exactness (`gverdict_exact`, `gverdict_exact_in`). Two instances:
  - `hverdict`, `hverdictIn` (between lines; also inside actions) for `Reach`. They answer only
    where the hidden reach of every frontier is finite. For a hidden clock, counter or
    retransmission the closure never saturates and the answer is `none` for every fuel, so
    these can accept but never reject.
  - `hverdictK`, `hverdictKIn` for `ReachK`. They answer whenever no search gave up, and are
    exact relative to `k` (`hverdictK_exact`): an empty answer rejects every behaviour with at
    most `k` hidden steps per gap. It is not a rejection for more than `k`.
    `hverdictK_of_reject`: a rejection by `hverdict` is one by `hverdictK` for every bound.
- Driver theorem: `gverdict_accepts` (between lines), `gverdict_accepts_in` (inside actions
  too). The extra obligation is `GapSim R G₁ G₂`: each gap of the driver is matched by a gap
  of the model from related states. For `Reach` it follows from `HiddenSim R H₁ H₂` (each
  hidden step of the driver is matched by zero or more of the model's; zero is a stutter); for
  `ReachK`, from `HiddenSim1` (zero or one), or from a simulation of each driver step by at
  most `m` model steps, with the bound `m * k` (`reachK_sim_mul`, `hverdictK_accepts_mul`,
  `hverdictKIn_accepts_mul`); the driver's own gaps must then be within `k`. The driver's `H₁`
  is any relation. `hsim_hid` carries the gaps inside actions; no
  left-mover condition is needed, because the validator closes where the driver may step.
  `hiddenSim1_ofActs` discharges the obligation for hidden actions that simulate. Named
  instances: `hverdict_accepts`, `hverdictIn_accepts`, `hverdictK_accepts`,
  `hverdictKIn_accepts`, and `hverdictIn_accepts_up` for a closure up to `eqv`. With enough
  fuel the log is accepted, for a `Hidden` with `eqv := Eq`: between lines
  (`hcheckLines_complete`, `hdriver_accepted`) and inside actions (`hcheckLinesIn_complete`,
  `hdriverIn_accepted`; `hdriverKIn_accepted` for at most `k` per gap). The proof replaces the
  closure inside the handler, which is not `Listed` where it is not exact, by a listed one with
  fewer runs (`Act.Sub`, `eval_sub`).
- Typed TLA (`formal/TypedTLA/TypedTLA/Trace.lean`). `lineSystem init H h M acts` is the labelled
  system whose unlabelled steps are `H` and whose steps labelled `(action, ops)` are the good
  runs of that action with those ops. `hsteps_iff_frontier`: from a frontier `F`, the end
  states of a log with hidden steps are exactly the states of Typed TLA's `frontierFrom` over
  some padding of the log's lines with unlabelled observations (`Padded`).
  `hsteps_iff_witness`, `hsteps_iff_conforms`: from `init`, they are the ends of a
  `WitnessPath` for one unlabelled observation followed by such a padding, so the log is
  accepted exactly if a padding `Conforms` (Theorem 5.1 of `Trace.lean`). Two conditions are
  part of the statement. The system's `nextLabel none` must be the hidden relation, not the
  full next-state relation that `Trace.lean` documents: with the full relation an unlabelled
  observation would let a logged action happen unlogged. And a hidden step here leaves no log
  entry, where Typed TLA has an unlabelled observation per step, so a log stands for all its
  paddings. The correspondence is for hidden steps between lines; steps inside an action are
  inside one labelled step.
- `NetEffect.lean`: with `deliver` hidden, a log of two passes is accepted through the closure
  and rejected without it (`hidden_log`, `bag_driver_hidden`). A wire-and-inbox network with a
  hidden move: the line "send 1, receive 1" of a conforming run is rejected with closure
  between lines only (`wi_rejected_between`) and accepted with closure before every op
  (`wi_accepted`); `wi_driver_hidden` is the driver theorem, `wi_driver_hidden_accepted` its
  form with fuel, and `flush_sim` a driver whose one background step is any number of the
  model's. `flush` has no multiplier, so only the unbounded verdict covers it; `move2_sim` (one
  or two moves per step) is covered by the bounded one. A hidden retransmission has unbounded reach:
  `hverdict` is `none`, and `hverdictK` rejects a wrong delivery (`dup_rejected`).

Not proved: the fuel theorems and exactness for a closure up to `eqv` other than `Eq`
(soundness, completeness up to `eqv` and the driver theorem are proved); that some fuel makes
the verdict itself answer, rather than list the driver's end state; the step-layer commutation
above; an abstraction of states that would make `hverdict` answer for unbounded reaches
(`eqv` must be respected by the model, which a counter or a growing queue is not); hidden
actions that fail after an op.

**Abort lines** (`EffectAbort.lean`). Proposed wire form, a surface change to the line format:

```json
{"action": "deliver", "args": [...], "ops": [{"on": "net", "op": "recv", "args": [...], "res": ...}],
 "abort": "harness", "at": {"on": "net", "op": "send", "args": [...]}}
```

`ops` holds the ops that returned before the action stopped, in order; there is no `state`.
`abort` is one of `"harness"`, `"not_enabled"`, `"workload"`. `at` is the op that was attempted
and did not return; it has no `res`, since a failure is not an event. It is absent when no op
was being attempted. The entry is the last of the log. Against rev 11
(`{action, args, ops, abort}`): `at` is new; an entry with empty `ops` is never accepted; and
only `harness` is an accepted reason, the other two being reports.

| `abort` | The harness writes it when | `at` | Verdict |
|---|---|---|---|
| `harness` | a harness failure (`DriverError`, not `NotEnabled`) at an op after one that returned, or after the last op and before the line was written | the op, or absent after the last op | accepted if the model can perform `ops` and arrive at `at` (or, with no `at`, end well); else a model error if the model fails with `ops`; else rejected |
| `not_enabled` | an op after the first returned `NotEnabled` | the op | never accepted; a model error if the model blocks at `at` after `ops` (the commit rule); else rejected, an error of the driver |
| `workload` | the generated runner's step-layer code failed | absent | never accepted; a model error if the model fails with `ops`; else rejected |

The verdict has three values: accepted as aborted, model error, rejected. A model error is a
finding about the model, reported like a violation of the commit rule; a rejection is a
finding about the implementation or the driver.

`workload` is a report, not a legal ending. Rev 9's surface has no `raise` and no error
ending: errors are results, and `ε` is for failures of the model or of a driver's harness. So
no conforming run of a legal model ends in a workload failure, and an entry that says one did
cannot be evidence that the implementation conforms. Rev 11 accepted it when the model failed
with the same ops, which accepted exactly the logs that witness a broken model. It stays on
the wire because the runner must be able to say why it stopped, and the validator's answer to
it is the useful one: the model fails there too (`acheck_fault`, a model error), or it does not
(the runner failed where the model cannot: rejected). At the surface nothing produces it today;
in Lean it is a run that fails in a step-layer part (`Site.part`).

One encoding per event, with zero ops returned:

- `NotEnabled`, or a harness failure that changed nothing, at the first op: no line. The runner
  puts the workload's state back and the log goes on ("Where a log ends").
- A harness failure at the first op that may have changed the implementation: no line, and the
  log ends. Rev 11 also allowed an abort line with empty `ops` here, accepted in every state
  for an action that starts with an op; it is now rejected (`zero_op_harness_rejected`), since
  it carried no evidence.
- A failure in a step-layer part before the first op: `workload` with empty `ops` may be
  written; it is a model error or a rejection like any other, and the log ends.

- Where a run failed: `ErrL N h x s tr site e s'` is a failed logged run with its site, an op
  named by `N : OpName` (`Site.op a`) or a step-layer part (`Site.part`); every failed run has
  one (`errL_iff`). `cutP stop x` is the interruptible action: `x`, which before each op that
  `stop` allows may stop and return `none`, and otherwise returns `some` of its result.
- Meaning: `Aborts h M N acts s lab reason ops at` (accepted) and `Fault ...` (model error), as
  in the table. Accepted with `at = a`: `ops` is not empty and some run of `cutP` stopped at an
  op named `a` performs exactly `ops` (`StopsAt`); the stop stands for the failed op, whose own
  effect is not claimed. With no `at`: some good run of the action performs `ops`. So an
  abort line is not a free truncation: every guard of the model up to `at`, the handler's
  included, held on the logged ops, and the next op of the model is the one the harness
  attempted. Whether the handler's guard held at `at` itself is not checked; a harness may fail
  at an op that was not enabled. A harness failure after the last op of an action whose model
  then fails has no accepted line: the model cannot end well, and the validator reports the
  model's failure (`sendBoom_harness_at_end`).
- The log ends: `AStep` reads entries over `AState` (a state, `aborted`, or `fault`), and no
  entry is accepted or reported after an abort line (`abort_ends`). `hsteps_abort_iff`: a log
  ending in one is its lines, then the abort line from where they end.
- Validator: `acheck C` checks a log of lines and abort lines, with a `Closer` (for `Eq`) for
  hidden steps between entries (`Closer.id` for none). It answers `none` if a search gave up,
  and otherwise how the log ends (`AEnd`): in listed states, or at an abort line with two
  flags, accepted and model error. The answer is exact against `Steps (AStep ...)`
  (`acheck_exact`; `acheck_exact_gap` with hidden steps between entries; `acheck_exact_in` with
  hidden steps inside actions, against `AStepIn`). So these are verdicts: an entry after an
  abort line is rejected (`acheck_after_abort`), and an accepted abort line has reason
  `harness`, at least one op, and nothing after it (`acheck_only_harness`). The checks are the
  line check on the stopped action (`stopP`), `errFound` (a replay that ends in a failure), and
  for `not_enabled` an evaluation of the attempted op in each state the model can stop in
  (`blocksOk`), which is what tells the model's error from the driver's
  (`recv2_notEnabled`, `sendRecv_notEnabled`).
- Driver theorem, from the driver's failed run. `errL_sim`: under `HSim` on good outcomes, a
  run that failed at an op is, in the model, a run with the same log stopped at that op, and a
  run that failed in a step-layer part is the model's failure with the same log and error.
  Nothing is assumed about which of the driver's ops can fail (rev 11 needed "none can" for
  `workload`). `acheck_harness`: the driver's lines, then a run that failed at op `a` after an
  op that returned, written with reason `harness` and `at = a`, are accepted whenever the
  validator answers. `acheck_at_end`: the same for a run that ended well before the harness
  failed. `acheck_fault`: a run that failed in a step-layer part, written with reason
  `workload`, is reported as a model error and not accepted. `acheck_end`, `acheck_end_in`
  are the general forms, with hidden steps between entries and inside actions. With enough
  fuel the validator finds the stopped run (`adriver_accepted`) and the model's failure
  (`adriver_fault_found`, from `errFound_complete`). The driver's failed op needs no
  counterpart, because the model's run stops before it.
- Resumption is not in the format. `abort_related` states the condition under which it would
  keep the driver theorem: every failed op of the driver leaves its state related to the model's
  state before the op. The model's state is then one in the middle of an action, which the model
  checker does not explore, so `steps_reach` would fail for the lines after.
- `NetEffect.lean`: `stranded` failed at the receive (`stranded_site`) and its abort line is
  accepted (`stranded_abort`, `bag_driver_aborted` for any simulating network driver,
  `abort_at_end`); `sendBoom` under the flaky driver fails in a step-layer part and is a model
  error (`sendBoom_site`, `sendBoom_fault`, `workload_fault`); `recv2_notEnabled` (model error)
  against `sendRecv_notEnabled` (rejected); `hidden_abort` (a hidden delivery before an abort
  line), `wi_abort` and `wi_notEnabled` (hidden moves inside the aborted action);
  `keyed_bag_driver_aborted`.

Proposed and not in Lean: the JSON form, and the runner's rule for putting the workload's
state back. Not proved: that the model's own guards never block in a step-layer part after an
op (a run that blocks there has no entry; the front end's commit rule is meant to exclude it);
`acheck` for a closure up to an equivalence other than `Eq`; that some fuel makes `acheck`
itself answer, rather than find the run.

## Which effects

| Effect | Ops | Model handler | Effect-boundary driver |
|---|---|---|---|
| `Net` | `send`, `recv` | bag, FIFO, lossy, duplicating | a network layer or in-process bus |
| `Disk` | `write`, `fsync`, `read`, `crash` | buffer + durable map; `crash` drops unsynced writes | a storage engine or file system |
| `Clock` | `now`, `sleep_until` | ghost time with a skew bound | real or fake clock |
| `Crash` | `crash`, `restart` | resets volatile fields | kill and restart a process |
| `Fail` | `refuse` | returns `Unmodelled` as a result | reports behaviour outside the model as that result, not as a `DriverError` |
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

1. Lean (done: the effect layer on the loop core, separated workload and handler states, the
   driver theorem, sums, errors as results, lines with observations, an exact verdict, per-key
   instances, hidden steps between lines and inside actions with fuel theorems, closures up to
   an equivalence, abort lines with reasons and the attempted op). Next: a verdict that names
   the first failing line, a projection theorem for keyed programs, fuel theorems for closures
   up to an equivalence, and the step-layer commutation for hidden steps.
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
