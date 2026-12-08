# User-defined effects for Spock, on Velvet's effect core

- Status: Draft design note, rev 9. Rev 1 reviewed 2.5/5, the follow-up theorems 3/5, rev 4's
  port 3/5, and adversarially against Velvet rev 4 3.5/5, rev 5 4/5, rev 6 4.5/5, rev 7 4.75/5,
  rev 8 4.9/5; each review's fixes are applied. Rev 5 separated the workload's state from the handler's (a world `ρ × τ`)
  and proved the driver theorem by simulation. Rev 6 made errors results the model handles
  (`(Self, Result<T, E>)`; lines end well). Rev 7 carries that through: failures are not events,
  simulation is on good outcomes (so drivers that can fail qualify), an action commits at its
  first op, and the driver theorem has a positive form. Rev 8 states where a log ends and makes
  the commit rule a checker error; rev 9 makes both precise and instantiates the driver theorem
  for a driver with its own state. Lean prototype; not proposed upstream.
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
  with a lens per key; it is not built.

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
obligation is to simulate the model handler (`bag_driver`). Not modelled yet: hidden steps,
lines whose action the implementation initiated, and actions aborted after an op (the log ends
there; resuming would need an abort line).

Where a log ends. Between lines the implementation's state must not change. An action whose
first op is not enabled, or fails before changing anything, writes no line and leaves the
implementation as it was: the action did not happen, and the log goes on (`failed_first_op`
and `log_continues` in `NetEffect.lean`). The log ends when an action that has already performed
an op does not complete, or when an op fails and may have changed the implementation: its line
is not written and no line follows (`stranded`: a logged send, then a failed receive). The
driver theorem covers the lines before that, which is what `Steps` states.

The Lean `Net` has one unaddressed network (`recv` and `pending` take no node), where the
surface example addresses nodes; an address is one more argument of the op and changes nothing
above.

## Behaviours: substitution and conservativity

`EffectSubst.lean` lifts the step-level comparisons to behaviours under Typed TLA's temporal
layer. A model with effects, `EModel`, is a workload over `ρ` (initial states, labelled
actions). `M.toSpec h I` binds its interface to a handler `h` over `τ` with initial handler
states `I`; the result is an ordinary `Spec` over the world `ρ × τ`.

- **Substitution** (`behaviour_subst`). If `HSim R h₁ h₂` and `R` relates initial handler
  states, every behaviour of `M[h₁]` has a behaviour of `M[h₂]` related to it at every index.
  The workload states are equal index by index, so the observed behaviours are equal.
  `obs_subst_safety`: any property of the workload's behaviours proved of the model holds of the
  driver, with no further condition. `obs_eq`: with a simulation each way, the observed
  behaviour sets are equal.
- **Fairness** (`fair_subst`, `obs_subst`, `fair_obs_eq`). `WF_v(l)` and `SF_v(l)` transfer for
  views that agree on related worlds, under two side conditions. First, the fair labels are
  among the model's labels: the matched behaviour follows a fair schedule over them
  (`fair_sched`), so one behaviour serves every label, and `fair_subst_needs_labels` shows the
  condition is needed. Second, `Reflects`: on an invariant of `M[h₁]`, wherever `M[h₂]` can take
  `l`, `M[h₁]` can (invariants of the model's side go in `R`). `reflect_of_hsim` derives it from
  a simulation the other way, and `hsim_conv_of_det_total` gives that simulation when the
  driver answers wherever the model can and the model handler is deterministic on good
  outcomes. For a nondeterministic model handler (a lossy network) `Reflects` must be proved by
  hand and can fail. `fair_subst_needs_reflect` shows it cannot be dropped (a blocked handler
  simulates any handler). `R` need not be a function, so model handlers whose state is not a
  function of the driver's (lossy bags, history) qualify.
- **Errors** (`errFree_subst`). `HSim` matches good outcomes only, so a driver that always fails
  simulates every handler (`Forced.failing_driver_simulates`). With `ESimW` (the driver fails
  only where the model can), freedom from errors of the model transfers to the driver
  (`runL_sim_w`); `ESim` additionally keeps the error value and the log (`runL_sim_all`). Divergence of a driver's
  operation is out of scope: it ends no line.
- **Scope.** A handler owns no actions, so the match is lockstep. A driver with background steps
  (retransmission, asynchronous `fsync`) is a model with a hidden action and needs Leslie's
  `FairObsSim`.
- **Conservativity** (`toSpec_isBehavior`, `toSpec_errFree`, `toSpec_inline`). The bound
  model's behaviours are exactly those whose steps are logged lines (`LStep`) of the model's
  actions, and its errors are the logged runs that fail. `handle_inline`: binding is syntactic
  substitution `op c ↦ h c` into a program with no operations; `closed_handle` says such a
  program means the same under every handler; `toSpec_inline` states the bound model as that
  spec. `ttla_step`, `ttla_errs`, `ttla_isBehavior`: a Typed TLA spec read as a model with no
  interface has Typed TLA's successors (`evalAction`), error flag and behaviours under every
  handler, with the handler's state frozen. Binding lands in `Act`, not in Typed TLA's
  `Action`, which has no sequential composition.
- **The INSTANCE objection.** `INSTANCE` with substitution also gives "a bound model is a
  closed spec", and `WITH x <- f(y)` is a refinement mapping. Three things differ, checked
  against Specifying Systems (18 June 2002 printing). First, in a nonconstant module a declared
  constant operator may only be instantiated by a constant-level expression, and a variable by
  one of level 0 or 1 (Section 17.5.5, p. 330), so no parameter of `INSTANCE` can be an action,
  let alone one with hidden state. Second, instantiation does not distribute over `ENABLED`,
  nor over `WF` and `SF`, which are defined from it (Section 17.8, pp. 335-337). Lamport's own
  example, `instance_enabled_not_distributive`: with `u, v ← x`, `I!C ≡ TRUE` but
  `I!B(I!A) ≡ FALSE`, so inlining and instantiating do not commute. In Vrai the workload cannot
  alias the handler's state (the world is a product), binding is inlining on the nose
  (`toSpec_inline`), and `ENABLED` is computed on the bound spec. A defined higher-order
  operator can take an action, but with no polarity discipline: under `¬ ENABLED` a stronger
  action gives a weaker spec (`negative_context_not_monotone`). A `Prog` only runs its
  operations, so safety substitution is unconditional (`behaviour_subst`); `ENABLED` comes back
  only through fairness, which is the `Reflects` obligation. Third, TLA+ has no distinction
  between failing, blocking and diverging, and no logs.

`EffectForced.lean` backs each of the paper's three decisions with a counterexample to the
alternative:

1. Failure, blocking and divergence stay apart. Three one-operation handlers give models with
   no transition (`three_same_transitions`), so the same TLA behaviours. Fail and block agree
   under `wlp Q ⊤` and differ on `Errs` (`fail_block_forced`). Block and diverge have the same
   runs and differ only on `Halts` (`block_diverge_forced`), and merging them is wrong, not just
   lossy: a blocked branch is the unit of choice and a divergent one is not
   (`block_unit_of_choice`). Fail and diverge agree under `wp Q ⊥` and differ on `Errs` and
   `Halts` (`fail_diverge_forced`). In congruence form: no observation from which total
   correctness or reachable errors can be read merges a pair (`no_merge_block_diverge`,
   `no_merge_fail_block`, `no_merge_fail_diverge`).
2. Handlers are step-layer programs with every outcome. Contracts choose from predicates; no
   finitely branching interpreter has every outcome (`list_misses`), nor any stream of outcomes
   (`stream_misses`, by diagonalisation), and a deterministic one misses even a coin
   (`det_misses`). The checker's `Act.eval` is sound always and complete exactly on listed
   programs (`Act.eval_complete`). A relation on good outcomes cannot see errors
   (`relation_loses_errors`: `Covers` both ways, different `Errs`).
3. The temporal layer stays over states. Under commuting handlers `a; b` and `b; a` have the
   same transitions but opposite event orders inside one atomic step (`order_inside_step`), so
   an operator over operation events would observe inside an action. Binding and inlining give
   the same `Spec` with different logs (`events_not_invariant`), so no reading of the bound
   program recovers its log (`no_log_of_act`). Event properties remain expressible as state:
   a log kept in handler state, as `EffectReplay`'s `repH` keeps one. (A theorem that a
   logging handler's state equals the `RunL` log is not yet written.)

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
   driver theorem, sums, errors as results, lines with observations, an exact verdict). Next:
   per-key handler instances (`K → τ`), frontier
   deduplication (the validator's frontier can repeat states), a verdict that names the first
   failing line, and hidden steps.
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
