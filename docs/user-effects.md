# User-defined effects for Spock, on Velvet's effect core

- Status: Draft design note, rev 15. Rev 1 reviewed 2.5/5, the follow-up theorems 3/5, rev 4's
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
  Typed TLA witness-path corollary; it was reviewed 4.8/5. Rev 13 applies that review: a
  driver obligation for `NotEnabled` (`NESim`) under which a conforming driver is never
  rejected at an abort line, an entry for a first op that failed and may have changed the
  implementation, explicit decisions for the two events with no entry, a model that blocks at
  `at` reported under `harness` too, named and fuel driver theorems with hidden steps inside
  the aborted action, and rollback with gaps. Rev 14 simplifies the abort line to one entry
  kind, the partial line ("the harness died during this action"): the reasons, the model-error
  verdict and the event table are removed, and `NotEnabled` after an op and runner or model
  failures are errors reported outside the log. Rev 15 states the driver theorem over every
  attempt of the harness, failed runs included ("Failed attempts"): the theorem over good runs
  admitted a driver whose failed send changes the network, and its next line is rejected.
  Rev 16 makes every partial line the harness writes an attempt, lets the harness's policy
  depend on the ops that returned, and replaces the necessity statement by an exact
  characterisation over the validator's frontier (`safeF_iff`).
  Lean prototype; not proposed upstream.
- Author: Josh Vera
- Date: 2026-12-08
- Builds on: [F0013](F0013-composed-semantics.md) (step layer `Act`), Spock RFD0001 (language
  and IR), RFD0005 (refinement), RFD0008 (trace validation)
- Code: `formal/Composed/Composed/{Effects,EffectLift,EffectReplay}.lean`, the extensions
  `{EffectKeyed,EffectHidden,EffectAbort}.lean` (per-key instances, hidden steps, partial lines;
  see "Extensions"), `Effect{Attempt,Failed,AttemptDriver,Answer,Frontier,Adequacy}.lean` and
  `Examples/NetAttempt{,Hidden,Ops}.lean` (failed attempts),
  `formal/Composed/Composed/Examples/NetEffect.lean` (branch
  `claude/project-thread-r5bcni` of joshvera/vrai, on `main` d5f4622; rev 11
  is commit 730c4fd, rev 12 is commit 489511b, rev 13 is commit c10efb8, rev 13.1 is `main` caf0ad7, and rev 14 is this change on top
  of caf0ad7;
  Lean 4.36; no `sorry`; only Lean's three standard axioms)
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
| `gverdict_exact`, `gverdict_exact_in`, `hverdict_exact`, `hverdictK_exact`, `gverdict_complete_in`, `close_nodup`, `close_pairwise`, `hsteps_reach` | EffectHidden | the validator with its frontier closed under hidden steps, between lines, before every op and before every observation, is exact when it answers; for any number of hidden steps it answers only where their reach is finite (up to an equivalence the model respects, if one is given), and for at most `k` per gap it answers whenever no search gave up |
| `hsim_hid`, `gverdict_accepts`, `gverdict_accepts_in`, `gverdict_accepts_up`, `hverdictK_accepts_mul`, `hdriver_accepted`, `hdriverIn_accepted`, `hdriverKIn_accepted` | EffectHidden | **the driver theorem with hidden steps**, between lines and inside actions: the log is never rejected when the model's hidden steps simulate the driver's, stutters allowed, and with enough fuel it is accepted |
| `hsteps_iff_frontier`, `hsteps_iff_witness`, `hsteps_iff_conforms` | EffectHidden | a log with hidden steps between lines is accepted from an initial state exactly if Typed TLA has a witness path for its lines padded with unlabelled observations, in the system whose unlabelled steps are the hidden relation |
| `abort_ends`, `acheck_exact`, `acheck_exact_in`, `acheck_after_abort` | EffectAbort | the checker for a log of lines and one partial line (an action the harness did not complete) is exact when it answers, also with hidden steps inside actions; nothing is accepted after a partial line |
| `errL_iff`, `errL_sim`, `acheck_harness`, `acheck_cancel`, `acheck_at_end`, their `_in` forms, `adriver_accepted`, `adriverIn_accepted`, `rollback_related`, `rollback_related_hid` | EffectAbort | **the driver theorem for logs with a partial line**, from the driver's run and `HSim` alone: a run that failed at an op, was stopped before it, or ended and was not written, is an accepted partial line, also with hidden steps inside the action and with fuel; a run that failed with no op returned and nothing changed leaves the driver related to the model once the workload's state is put back (after a gap of the model, with hidden steps) |
| `run_classified`, `attempts_cases`, `attempts_casesK`, `skip_world_site`, `skip_world`, `skip_world_ops`, `attempts_sim`, `attempts_simK`, `acheck_attempts`, `acheck_attemptsK`, `verdict_attempts`, `hverdict_attempts`, `attempts_accepted`, `verdict_attempts_world`, `covering_attempts`, `line_logs_agree`, `null_not_covering` | EffectAttempt, EffectFailed, EffectAttemptDriver, EffectAdequacy | **the driver theorem over attempts**: an execution is good runs, failed runs the harness goes on after, and at most one partial line (a run that failed at an op, was stopped before one, or ended and was not written); if the driver simulates the model on good outcomes (`HSim`) and each failed attempt it goes on after is matched by a gap of the model (`FSim`: nothing, or hidden steps), the model explains the log of every execution. About the validator: with atomic failures it does not reject the log; with failures matched by hidden steps it does not reject the log of an execution with at most `k` failed attempts in a row, with a closure bounded accordingly. With coverage the driver writes exactly the model's logs of lines, and the driver whose every call fails covers nothing |
| `acheck_answers`, `acheck_answers_id`, `acheck_answers_closerK`, `verdict_answers` | EffectAnswer | **the validator answers** on every log, from every frontier and with any fuel, for a model whose handlers and actions list their outcomes and have no loop (`Searchable`), with no hidden steps or with a bounded closure of a hidden relation whose successors are listed |
| `safeF_closed`, `FClosed.safeF`, `safeF_iff`, `sim_fclosed`, `safeF_not_rejected`, `unsafe_rejected`, `safeF_iff_never_rejected`, `safeF_iff_never_rejected_id` | EffectFrontier | **never rejected, exactly**: the model explains every log of the driver from the validator's frontier if and only if some relation between driver states and frontiers is kept by every attempt (a failed attempt keeps the frontier, a line moves it to its post-image, a partial line is accepted from it); a simulation gives such a relation; for a searchable model this is the driver every log of which the validator answers on and does not reject |
| `part_fails_sim`, `blocks_ne_sim`, `nesim_world` | EffectAbort | the two failures that are not log entries: a run of the driver that failed in a step-layer part is a failing run of the model, and, with the obligation `NESim` (a driver returns `NotEnabled` only where the model's op has no outcome), `NotEnabled` after an op is the model blocking after an op |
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
  Implemented in Lean, for a calculus with one explicitly passed handle per action
  (`EffectSource.lean`): a well-typed term cannot see a handle's representation
  (`representation_independence`, `obs_irrelevant`), and the rule is needed for inspection
  (`peek_breaks`) and for construction (`forge_breaks`). That the front end's check implies the
  typing is not proved: the surface language is not formalised.
- **Linearity (new).** An interface-typed field is used linearly in an action: each op's
  returned handler value is the one the next op on that field receives, and the last one is
  put back. An action cannot drop, duplicate or restore an old handler value (without this rule
  a model could send and then put the old network back, and no driver could follow).
  Implemented in Lean as the same type system: a well-typed term has exactly the logged runs of
  its reading as a workload in a world (`adequacy`), and the handle it returns is the initial
  one after the logged operations (`frame`); `restore_not_adequate` is the model that sends and
  puts the old network back. Proved for one handle per action; two interfaces go through the
  sum signature (`deliverLogS_driver`), and per-field or per-key linearity is not proved.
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
  Implemented in Lean (`EffectCommit.lean`). For a driver whose calls always return, running a
  committed action that halts, the run that performed an op always goes on: to a failure, or to
  a good end whose line the model has (`driver_commit`, `driver_commit_verdict`); this needs
  only the front end's half, and fails without it (`sendGuard_driver`). On the model's side, a
  committed action whose later ops do not block where reached, that halts and cannot fail,
  goes on from every logged prefix to a line (`committed_extends`, `committed_wline`), and each
  of the four hypotheses is needed (`NetCommit.lean`). `discipline` in `EffectSourceCommit.lean`
  joins the three rules on source terms. Not implemented: an executable form of the checker's
  half, and the link from the front end's syntactic check to `Committed`. The rule has a cost:
  a guard on a received message is rejected, so a model must say what it does with a message it
  does not want (`deliverGuardS`, `deliverTotalS` in `NetTerms.lean`).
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
   with the implementation unchanged), and a harness failure. No complete line accepts either. A
   driver returns `NotEnabled` only where the model's op has no outcome from every related
   state (`NESim`, "Extensions"; with hidden steps it must first wait for its background
   work). The model chooses the op and its arguments; the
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
of the model's from related states; a failed outcome has no counterpart in the model and ends
no line. If it holds, the actions simulate (`PSim R`), the views agree on related states, and the
driver's log is a behaviour of `h₁`, then the log is never rejected: whenever the validator for
`h₂` answers, some end state it lists is related to the driver's (`verdict_accepts`). "A
behaviour of `h₁`" is `Steps (WStep h₁ ..)`: good runs, each from the state the one before it
ended in. A run that failed between two lines is not in it, so this theorem covers a driver
only up to its first failed run, or when its failed runs change nothing. "Failed attempts" below
states the theorem over every run and names the obligation on failed outcomes (`FSim`). With listed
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
`NetEffect.lean`). That the log then goes on is an obligation of the driver, not a consequence
of `HSim` ("Failed attempts"). The same holds for an action with no op whose harness fails before it
writes the line (`idle_rollback`). With hidden steps before ops the driver is related to the
model's state after a gap (`rollback_related_hid`), which the gap before the next line
absorbs. The log ends when an action that has already performed an op does not complete, or
when a first op fails and may have changed the implementation: no line follows (`stranded`: a
logged send, then a failed receive). The driver theorem covers the lines before that, which is
what `Steps` states. With the proposed partial line ("Extensions") both ends are written, the
second as a partial line with no op, and the theorem covers them (`acheck_harness`); the log
still ends there (`abort_ends`, `acheck_after_abort`).

Failed attempts (`Effect{Attempt,Failed,AttemptDriver,Answer,Frontier,Adequacy}.lean`,
`Examples/NetAttempt{,Hidden,Ops}.lean`). Implemented in Lean; no part of it is in Spock.

*The gap it closes.* `leaky` is a network driver with `HSim Eq leaky bag` whose `send` can time
out after the message went out. Its harness goes on after the failed `pass`, the next `deliver`
receives the message, and the bag rejects that line (`leaky_execution`,
`leaky_log_rejected`). `verdict_accepts` is not contradicted: its `Steps` starts where the
failed run ended, in a state no longer related to the model's.

*Executions.* An `Attempt` is one run of an action by the harness, by what it wrote:

| attempt | the run | written | then |
| --- | --- | --- | --- |
| `line` | ended well | its line | goes on |
| `failed` | failed, and the harness goes on (`keep`) | nothing | goes on from `back` |
| `abort`, an op attempted | failed at an op, or was stopped before it (a cancellation) | a partial line with the ops that returned and that op | the log ends |
| `abort`, no op attempted | ended well after at least one op, and the harness died before it wrote the line | a partial line with the ops that returned | the log ends |

The three causes of a partial line are `Died`, and each is one the model accepts from `HSim`
alone (`died_sim`, from `aborts_harness_sim`, `aborts_cut_sim`, `aborts_end_sim`;
`stranded_execution`, `cancelled_execution`, `ended_execution`).

`Recover` is the harness's policy: `keep`, whether it goes on given the ops that returned
before the failure and the error, and `back`, the state it goes on from (in a world: the
workload's state before the run, the handler's state at the failure). In a world the policy
is `Recover.worldOn on keep`, by the ops that returned: `Recover.world keep` goes on only when
no op returned; `Recover.worldOps keep` goes on wherever the run failed. An execution is
`Steps (AttStep ..)`, and `logOf` is its log. A failed attempt is a hidden step of the driver
(`Skip`), and an execution is lines with any number of failed attempts before each and after
the last, then possibly a partial line (`attempts_cases`). So the theorems of "Extensions" for
a driver with gaps apply with the gap `Reach Skip`. An execution with at most `k` failed
attempts in a row (`failsLe k 0`) has the gap `ReachK Skip k` (`attempts_casesK`).

Every run of an action is one of four things, by the policy (`run_classified`): a line, if it
ended well; a failed attempt, if it failed and the harness goes on (`keep`), wherever it
failed; a partial line, if the harness does not go on and it failed at an op; or a failure in
a step-layer part that the harness does not go on after. The last has no attempt. For a
simulating driver it is a failure of the model with the same ops and error (`part_fails_sim`),
reported outside the log.

*The obligation on failed outcomes.* `FSim keep R G₂ h₁`: a failed op of the driver with an
error in `keep`, from related states, leaves the driver related to a state the model's gap `G₂`
reaches. It is met in three ways.

1. `G₂ := Eq`. The failure is atomic up to `R` (`fsim_atomic`; the hypothesis `hf` of
   `rollback_related`). Validator: `verdict`, or `acheck Closer.id` for a log with a partial
   line.
2. `G₂ := Reach H₂`. The model matches the failure by hidden steps. `leaky` meets it against
   the bag with the hidden step "a message appears in flight" (`leaky_fsim_appears`), and the
   bag with that step explains every log of `leaky` under a harness that goes on
   (`leaky_hidden`). That is a statement about `Explains`. The validators for this gap are
   `hverdict` and `acheck (Hd.closer n k)`, which answer only where the hidden reach is
   finite; the reach of `appears` is not, and no closer for it answers on any frontier
   (`appears_no_closer`). What holds of a validator there is the bounded statement below.
3. The error is not in `keep`. Nothing is asked (`fsim_none`). The harness writes the failed
   run as a partial line and the log ends; `acheck` accepts it from `HSim` alone.

In a world `FSim` on the handler gives the obligation on attempts, `GapSim (World R) Skip
(World G₂)`, with nothing asked of the workload, for a harness that goes on only when no op
returned and a reflexive `G₂` (`skip_world`): such a failed attempt changed nothing, or is one
failed op of the action, run from the handler's state before the attempt (`skip_world_site`).
A harness that goes on after ops returned and writes nothing for them (`Recover.worldOps`)
owes more: those ops are in no line, so the model has to match each good outcome by its gap as
well, and the gap is transitive (`OSim`, `skip_world_ops`). `flakyFifo` meets it against the
bag with a hidden step that adds or takes a message (`flakyFifo_osim`, `flaky_retry_ops`;
`stranded_failed` is the failed attempt). With `G₂ := Eq` it says that no op changes the state
up to `R`.

*The theorem.* Assume `HSim R h₁ h₂`, `PSim R` on the actions, views that agree on related
states, a reflexive and transitive `G₂`, and `GapSim R Skip G₂`. Then for every execution from
related states the model explains its log and ends where the driver does, in a related state or
at the partial line (`attempts_sim`). This is a statement about `Explains`. What it gives about
a validator depends on the gap, because a statement "when the validator answers" has content
only where it answers.

| gap | about the validator | does it answer |
| --- | --- | --- |
| `Eq` (case 1) | `acheck Closer.id` does not reject the log (`acheck_attempts`, `attempts_not_rejected`); for an execution that ends in a state `verdict_attempts`, and the end state is listed with enough fuel (`attempts_accepted`, `attempts_abort_accepted`). In a world, from `HSim` and `FSim` on the handlers: `verdict_attempts_world`, `acheck_attempts_world_eq` | yes, with any fuel, for a model without loops (`acheck_answers_id`, `verdict_answers`) |
| at most `j` steps of a hidden relation `Hd.rel`, for an execution with at most `k` failed attempts in a row, each matched by at most `m` steps, `m * k ≤ j` | `acheck (Hd.closerK n j)` does not reject the log (`acheck_attemptsK`, from `attempts_simK`) | yes, with any fuel, for a model without loops and a hidden relation whose successors are listed (`acheck_answers_closerK`) |
| `Reach H₂` (case 2) | `hverdict_attempts`, `hattempts_accepted`, `acheck_attempts` with `Hd.closer n k` | only where the hidden reach is finite. No instance in the examples: with `appears` no closer answers (`appears_no_closer`) |

The model checker's answer is `none` when a search gave up, and "a model without loops" is
`Searchable`: listed handlers and actions with no `loop`. For those the search never gives up
(`gaveUp_noLoop`, from `Act.eval_noLoop`). The bag in the world is one (`bag_searchable`).

`verdict_accepts_of_skips` derives `verdict_accepts` as the case of a harness that goes on
after no failure. `fifo`, `flakyFifo`, `totalFifo` and `countFifo` meet case 1
(`bag_attempts`), and every log of `totalFifo` is answered and not rejected, with any fuel
(`totalFifo_never_rejected`). `leaky` does not meet case 1, through any `R` that relates the
initial states (`leaky_not_fsim`, `leaky_no_sim`); it meets case 3 (`leaky_halt`), and case 2
as far as `Explains` goes. About the validator, for `leaky`: the actions send to node 0 or 1
only, so a failed attempt changed nothing or is one step of `appearsH`, "a message to node 0
or 1 appears", which has two successors (`leaky_skip`). With at most `k` failed attempts in a
row the validator with `appearsH.closerK m k` answers and does not reject (`leaky_bounded`),
so every log is accepted with some bound (`leaky_hidden_accepted`), and the log the plain
validator rejects is accepted with one hidden step (`leaky_log_accepted_hidden`). For the
harness that goes on after ops returned, the statement from `OSim` is about `Explains` only
(`flaky_retry_ops`: the reach of `churn` is not finite); about the validator there is the
instance for the action `sendRecv` (`stranded_skip`, `flaky_retry_ops_bounded`), and no
theorem from `OSim` for any actions.

*Never rejected, exactly.* The theorem's hypothesis is a relation `R` between a state of the
driver and one state of the model. The validator keeps a frontier, a set of model states, and
the exact condition is over frontiers. `SafeF s₁ F` says that the model explains the log of
every execution from `s₁` from some state of `F`. A relation `Q` between driver states and
frontiers is `FClosed` when every attempt keeps it:

- the frontier is not empty;
- a failed attempt the harness goes on after keeps `Q` with the same frontier;
- a line keeps `Q` with the frontier after the line (`linePost`: a gap, then the line);
- a partial line the driver writes is accepted from some state of the frontier, after a gap.

`SafeF` is `FClosed` (`safeF_closed`) and contains every `FClosed` relation
(`FClosed.safeF`), so it is the greatest one: `SafeF s₁ F` holds if and only if some `FClosed`
relation relates `s₁` to `F` (`safeF_iff`). No hypothesis on `G₂` is used. A simulation gives
one, the frontiers that hold a state related to the driver's after a gap (`sim_fclosed`,
`sim_safeF`). For a closer with which the validator answers on every log from the frontier,
`SafeF` for the frontier is the statement that the validator answers on the log of every
execution and does not reject it, with any fuel (`safeF_iff_never_rejected`;
`safeF_not_rejected`, and `unsafe_rejected`: a driver that is not safe has an execution whose
log is rejected whenever the validator answers). For a searchable model and no hidden steps the
validator does answer, so the equivalence has no hypothesis left
(`safeF_iff_never_rejected_id`). `bag_safeF_iff` is that equivalence for every network driver
and harness against the bag: `totalFifo` under `retry` is on the side where both hold
(`totalFifo_never_rejected`), and `leaky` under `retry` on the side where both fail: it is not
safe for the initial frontier, the validator rejects a log of it, and no `FClosed` relation
holds of it (`leaky_unsafe`, `leaky_some_log_rejected`, `leaky_no_fclosed`).

What this says about failed attempts: a driver that is never rejected is still never rejected
after a failed attempt, for the frontier the validator had before it. That is necessary and
sufficient in the frontier form. `FSim` through one `R` is sufficient. It is not proved
necessary: a failed op that changes driver state no later log shows is not excluded by `SafeF`.

*Adequacy.* The driver whose every call fails (`Handler.null`) meets `HSim` and `FSim`
(`null_hsim`, `null_fsim`), and its logs contain no op. The theorem above is a safety statement
and does not exclude it. The obligation that does is coverage: a simulation of the model by the
driver on good outcomes (`Covers` on one state type). With it every behaviour of the model is
the log of an execution with no failed attempt (`covering_attempts`), the driver's logs of lines
are exactly the model's (`line_logs_agree`; `totalFifo_logs`), and the null driver fails it
wherever the model can do anything (`null_not_covering`, `null_not_covers_bag`). The FIFO driver
does not cover the bag (`fifo_not_covers_bag`): its theorem says nothing about the bag's other
deliveries.

*Not covered.*

- A harness that writes the partial ops of a failed run and then goes on. The log format ends
  at a partial line (`abort_ends`, `acheck_after_abort`), because the model's state is then one
  in the middle of an action. `abort_related` gives the state relation such a format would
  need; no log semantics or validator for it is defined. The two policies that are covered are
  to end the log there, and to go on writing nothing, with the obligation `OSim`.
- A run with no op that ended well and wrote no line (`idle_rollback`). It is not an attempt.
- A failure in a step-layer part that the harness does not go on after. It has no attempt
  (`run_classified`): it is an error of the model.
- Hidden steps with an infinite reach, in the validator. No closer answers for them
  (`appears_no_closer`), so `leaky_hidden` and `flaky_retry_ops` are statements about
  `Explains` and say nothing about a validator. The statement about the validator is bounded
  (`acheck_attemptsK`): it needs a bound `k` on the failed attempts in a row, a hidden relation
  with listed successors, and the obligation on attempts (`GapSim R Skip (ReachK Hd.rel m)`)
  rather than on ops. `skip_world` reduces that obligation to `FSim` when no op returned, for
  a hidden relation that matches the failure of every op; `appearsH` matches the failures of
  the ops the actions perform, and `leaky_skip` is proved from the actions. For a harness
  that goes on after ops returned there is no reduction to `OSim` with a bound.
- Models with loops, in `acheck_answers`. The validator's answer on a model with a loop
  depends on fuel, and one fuel for a whole log is not proved.
- Hidden steps inside the driver's actions, combined with attempts, beyond `fsim_hid`.
- The converse of the theorem for one `R`: that a safe driver has a relation meeting `HSim` and
  `FSim`. The exact statement is the frontier one.
- `safeF_iff_never_rejected` assumes that the validator answers on every log from the
  frontier. `safeF_iff_never_rejected_id` proves it for a searchable model and no hidden
  steps; for a model with loops or a closer that does not answer it is a hypothesis. The
  equivalence uses classical logic to produce the rejected log.
- `Recover.world` and `Recover.worldOps` assume the generated runner can put the workload's
  state back. Coverage says nothing about how often a driver fails. Spock's Rust matcher is not
  modelled.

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
  `l`, `M[h₁]` can (invariants of the model's side over handler states go in `R`; see the
  next item for those that mention the workload). `reflect_of_hsim` derives it from
  a simulation the other way, and `hsim_conv_of_det_total` gives that simulation when the
  driver answers wherever the model can and the model handler is deterministic on good
  outcomes. For a nondeterministic model handler (a lossy network) `Reflects` must be proved by
  hand and can fail. `fair_subst_needs_reflect` shows it cannot be dropped (a blocked handler
  simulates any handler). `R` need not be a function, so model handlers whose state is not a
  function of the driver's (lossy bags, history) qualify.
- **Two-sided invariants** (`EffectReflect2.lean`: `fair_subst₂`, `behaviour_subst₂`,
  `obs_subst₂`). `R` relates handler states and `Inv` sees `M[h₁]` only, so neither can state a
  fact that ties the model handler's state to the workload ("every message in the model's
  network was sent by the workload"). `fair_subst₂` takes a relation
  `J : ρ × τ₁ → ρ × τ₂ → Prop` instead. It must hold initially, be kept by a step simulation
  (`StepSim₂`: a step of `M[h₁]` is matched from every `World R`- and `J`-related world by a
  step that restores both), and may then be assumed in the reflection obligation (`Reflects₂`).
  The conclusion is that of `fair_subst` plus `J (b₁ k) (b₂ k)` at every index.
  `stepSim₂_of_hsim` derives `StepSim₂` from `HSim` when `J` is closed under matched steps;
  `StepSim₂` itself does not need `HSim`, and is a per-model obligation. `fair_subst_of₂`
  proves the statement of `fair_subst` from `fair_subst₂` with `J := ⊤`, so the one-sided
  theorem is a special case. `fair_subst_minv` is the weaker rule in between: `fair_subst`
  plus an inductive invariant `Inv₂` of `M[h₂]` (it holds at the initial worlds and is kept by
  the steps of the model's labels), with reflection asked at `Inv w₁ ∧ Inv₂ w₂`; it keeps
  `HSim`. Two separations are proved, each for the proof rule at a fixed model and handlers.
  - *Driver side* (`syncM`). `sync_fair_subst_inapplicable`: `Reflects` fails for the fair
    label under every `R` with `HSim` that relates the initial states and every `Inv` that
    holds along a behaviour of the driver; `sync_fair_subst₂` applies `fair_subst₂`. Here `J`
    is an inductive invariant of the model's side, so `fair_subst_minv` applies too, and the
    fair label is disabled on both sides throughout: only disabledness transfers.
  - *Both sides* (`xorM`). `xor_fair_subst_minv_inapplicable`: for every `R` with `HSim` that
    relates the initial states, every `Inv` that holds along a behaviour of the driver, and
    every inductive invariant `Inv₂` of the model's side, `Reflects₂` fails for the fair label
    at `Inv w₁ ∧ Inv₂ w₂`. So neither `fair_subst` nor `fair_subst_minv` applies, for any
    choice. `xor_fair_subst₂` applies `fair_subst₂` with
    `J := "the model's bit is the flag xor the driver's bit"`, which mentions the workload and
    both handler states. The fair label is taken visibly infinitely often by a fair behaviour
    of the driver and by its match (`xorRun_fires`, `xor_fair_subst₂_run`).
    `xor_reflects₂_fails_along` gives the same failure when `Inv₂` is only asked to hold along
    that match, without inductiveness.

  So a relation over the workload and both handler states is needed by some model: `J` is not
  sugar for `R`, a driver-side invariant and a model-side invariant. Not proved: which models
  `fair_subst_minv` suffices for, or that the conclusion for `xorM` is unreachable by other
  means, such as a model handler or a workload whose state records more.
- **Errors** (`errFree_subst`). `HSim` matches good outcomes only, so a driver that always fails
  simulates every handler (`Forced.failing_driver_simulates`). With `ESimW` (the driver fails
  only where the model can), freedom from errors of the model transfers to the driver
  (`runL_sim_w`); `ESim` additionally keeps the error value and the log (`runL_sim_all`). Divergence of a driver's
  operation is out of scope: it ends no line. No pair of handlers in the repository is proved
  to satisfy `ESimW`. It is asked at every related state, reachable or not, so the one-slot
  table driver of the token ring does not satisfy it (`Discipline.ESimWScope.slot_not_esimW`),
  and against a model handler that never fails it says only that the driver never fails
  (`esimW_iff_of_errFree`). Restricting it to reachable states is open.
- **Scope.** A handler owns no actions, so the match is lockstep. A driver with background steps
  (retransmission, asynchronous `fsync`) is a model with a hidden action; see "Handlers that
  take steps of their own" below.
- **Conservativity** (`toSpec_isBehavior`, `toSpec_errFree`, `toSpec_inline`). The bound
  model's behaviours are exactly those whose steps are logged lines (`LStep`) of the model's
  actions, and its errors are the logged runs that fail. `handle_inline`: binding is syntactic
  substitution `op c ↦ h c` into a program with no operations; `closed_handle` says such a
  program means the same under every handler; `toSpec_inline` states the bound model as that
  spec. `ttla_step`, `ttla_errs`, `ttla_isBehavior`: a Typed TLA spec read as a model with no
  interface has Typed TLA's successors (`evalAction`), error flag and behaviours under every
  handler, with the handler's state frozen. Binding lands in `Act`, not in Typed TLA's
  `Action`, which has no sequential composition.
- **Conservativity against the source semantics** (`EffectConservative.lean`,
  `Examples/ConservativeMutants.lean`). `handle_inline`, `closed_handle` and `toSpec_inline`
  are definitional unfoldings: `inline` and `handle` are the same fold over `Prog`, so they
  hold of any definition of `handle` and cannot detect a wrong one. The statement against
  another representation is against `Source.SEval` (`EffectSource.lean`), a big-step semantics
  of the linear calculus `Tm` in which a handle is a value in the environment and an operation
  applies the handler to the state the handle holds; it mentions neither `Prog` nor `handle`.
  - *Proved.* `source_handle`: for a well-typed term, the outcomes of its source runs are
    exactly those of `handle (Handler.at (Lens.snd ρ τ) hd) (inWorld τ (trans e δ))`. It is
    `Source.adequacy` without the logs, composed with `Prog.run_handle`. `source_fail`: the
    handled translation fails in the world `(s', t')` iff a source run fails in `s'` and leaves
    the handler state `t'` (`SFail`, a second source judgement, since a failure of `SEval`
    carries no handle). For a model whose actions are source terms (`EModel.ofSource`): a bound
    step is a good source run (`ofSource_step`), the behaviours of the bound model are those
    whose steps are such runs or stutters (`ofSource_isBehavior`), and it is free of errors
    exactly where no source run fails (`ofSource_errFree`). `tickModel_behaviour` is a model
    through `ofSource` with an infinite behaviour that never stutters; `goSource_isBehavior`
    re-expresses `goModel` as a term, with the same behaviours.
  - *Mutants.* `Conservative` and `ConservativeFail` are the two statements, hypotheses
    included, about an arbitrary interpreter in place of `handle`. Refuted: a `handle` that
    runs an operation twice (`handle2_refuted`), one whose loop restarts every round from the
    state before the loop (`handleReset_refuted`), one that continues after a failing
    operation (`handleSwallow_refuted`), the handler placed on the workload's component when
    `ρ = τ` (`wrongLens_refuted`), and one that overwrites the handler's state on failure
    (`handleJunk_refuted`; it passes the statement about outcomes and is refuted by the one
    about failure states). Surviving: `handleShape`, which is `handle` on every translation and
    runs operations twice in a loop whose round is not syntactically a `bind`
    (`handleShape_conservative`, `handleShape_wrong`).
  - *Scope.* The result covers models built by `ofSource` and no other: the statements
    quantify over terms, and `handleShape` is the witness. The statement that covers every
    `Prog` is `Prog.run_handle`, against `RunL`, which `handleShape` fails
    (`handleShape_not_run_handle`); `RunL` is itself checked against `SEval` on translations
    only. The source side is big-step on `Tm`, not small-step on `Prog`: a small-step
    semantics of `Prog` would still apply `(h c).Run` at the redex, as `RunL` does. The
    representation is independent (environments and handles as values, against a fold and a
    lens into a product); the authors are the same, and both sides share `Act.Run` and
    `Act.zoom` for the step layer and the handler's program, so an error there is invisible.
    The hypothesis is `WT`: the term does not alias the live handle. Ill-typed terms have
    source runs that no workload in the world has (`restore_not_adequate`), and
    `instance_enabled_not_distributive` (next item) is the same failure in TLA+, where nothing
    forbids the aliasing. Handles are in the environment, while the surface keeps an interface
    value in a state field; the load and store of that field, and the reading of the surface
    as terms of `Tm`, are not modelled. An action's result is discarded, and divergence is on
    neither side.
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
   a log kept in handler state. `EffectLog.lean` proves it for the logging handler `logH h M`,
   which runs `h` and appends the encoded event: a run of `logged h M x` from `(s, L)` is
   exactly a `RunL` run of `x` from `s`, with the same outcome on the model's part, ending
   with the log `L ++ tr.map M.enc` (`run_logged`, per event list `runL_logged`), and that log
   determines `tr` (`run_logged_exact`). The same holds for transitions
   (`toTransition_logged`) and for a labelled system: the logged system reaches `(s', L)` from
   `(s, [])` exactly when lines of the handled system lead to `s'` and their events encode to
   `L` (`reach_logged`). So a property of the event history of every logged behaviour is an
   invariant of the logged system (`event_invariant_logged`), and the unchanged temporal layer
   states it: for the logged system as a `Spec` from `init` with the empty log (`loggedSpec`),
   the property holds of every event history exactly when every behaviour satisfies
   `□ (state predicate over the log)` in Typed TLA's `Satisfies` (`event_always_logged`; the
   converse, `event_always_logged_iff`, when the `Spec`'s labels are all the labels). The same
   holds with the log in handler state proper, for a model with effects bound to `logH h M`
   over the world `ρ × (τ × List W)` (`EModel.event_always_logged`,
   `EModel.event_always_logged_iff`; `runL_logH_world` relates the runs that end well).
   Forgetting the log gives back the handled program's runs, transitions and reachability
   (`run_logged_fst`, `toTransition_logged_fst`, `reach_logged_fst`), and the log written is
   one `replay` accepts (`replay_logged`). The log is the wire log `List W`, not
   `List (Event E)`: an event carries its result type and lives in `Type 1`, a state is a
   `Type`. The encoding is injective, so the wire log determines the events and no property of
   finite event histories is lost, for effects with a `Matcher` (an injection of events into a
   `Type`). A failed operation is not an event and appends nothing; a line that fails takes no
   transition, so the log of a failed line is visible to `Run` only, not to the `Spec`.
   Keeping the log is conservative at the level of `Spec`s: the model bound to `logH h M` and
   the model bound to `h` have the same behaviours on the workload part (`EModel.logged_obs`)
   and the same `WF`/`SF`-fair observed behaviours (`EModel.logged_fair_obs`), for views that
   ignore the log. The restriction is needed: with the log in the view, weak fairness is
   strictly stronger, since an operation that changes no state becomes a visible step
   (`Forced.logged_fairness_needs_log_free_view`). Two limits. The log only grows, so the
   logged system is infinite-state whenever a cycle performs an operation. And the theorems
   cover properties of finite event histories; liveness over events is not covered.

### Handlers that take steps of their own

`EffectSubstHidden.lean` gives the handler a hidden relation `H` on its state `τ`: steps that
fall between the workload's actions and leave `ρ` unchanged. `M.hspec h I H` is the bound model
with those steps, a Leslie `Spec` over `ρ × τ`; its behaviours (`HBehavior`) may also idle.
With `H` empty they are the behaviours of `M.toSpec h I` (`hbehavior_none`, `hfair_none`), so
the lockstep results are the case of no hidden steps, with a weaker conclusion (up to
stuttering instead of index by index). Implemented in Lean:

- **Safety** (`hidden_subst`, `hidden_obs_subst_safety`). With `HSim R h₁ h₂` and `HiddenSim R
  H₁ H₂` (each hidden step of the driver is matched by zero or more of the model's), every
  behaviour of the driver-bound model has a behaviour of the model-bound one with the same
  workload states up to stuttering (`StutterExpands`, by Leslie's `ObsSim.refines`), so
  stutter-invariant properties of the workload transfer. No condition on fairness,
  termination or enabledness. `hidden_subst_inside` adds hidden steps before every operation
  inside an action (`Handler.hid`).
- **Fairness** (`hidden_served_substH`, `hidden_served_subst`, `hidden_fair_subst`,
  `hidden_fair_subst_model`, `hidden_obs_served_subst`, `hidden_obs_subst`). The condition is
  `Served`: in the driver's behaviour, if a predicate `Q` holds from some point on, a step of
  label `l` that changes the view follows (`SServed`: `Q` infinitely often).
  `hidden_served_substH` asks for `HSim`, `HiddenSim` (a hidden step of the driver matched by
  zero or more of the model's), fair labels among the model's, views that agree, and
  `ReflectsIntoH`: where the model can take `l` after hidden steps of its own from a related
  world, `Q` holds of the driver's world. The weakest `Q` is `ModelCanH`, exactly that
  predicate; it needs no reflection (`hidden_modelCanH_subst`) and follows from every other
  form (`Served.modelCanH`). `flush_fair_subst` in `NetEffect.lean` is the instance for the
  driver that flushes the whole wire in one hidden step (`flush_sim`, several moves of the model
  per flush). When hidden steps are matched one for one at most (`HiddenSim1`),
  `hidden_served_subst` asks for reflection at related worlds only (`ReflectsInto`, weakest `Q`
  `ModelCan`, `hidden_modelCan_subst`). With `Q` the enabledness of `l` in the driver, `Served`
  is the driver-bound behaviour's own `WF_v(l)` (`served_enabled_iff`), and `hidden_fair_subst`
  is `fair_subst` with hidden steps: `Reflects`, now at every world the driver passes through
  between hidden steps. That instance is stated for `HiddenSim1`.
- **What is not needed.** No fairness and no termination of the hidden steps. They may run
  forever beside a fair workload (`hidden_fair_not_needs_terminates`). Termination
  (`HiddenTerminates`) is a different condition. Without idling it gives infinitely many
  workload steps, of no particular label and not necessarily changing the view
  (`workload_of_terminates`), and that is not enough: in `hidden_terminates_not_enough` a
  two-label model has no hidden step, every step of the behaviour is a workload step, one label
  is enabled throughout and never taken, and no fair behaviour matches. With idling it gives
  nothing (`idle_starves`).
- **What is needed.** `hidden_fair_needs_served`: a driver that retransmits forever meets every
  other hypothesis in a behaviour that never idles, `go` is enabled throughout and never taken
  (the behaviour is not `WF(go)`), and no fair behaviour of the model shows its workload states.
  The driver's own `WF` is not the right condition when a hidden step enables a label. For a
  driver whose `go` waits for a hidden flush, `Reflects` fails. `hidden_fair_needs_reflect`: the
  behaviour that idles before the flush satisfies `WF(go)` vacuously, is not `Served` relative
  to `ModelCan`, and no fair behaviour of the model matches; the flush is never taken, so this
  is `fair_subst_needs_reflect` for a handler blocked until a hidden step. `flushGo_fair`: the
  behaviour that flushes and then takes `go` is `Served` relative to `ModelCan`, and a fair
  behaviour of the model matches it without `Reflects`. So when a hidden step enables a label,
  the driver owes progress of that step, which is `Served` relative to `ModelCan` and not
  fairness of the label.

Not proved: the converse direction (every fair behaviour of the model is shown by the driver);
`hidden_fair_subst` (the driver's own `WF`/`SF` with `Reflects`) for `HiddenSim`, where the
`Served` forms apply instead; hidden steps that change `ρ`, which are actions of the model.

What the conditions cost. The safety half asks only for simulations, the driver obligations
already in place (`HSim`, `HiddenSim`), so trace validation with hidden steps (`gverdict`) is
unchanged, and drivers stay opaque. `Served` is a liveness property of an infinite behaviour:
no finite log refutes it, so it is an assumption on the harness and the implementation, of the
same standing as the fairness the model checker assumes of the model. It is the scheduler's
half when the label is enabled (the harness picks the action), and the implementation's half
when a hidden step must enable it (the flush happens). That second half is analogous to the
wait asked of a driver before it returns `NotEnabled` (`NESim`), and `NESim` does not imply it:
`NESim` is a safety obligation, and a driver that blocks forever meets it and is not `Served`.
`Served` does not touch the commit rule (a label waits only before its first op) or errors as
results (`HSim` is on good outcomes). Informally, with no Lean statement behind it: a driver
that fails is not served, and its log ends.

## Extensions: instances, hidden steps, partial lines

Three extensions of the proofs above. Each is proved in Lean (no `sorry`, the three standard
axioms) and instantiated in `NetEffect.lean`. None changes a definition of the base layer; the
only surface change is the partial line, which is a proposal; `NESim` is an obligation on when
a driver may return `NotEnabled`. "Not proved" paragraphs list what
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
`[1]`; now `obs_after_hidden_accepted`). When no hidden step changes the view and the gap is
reflexive and transitive, the trailing gap commutes with the observation and the rev 11 form
is equivalent (`wStepIn_view`, `hstepsIn_iff_of_view`). `Reach H` is such a gap; `ReachK H k`
is reflexive and not transitive, so the equivalence is not claimed for it. The step-layer parts of an action get no gap of their own. For hidden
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
  finds every member lists each state once (`close_nodup`, for `Member.dec`). For a symmetric
  `eqv` and `Member.ofRel`, no two listed states are equivalent (`close_pairwise`;
  `keyed_closure_pairwise`).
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
    most `k` hidden steps per gap. It is not a rejection for more than `k`. The bound is per
    gap, and gaps are adjacent: before each op, before each observation, and between lines.
    With no op in between, `hverdictKIn` allows up to `k` before an observation and `k` more
    before the next line, and `k` more before that line's first op: up to `3k` hidden steps in
    a row.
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
above; the equivalence with the rev 11 form for a gap that is not transitive (`ReachK`); that
the closure up to a preorder that is not symmetric keeps one state per class
(`close_pairwise` needs symmetry); an abstraction of states that would make `hverdict` answer
for unbounded reaches (`eqv` must be respected by the model, which a counter or a growing
queue is not); hidden actions that fail after an op.

**Partial lines** (`EffectAbort.lean`). Rev 14 replaces rev 13's abort line with reasons by one
entry kind. Proposed wire form, a surface change to the line format:

```json
{"action": "deliver", "args": [...], "ops": [{"on": "net", "op": "recv", "args": [...], "res": ...}],
 "partial": true, "at": {"on": "net", "op": "send", "args": [...]}}
```

A partial line is a line with no completion: it means **the harness died during this action**
(a driver crash, a timeout, a kill, a cancellation at an op). `"partial": true` is the marker,
and there is no `state`. `ops` holds the ops that returned, in order. `at`, optional, is the op
that was attempted and did not return; it has no `res`, since a failure is not an event. It is
absent when the action ran to its end and the harness died before it wrote the line. A partial
line is the last entry of a log. In Lean it is `ALine.abort lab ops tried`.

The rule, proposed for the harness:

| Event | Entry | Then |
|---|---|---|
| an op failed in the harness, or the runner was cancelled when about to perform it: after an op that returned, or at the first op if the implementation may have changed | partial line with `ops` and `at` | the log ends |
| the action ran to its end after at least one op; the harness died before writing the line | partial line with `ops`, no `at` | the log ends |
| the first op returned `NotEnabled`, or failed in the harness and changed nothing; or an action with no op ran to its end and its line was not written | none | the runner puts the workload's state back; the log goes on |
| an op after the first returned `NotEnabled` | none | the driver or the checker reports an error |
| the runner's step-layer code failed, or the model fails | none | the driver or the checker reports an error |

The last two rows are why rev 13's reasons are gone. Under rev 9 errors are results and there
is no `raise`, and by the commit rule an action that has performed an op finishes. So
`NotEnabled` after an op and a failure of the runner's or model's own code are never accepted:
they are bugs of the model or of the driver. They do not belong in a format whose entries the
validator accepts or rejects; they are errors reported outside the log. Rev 13's `abort` key,
its three reasons, its three-valued verdict and `Fault` are removed from the format and the
checker.

The verdict has two values again: accepted, ending in listed states or `aborted`
(`AEnd.states`, `AEnd.aborted`), or rejected (`AEnd.isRejected`).

A partial line is accepted when (`Aborts`):

- with `at`: the model can perform exactly `ops` and arrive at an op named `at` (`StopsAt`: a
  run of the interruptible action `cutP` stopped there). The stop stands for the op that did
  not return, whose own effect is not claimed. With empty `ops` this is the entry for a first
  op that failed and may have changed the implementation: the action's guards before its first
  op held, and `at` is the model's first op (`zero_op_harness_end`).
- without `at`: `ops` is not empty and some good run of the action performs exactly `ops`.
- with neither ops nor `at` the entry says nothing and is rejected (`zero_op_no_at_rejected`).

An accepted partial line does not show that the model is sound after `ops`. If the model blocks
at `at` (a commit-rule violation) or may fail after `ops`, the line is still accepted: a model
`recv2` that blocks on its second receive, from one message in flight, accepts
`partial [got 1] at recv`. Rev 13 flagged that on the verdict; rev 14 leaves it to the model
checker's commit check (op then no successor) and to the driver's classification of its own
error. "Never accepted" above is about entries, not events.

A cancellation before the first op, with the implementation unchanged, writes nothing. If the
harness cannot tell whether it changed anything, it writes the zero-op partial line with `at`,
which `acheck` accepts wherever the first op is reachable. Readers reject `"partial": false`
and a `state` on a partial line.

So a partial line is not a free truncation: every guard of the model up to `at` held on the
logged ops, and the next op of the model is the one the harness attempted.

Two events have no entry by design. An action with no op whose line was not written touched
only the workload's state, which the runner puts back (`idle_harness_rejected`,
`idle_rollback`). A stop between two ops with the next op unknown has no entry
(`mid_action_no_at`: `at` absent means "ran to its end"); the runner honours a cancellation
only when it is about to perform an op, and then knows the op (`acheck_cancel`,
`sendRecv_cancelled`). A process that is killed before it writes anything leaves a prefix,
which the validator checks as a prefix.

What is proved:

- Meaning and end of log: `AStep` reads entries over `AState` (a state, or `aborted`), and no
  entry is accepted after a partial line (`abort_ends`). `hsteps_abort_iff`: a log ending in
  one is its lines, then the partial line accepted from where they end.
- Validator: `acheck C` checks a log of lines and partial lines, with a `Closer` (for `Eq`)
  for hidden steps between entries (`Closer.id` for none). It answers `none` if a search gave
  up, and otherwise how the log ends (`AEnd`). The answer is exact against
  `Steps (AStep ...)` (`acheck_exact`; `acheck_exact_gap` with hidden steps between entries;
  `acheck_exact_in` with hidden steps inside actions, against `AStepIn`). An entry after a
  partial line is a rejection (`acheck_after_abort`). The check of a partial line is the line
  check on the stopped action (`stopP`, `abortOk_exact`).
- Driver theorem, from the driver's run and `HSim` alone. `ErrL N h x s tr site e s'` is a
  failed logged run with its site, an op named by `N : OpName` (`Site.op a`) or a step-layer
  part (`Site.part`); every failed run has one (`errL_iff`). `errL_sim`, `errL_sim_at`: a run
  that failed at an op is, in the model, a run with the same log stopped at that op. Nothing
  is assumed about which of the driver's ops can fail. Whenever the validator answers:
  - `acheck_harness`: a run that failed at op `a`, written with `at = a`, is accepted, with
    any `ops`. `acheck_cancel`: the same for a run stopped before `a`. `acheck_at_end`: a run
    that ended well after an op, with no `at`, is accepted.
  - Each has a form `_in` with hidden steps inside the driver's actions, the partial one
    included (`acheck_harness_in`, `acheck_cancel_in`, `acheck_at_end_in`; `acheck_end`,
    `acheck_end_in` are the general forms).
  - With enough fuel, for listed model handlers and actions, the validator finds the stopped
    run (`adriver_accepted`); with hidden steps inside actions and a complete `Hidden` with
    `eqv := Eq`, `adriverIn_accepted` (from `stopIn_found` and `PSub`). These are for any
    number of hidden steps (`Reach`).
- A failed first op: `rollback_related` (no hidden steps) is as in "Where a log ends". With
  hidden steps before ops it fails as stated (`rollback_needs_gap`: an op that changes nothing
  still leaves the state one gap away). `rollback_related_gap`, `rollback_related_hid`: the
  driver is then related to a state the model's gap reaches from its state before the action,
  for a reflexive, transitive gap of the model on the handler's state. The log goes on because
  that gap is absorbed by the one before the next line (`HSteps.gap_trans`), which needs
  transitivity: it holds for `Reach`, and for `ReachK` the failed attempt's hidden steps count
  against the next line's bound.
- Resumption is not in the format. `abort_related` states the condition under which it would
  keep the driver theorem: every failed op of the driver leaves its state related to the model's
  state before the op. The model's state is then one in the middle of an action, which the model
  checker does not explore, so `steps_reach` would fail for the lines after.
- The two errors that are not entries, as facts about runs and not about the log:
  - `part_fails_sim`: under `HSim`, a run of the driver that failed in a step-layer part is a
    failing run of the model with the same ops and the same error. A legal model has none.
  - `blocks_ne_sim`: under `HSim` and `NESim`, a run of the driver that failed at op `a` with
    `NotEnabled` is a run of the model that performs the same ops and stops at `a` in a state
    where `a` has no outcome (`Blocks`). After an op that is a violation of the commit rule by
    the model. With no op returned the model's action is blocked at its first op: nothing
    happened.
  - `NESim ne R driver model` is the driver obligation behind the second: an op of the driver
    returns `NotEnabled` (an error `e` with `ne e`) only where the model's op has no outcome,
    from every related state. `HSim` does not give it (`flakyFifo_not_nesim`: the flaky
    driver's failure, read as `NotEnabled`, breaks it; it is a harness failure). With hidden
    steps inside actions `NESim` is between the handlers with their gaps (`Handler.hid`): the
    driver returns `NotEnabled` only where no hidden steps of the model make the op enabled.
    So **a driver waits for its background work before it answers `NotEnabled`, and a wait
    that times out is a harness failure**, written as a partial line (`wiPoll_nesim`,
    `wiPoll_not_nesim_hid`, `wi_abort`). `nesim_world` lifts it to worlds.
- `NetEffect.lean`: `stranded` failed at the receive (`stranded_site`) and its partial line is
  accepted (`stranded_abort`, `bag_driver_aborted` for any simulating network driver,
  `abort_at_end`, `entry_after_abort`); `sendBoom_harness_at_end` (rejected: the model cannot
  end well after the send) and `sendBoom_model_fails` (the model's failure, from the flaky
  driver's run); `pollFifo`, a driver that meets `NESim`, with `recv2_poll_blocks`;
  `hidden_abort` (a hidden delivery before a partial line), `wi_abort`,
  `wi_driver_hidden_aborted`, `wi_driver_hidden_abort_found` (hidden moves inside the partial
  action); `keyed_bag_driver_aborted`.

Removed in rev 14, with rev 13's reasons (in Lean at caf0ad7): `Reason`, `Fault`, `ModelErr`,
`faultOk`, `errFound`, `blocksOk`, `AEnd.isFault`, `AEnd.reportsFault`, `acheck_only_harness`,
`acheck_reports`, `acheck_fault(_in)`, `acheck_notEnabled(_in)`, `acheck_conforming(_in)`,
`adriver_fault_found`, `adriverIn_fault_found`, and the examples `label_dependence`,
`workload_fault`, `sendBoom_fault`, `recv2_notEnabled`, `sendRecv_notEnabled`,
`harness_blocks_flagged`, `first_op_notEnabled`, `wi_notEnabled`, `recv2_poll_fault`,
`bag_driver_conforming`.

Proposed and not in Lean: the JSON form; the runner's rule for putting the workload's state
back; that the runner honours a cancellation only at an op; how a harness decides that a
failed first op "changed nothing"; how the driver and the checker report the two errors that
are not entries (Lean states what each is in the model, not a report format or a checker for
it). Not proved:

- that `Blocks` after at least one op contradicts `Committed` (`EffectCommit.lean`): "against
  the commit rule" is prose, not a lemma;
- that `acheck` rejects an entry after a partial line when the partial line's own search gives
  up (it answers `none` there: it checks `abortOk` before the rest of the log); `none` also
  covers a closure that is not exact;
- that the model's own guards never block in a step-layer part after an op (a run that blocks
  there has no entry; the front end's commit rule is meant to exclude it);
- `acheck` for a closure up to an equivalence other than `Eq`;
- that some fuel makes `acheck` itself answer, rather than find the run;
- fuel theorems for logs with a partial line and at most `k` hidden steps per gap (`ReachK`),
  and fuel forms of `acheck_at_end(_in)` and `acheck_cancel(_in)`;
- an executable check, with exactness, that the model fails or blocks after given ops (rev 13
  had `errFound` and `blocksOk`; rev 14 keeps only the witnesses `part_fails_sim` and
  `blocks_ne_sim`);
- a condition on the driver alone from which `NESim` with hidden steps follows (it is stated
  between the handlers with their gaps, and must be proved for each driver);
- `rollback_related_hid` for hidden steps that write the workload's state, and for a gap on
  the whole world instead of the handler's state; rollback with at most `k` hidden steps per
  gap (`ReachK`; `rollback_related_hid` needs a reflexive, transitive gap);
- `NESim` instances with hidden steps: only the negative example (`wiPoll_not_nesim_hid`) is in
  `NetEffect.lean`, the `_in` forms of the partial-line theorems are instantiated only for
  `acheck_harness_in`, no example driver mixes `NotEnabled` and harness errors (all have
  `ε := Unit`), and `NESim` has no keyed lift or lift under `Handler.hid`.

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
   an equivalence, partial lines with the attempted op, and the `NotEnabled` obligation). Next: a verdict that names the first failing line, a
   projection theorem for keyed programs, fuel theorems for closures up to an equivalence and
   for bounded gaps under partial lines, and the step-layer commutation for hidden steps.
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
