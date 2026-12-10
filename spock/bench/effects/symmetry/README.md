# Symmetry with effects

Status: findings of Dec 9 2026, on vrai main 0d4ecfc merged with PR 48 (02d8461, the widened
evalS). The engine is vrai's own `spock/` copy, the only Spock with effects; it predates
spock PR 115 (trunk 6dbf680, the symmetric evaluator's refusals).

**Question.** No effect model declared a symmetry before this (Fable verdict on the handle
designs). Does symmetry reduction work on a model whose state includes handler state, does
the engine agree with Lean's evaluator under a symmetry (`evalS`), and what breaks in a
realistic program?

**Short answer.** Reduction works on effect models with no extra support: effects lower to
IR before the engine runs, a handler's state is an ordinary field of `State`, and renaming is
by type, so handler state permutes with the model, keyed instances (`Map<Node, Storage>`)
included. But a symmetry belongs to a model *with its handler bindings*, not to the protocol:
the same two-phase commit is symmetric over a set, a bag or per-RM inboxes, and not over one
wire that broadcasts in peer-id order. That handler made vrai's engine answer `ok`, with no
warning, on a property the plain search breaks in five steps. Lean's `evalS` refuses that
model, as its proof requires. This change ports the refusal to vrai's engine.

## Method

`spockir symreach IR` (formal/SpockIR/SpockIR/SymReach.lean, a tool, not proved) explores a
model from the Lean evaluators alone:

- the plain reachable states (`Ctx.successors`) and the first false invariant;
- their orbits under the model's group, and how many have a renaming that is not reachable
  (`open`; a symmetric model has 0);
- the reduction the engine runs with one worker (RFD0007: breadth first, the first state of
  each key explored), with `evalS`'s steps, and again with the plain evaluator's steps (what an
  engine without the refusals answers).

`ci/symreach.py` puts the engine's count and verdict beside it; CI job `symeffects`
(spockir.yml) runs it on every effect model with a symmetry against
`ci/symreach_expect.txt`.

## Models

| File | Models | Handlers | Group |
|---|---|---|---|
| two_phase_sym.spock | 2PC, TM and RMs behind `Net` | Broadcast, Bag, Inboxes (FIFO per RM), SharedWire (one FIFO, decision enqueued per RM in atom order), Lowest (TM takes the least pending prepare, `choose`) | 3! |
| replicas_disk_sym.spock | replicas, each with its own disk: `disk: Map<Node, Storage>`, crash and recover | Sync, Buffered (acks before fsync) | 3! |
| ../voucher_transaction.spock | `*_sym`: issue, transfer, redeem, cancel | Broadcast | 3!·3!·3! = 216 |
| ../two_phase{,_inline}.spock | `three_sym`, `eight_sym` | Broadcast / inline | 3!, 8! |

## Results

Before the fix (vrai engine at 0d4ecfc):

| Model | Plain states | Orbits | Open | evalS | Engine | |
|---|---|---|---|---|---|---|
| broadcast, bag, inboxes `_sym` | 415 | 108 | 0 | 108 ok | 108 ok | agree |
| lowest_sym | 415 | 108 | 0 | refuses | 108 ok, warns | agree |
| sync_sym | 512 | 120 | 0 | 120 ok | 120 ok | agree |
| buffered_sym | 9,261 | 1,771 | 0 | violated, depth 6 | violated, depth 6 | agree |
| voucher `*_sym` ×4 | 4,199 | 401 | 0 | 401 ok | 401 ok | agree |
| two_phase three_sym | 288 | 80 | 0 | 80 ok | 80 ok | agree |
| shared_wire_sym | 243 | 170 | 151 | refuses | **124 ok**, no warning | count wrong |
| shared_wire_order_sym | 243, violated at depth 4 | 170 | 151 | refuses | **124 ok**, no warning | **verdict wrong** |

Lean's reduction with plain steps finds the engine's 124 exactly, and 49 reachable states in
orbits it never reaches. In `shared_wire_order`, RM `r2` prepares, the TM aborts, and the
wire holds `[(r1, Abort), (r2, Abort), (r3, Abort)]`: `r1`, which never voted, hears before
`r2`. The reduced search renames `r2` to `r1` first, so it only sees the voter at the head.
The property is about delivery order (`voters_hear_first`), but the mechanism is general: a
handler that loops over peers by id builds a value that keeps atom order.

After the fix, both SharedWire models fail to load: "symmetry over RM, but this sequence lists
RM's atoms in spock's order". Every other row is unchanged, and no corpus, example or redteam
model with a symmetry is refused.

Other paths:

- **Trace** does not reduce: `spock trace` against `shared_wire_order_sym` reports the
  violation at line 5 of the counterexample, so conformance runs were not affected.
- **Walks** refuse a symmetry, as before.
- **Certificates**: when this was measured, `spock check --certificate` wrote a version 4
  (symmetric) certificate for `issue_sym`, an effect model with a refinement: 401 states, 216
  renamings, and `spockcert` did not finish in 30 minutes on 4 cores. Symmetric certificates
  and `spockcert` were retired since (F0018 M12): `--certificate` refuses a model with a
  symmetry.
- **Constants**: echo (`INITIATOR = choose ..`) and Huang (`LEADER`) are refused with
  `symmetry = [Node]`/`[Proc]`, as they should be.

## What a real program runs into

1. **Few effect models can declare a symmetry.** Of the nine bench files, only two-phase
   commit and the vouchers are symmetric in atoms. Token ring and Chang-Roberts number nodes
   `0..N` and are symmetric only under rotation, which `symmetry` (all permutations of an atom
   type) cannot say; Lamport's mutex breaks ties by id; echo and Huang have a distinguished node.
2. **Handlers are where breakers live.** Code that serializes a set of peers (one socket, a
   log, a deterministic scheduler) is handler code, and implementations iterate peers by id.
   The protocol model can be symmetric while its handler is not, so checking symmetry per
   protocol is not enough: the engine's scan already covers handler code because the handler
   is IR by then, and must run once per binding (`type Net = H`).
3. **Reduction cost grows with the group.** The engine tries every renaming of every
   successor. On two-phase commit, with effects / inline:

   | RMs | plain states | classes | plain s | symmetric s |
   |---|---|---|---|---|
   | 6 | 50,816 | 553 | 0.10 / 0.09 | 0.10 / 0.07 |
   | 7 | 296,448 | 920 | 0.33 / 0.29 | 0.88 / 0.67 |
   | 8 | 1,745,408 | 1,461 | 1.7 / 1.6 | 13.5 / 10.6 |

   Memory falls 1,195× at 8 RMs, time rises 8×; effects cost about 25% more under symmetry
   (handler state is renamed too) against about 8% without.

## Automatic symmetry

Lean already proves what an automatic reduction needs: if every renaming in the group fixes
the constants (`Ctx.renamingOk`) and `evalS` answers on the representatives, every reachable
state is a renaming of a representative and an invariant true on them is true everywhere
(`Ctx.Reps.reach`, `Ctx.Reps.invariant`). Effects need nothing more, since the theorem is about
the IR. So a symmetry need not be declared: a checker could take every atom type whose
constants are fixed and whose reachable code (handlers included, per binding) has no construct
`evalS` refuses, and reduce by it. Not built. What it needs:

- a static over-approximation of `evalS`'s refusals: the engine's scan (this change, plus the
  rest of PR 115: a `choose` with several matches, `sum` overflow order) must refuse at least
  what `evalS` refuses, and `lowest_sym` shows `evalS` is stricter than needed where the
  reachable set is closed anyway;
- a cost rule, since a large group is slower than no reduction (table above);
- reports that say a reduction was applied, since counts change (TLC compatibility);
- liveness stays refused under symmetry (F0015, M7).

## Open

- Port the rest of spock PR 115 into vrai's `spock/` (`choose` second match, `sum` split), or
  bring the copy up to trunk 6dbf680.
- Handler substitution and symmetry: no theorem relates a symmetric model with handler A to the
  same model with handler B.
