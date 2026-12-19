# Proof certificates for Spock refinements: implementation plan (rev 6)

- Status: plan, rev 6, 2026-12-10. RFD **F0017**. Rev 5 is the previous version of this file.
- Note (F0018 M12): `spockcert`, `certifyIR` and `ci/kernel_certs.sh` are deleted; verdicts on a finite model are theorems of `formal/Pipeline`. This plan does not depend on them. `spock prove` and `ci/proof_certs.sh` (M1) are unaffected; the gate runs in `spock.yml`.
- Repo: `vrai-lang/vrai`, `origin/main` = `c40087f` (unchanged since rev 5). Lean ran against a worktree of `c40087f`. The `spock` binary is `0.13.0 (96b0761)`; `spock_smt` and `spock_ir` do not differ between `96b0761` and `c40087f`. z3 5.5.0, Lean 4.36.0, 4 cores.
- Purpose: an inductive invariant, a refinement mapping and a lexicographic ranking, discharged by SMT (**mode S**) and then in Lean (**mode L**), so that the cost of a check does not depend on the number of states. Target: `ewd998` model `four` (N = 4, `constraints = [State::state_constraint]`, 219 million states), certified as a constrained model.
- Marking: **[impl]** in the tree at `c40087f`. **[measured]** run for this revision; scratch is in `/tmp/r5/rev6/`, and nothing in the repo was edited. **[measured r5]** run for rev 5 (`/tmp/r5/`). **[prop]** proposed. **[guess]** an estimate with no measurement behind it.

## Changes from rev 5

1. **The target is refinement under constraints** (Josh). `send_msg` is not guarded. The certified system has `Init ∧ C` and `Next ∧ C(s')`. Rev 5's guarded models and its conjunct `bounds` are dropped.
2. **New statement `ConstrainedRefines`** (§3), proposed for `formal/Pipeline` beside `ClosedRefines`: `SafeC`, machine closure and fair refinement of the constrained system. Now in `formal/Pipeline/Pipeline/Constrained.lean` (`ConstrainedRefines`, its collapse to `ClosedRefines` on plain models, machine closure from the sub-action rule) and `Pipeline/ProofCert.lean` (`SafeCertC`, `LiveCertC`), standard axioms. Constrained enabledness is Josh's decision (Dec 10).
3. **Finding: the engine's enabledness ignores the constraints.** `ConstrainedRefines` uses the constrained system's enabledness and is proved to imply the engine's statement. The two agree on `four`; they differ at N = 5 and 6 with `q <= 9`, where the engine's liveness verdict is about fewer behaviours (§3).
4. **The sub-action VC is unchanged by constraints**, proved (§3).
5. **`four`'s obligations prove with the constraint and the checked-integer bounds VCs**, at N = 3..6, with one new inductive conjunct `qb`. Liveness VCs included. At N = 4: 315 safety and refinement obligations in 0.6 s, 443 fair-refinement, 523 leads-to (§5).
6. **`spock prove` ignores constraints today**: it proves `four` as the unconstrained model and does not say so (§6).
7. Milestones redone around `four`: M1c, ML-S, P1 (pipeline statement), M2a, ML-L, M2b gated (§9).

## 1. Scope

A proof certificate is an inductive invariant plus per-step obligations. Its cost depends on the spec and the invariant, not on the reachable graph, which every verdict of the pipeline enumerates today (22.6 min for Paxos at 185,369 states; F0018).

In scope: safety, refinement up to stuttering, fair refinement under weak and strong fairness with machine closure, and leads-to, each for a model with state and step constraints. Out of scope: inference of invariants and rankings, non-functional mappings, effects, symmetry.

## 2. What exists

- **ML-S is implemented [impl]** (§9): `rankings`, and `spock prove` certifies the fair refinement and the leads-to of `small_live`, `four`, `five` and `six`.
- **M1 is merged [impl].** `spock prove` proves `ewd998` `proof3`..`proof8`, which have no constraint, over mathematical integers (`ci/proof_certs.sh`). It reports the refinement's fairness as not checked.
- **`spock prove` integers are mathematical [impl].** `emit_int_overflow_check` (`spock_smt/src/encode.rs:2709`) records the i64 check only for constant definitions (`:2710`).
- **The pipeline is merged [impl]** (F0018). A model's meaning is `elabModel`/`elabRefine` of the parsed file under `checked64`. Its verdicts are `Safe`, `SafeC`, `Stab`, `LeadsTo`, `Refines` and `ClosedRefines`.
- **`SafeC` is the pipeline's safety verdict under constraints [impl]** (`Pipeline/Constrained.lean:117`). `InitC` and `NextC` (`:74`, `:77`) are the constrained system; `inModel` (`:68`) covers state and step constraints. At every state reachable by `InitC` and `NextC`: `next` does not err, the invariants hold, and every successor that `next` gives, excluded or not, has constraints that evaluate and holds the invariants. `ElabSafeC` (`Surface/Verify.lean:46`) is `SafeC` of the elaborated model.
- **Refinement under constraints [impl, ML-L].** `elabRefine` accepts a model with constraints and still rejects such a spec. `ElabRefines` requires `plain` of both; `ElabRefinesC` (`Surface/Verify.lean`) is `ConstrainedRefines` and `SimOut`. Before ML-L `elabRefine` rejected a model that was not `plain`.
- **The unconstrained `proofN` are not `Safe` under checked integers** [argument, rev 5]: 2^63 − 1 sends overflow `counter[i] + 1`. Re-measured: the prototype without the constraint fails at every N with a counterexample to induction (`free*`).

## 3. Refinement under constraints

### How the engine treats constraints [impl]

- **Graph.** A successor that fails a state constraint is checked for the invariants and then neither stored nor expanded (`spock_engine/src/search.rs:3254-3268`). Liveness runs on the graph of the stored states (RFD0006:109-110).
- **Refinement steps.** The step simulation is checked on every step the engine takes, "including steps into states the constraints exclude" (RFD0005:246-249).
- **Enabledness ignores the constraints.** `enabled(a)` compiles to "the action has a successor" and does not consult the constraints (`spock_engine/src/compile.rs:2856-2892`; `:2873`: "`enabled` asks of every step the action can make"). Fairness evaluates it as a state predicate (`live.rs:1615-1617`), on the action that `action_moves` builds, "TLA+'s `ENABLED <<A>>_vars`" (`spock_types/src/lower/make.rs:121-123`). "Taken" is evaluated on the steps of the constrained graph (`live.rs:1608-1610`). This is TLC's behaviour.
- **Consequence [measured, `toy/en.spock`].** One state `x = 0`, `inc` fair, constraint `x <= 0`, property `eventually(x == 5)`: `spock check` answers **ok** with 1 state. `inc` counts as enabled by a step the constraint prunes, so the only behaviour (stuttering) is unfair, and the property holds of no behaviour. The constrained model has no fair behaviour: it is not machine closed in the engine's sense.

### The definition [prop; measured: `ConstrainedCert.lean`, 302 lines, 0.6 s, standard axioms]

```lean
def Fair.onC (a : Fair) (M : Model) : FairOn Val :=
  ⟨a.strong, fun s s' => M.Act a.act s s' ∧ M.inModel s s' = some true⟩
def Model.FairnessC (M : Model) : List (FairOn Val) := M.fairness.map (·.onC M)

def Model.FairBehaviorC (M : Model) (σ : Behavior Val) : Prop :=
  Pipeline.FairBehavior M.InitC M.NextC M.FairnessC σ

def MachineClosedC (M : Model) : Prop :=
  ∀ σ0, M.InitC (σ0 0) → NextOrStutter M.NextC σ0 → ∀ n,
    ∃ σ, (∀ k, k ≤ n → σ k = σ0 k) ∧ M.FairBehaviorC σ

def RefinesC (M A : Model) (f : Expr) : Prop :=
  ∀ σ, M.FairBehaviorC σ →
    ∃ τ, (∀ k, M.ev (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ

def ConstrainedRefines (M A : Model) (f : Expr) : Prop :=
  SafeC M ∧ MachineClosedC M ∧ RefinesC M A f

/-- Optional fourth conjunct (decision 2): the engine's check of steps into excluded states. -/
def SimOut (M A : Model) (f : Expr) : Prop :=
  ∀ s, Reachable M.InitC M.NextC s → ∀ s', M.Next s s' →
    ∃ v v', M.ev (Model.env s) f = .ok v ∧ M.ev (Model.env s') f = .ok v' ∧ (A.Next v v' ∨ v' = v)
```

- It is the pipeline's `FairBehavior`, `WeakFair`, `StrongFair` and `Enabled` at three new arguments. A fairness action of the constrained system is the action's steps that the constraints let in, so **enabled means: has a state-changing step into the model**.
- The spec `A` is unconstrained (`A.plain`, as `ElabRefines` requires today).
- `constrainedRefines_plain`: on a `plain` model, `ConstrainedRefines M A f ↔ ClosedRefines M A f`.
- `ConstrainedRefines.nonvacuous`: safety supplies an initial state inside the constraints, so a fair behaviour exists and its image is a fair behaviour of the spec.

### Against the engine's fairness [measured, same file]

`EngineBehavior M σ`: `InitC`, `NextC` steps or stutters, and for each fairness action `WeakFair`/`StrongFair` of the **unconstrained** `M.Act a.act`.

- `engineBehavior_fairC`: every `EngineBehavior` is a `FairBehaviorC`. An action enabled in the constrained system is enabled without the constraints, and a non-stuttering step of a behaviour is a `NextC` step, hence in the model.
- `RefinesC.engine`: so `RefinesC` implies the engine's refinement statement. The converse fails (the toy above).
- `fairC_engineBehavior`: where no fairness action is enabled only by pruned steps (VC `agree`: `Enabled a s → Enabled a_C s` on the invariant), the two notions coincide.
- For `four`, `agree` proves (§5). So on `four` the theorem and the engine speak of the same behaviours.

### Machine closure [measured, same file]

- `machineClosedC_of_subActionC`: `SubAction M.NextC M.FairnessC` on the reachable states of the constrained system gives `MachineClosedC`. It is `fair_extends` (`Closure.lean:231`), which is generic in the system.
- `subActionC_of_steps`: **if on `P` every step of every fairness action is a step of `next`, then `SubAction M.NextC M.FairnessC P`.** The constraint appears on both sides and cancels: a constrained step of the action is a step of `next` into the model. So rev 5's VC 5 and its syntactic rules A and B certify machine closure of the constrained system unchanged.
- `subActionC_iff`: the exact condition is weaker: wherever the action has a state-changing step into the model, one such step is a step of `next`.
- Under the engine's enabledness the rule is not sound: the toy satisfies VC 5 and has no fair behaviour. There machine closure also needs `agree`.

### What the theorem does not say

- **Nothing about a behaviour that reaches a state outside `C`.** For `four`: any run in which a node's `counter` or `pending` exceeds 3, or `q` exceeds 9. It is not a theorem about EWD998 with unbounded message counts. Under checked integers no such theorem exists for this spec (§2).
- **It neither implies nor follows from refinement of the unconstrained model.** Pruning removes steps, so it can disable a fair action. A behaviour that fairness would force onward in the unconstrained model may stutter forever in the constrained one. Measured: at N = 5 with `q <= 9` the liveness VCs fail (§5), though the unconstrained ranking proved in rev 5.
- **Excluded successors** are covered by `SafeC` (their invariants hold, the step to them does not err) and by `SimOut` if it is included. `RefinesC` alone says nothing of the step into them.
- **A constraint that excludes every initial state** makes `RefinesC` and `MachineClosedC` vacuous. The `SafeC` conjunct rules this case out of `ConstrainedRefines`.

## 4. The certificates

### Statements [measured, `ConstrainedCert.lean`]

```lean
structure SafeCertC (M : Model) where
  Inv    : Val → Prop                       -- includes the constraints
  global : M.GlobalC
  init   : ∀ s, M.InitC s → Inv s
  step   : ∀ s s', Inv s → M.NextC s s' → Inv s'
  local_ : ∀ s, Inv s → M.LocalC s

theorem SafeCertC.safeC (P : SafeCertC M) : SafeC M

structure RefCertC (M A : Model) (f : Expr) extends SafeCertC M where
  F       : Val → Val
  mapOk   : ∀ s, Inv s → M.ev (Model.env s) f = .ok (F s)
  absInit : ∀ s, M.InitC s → A.Init (F s)
  sim     : ∀ s s', Inv s → M.NextC s s' → A.Next (F s) (F s') ∨ F s' = F s

structure LiveCertC (M A : Model) (f : Expr) extends RefCertC M A f where
  exit : ∀ b ∈ A.Fairness, Nonempty
    (ExitRep M.NextC M.FairnessC (ObU b F) (ObRec b F) (ObEdge b F) (fun s x => x = s) Inv)
  sub  : Pipeline.SubAction M.NextC M.FairnessC Inv

theorem LiveCertC.constrainedRefines (P : LiveCertC M A f) : ConstrainedRefines M A f

theorem RefCertC.simOut (P : RefCertC M A f)
    (mapOut : ∀ s s', P.Inv s → M.Next s s' → M.ev (Model.env s') f = .ok (P.F s'))
    (out : ∀ s s', P.Inv s → M.Next s s' → A.Next (P.F s) (P.F s') ∨ P.F s' = P.F s) :
    SimOut M A f

def LeadsToFC (M : Model) (P Q : Expr) : Prop :=   -- rev 5's LeadsToF over FairBehaviorC
theorem SafeCertC.leadsToFC (C : SafeCertC M) (Reg : Val → Prop) (enter …) (stay …)
    (E : ExitRep M.NextC M.FairnessC (fun s => Reg s ∧ ¬ Q true at s) (fun _ => True)
           (fun _ _ => True) (fun s x => x = s) C.Inv) : LeadsToFC M P Q
```

- `LocalC` (`Constrained.lean:104`) carries what `SafeC` asks at a state: `next` does not err, the invariants hold, `Quiet`, and `StepOk` of every successor that `next` gives. `StepOk` is where an excluded successor's invariants enter.
- The proofs are rev 5's with `InitC`, `NextC`, `FairnessC` for `Init`, `Next`, `Fairness`: `refines_rep`, `fair_exit` and `fair_extends` are generic.
- `LeadsToFC` needed a statement the pipeline lacked, as `LeadsToF` did in rev 5: `elab` read only `eventually(always(p))` under `weakly_fair(next)`. Since ML-L [impl] `elab` also reads `leads_to(p, q)` of two predicates of the state (`Elabd.leads`), and `ElabLeadsToFC` states `LeadsToFC` of them. `ignored` still lists `properties`.
- Rev 5's `SafeCert`, `LiveCert` and `LeadsToF` remain the plain case; by `constrainedRefines_plain` one family suffices [prop].

### Pipeline lemmas reused [impl]

| what | where |
|---|---|
| `Model`, `Init`, `Next`, `Safe` | `Pipeline/Model.lean:42`, `:88`, `:93`, `:115` |
| `allOf`, `stateIn`, `inModel`, `InitC`, `NextC`, `StepOk`, `GlobalC`, `LocalC`, `SafeC`, `safeC_iff_safe` | `Pipeline/Constrained.lean:53`, `:61`, `:68`, `:74`, `:77`, `:91`, `:101`, `:104`, `:117`, `:138` |
| `FairOn`, `LevelOK`, `ExitRep`, `fair_exit` | `Pipeline/Fair.lean:38`, `:57`, `:65`, `:103` |
| `SubAction`, `fair_extends` | `Pipeline/Closure.lean:37`, `:231` |
| `Refines`, `ClosedRefines`, `ObU`/`ObRec`/`ObEdge`, `refines_rep` | `Pipeline/Refine.lean:39`, `:52`, `:67-76`, `:79` |
| `ElabSafeC`, `OfElabRefine`, `ElabRefines` | `Pipeline/Surface/Verify.lean:46`, `:114`, `:121` |
| `NonStutterStep`, `Enabled`, `WeakFair`, `StrongFair` | `TypedTLA/Temporal.lean:37`, `:41`, `:86`, `:91` |

### Trusted base

| mode | trusted | not trusted |
|---|---|---|
| **S** `spock prove` | front end, lowering, `spock_smt`, z3 | — |
| **L** Lean [prop] | `elab` as the definition of the model; that the `File` literal is the source's tree; `TypedTLA.evalM`; the kernel | the lowering, the IR, `spock_smt`, the solver, the shallow model, rankings |

## 5. Obligations for `four`, with constraints and checked integers

### The obligations [prop]

`C` is the conjunction of the state constraints; `I` is the model's `inductive` list; `Inv := C ∧ I`. Integers are checked 64-bit (`IntMode.chk`, `Mode.lean:50`), and overflow is an error.

1. **Initiation.** For `Init s`: `C` evaluates; `C s ⇒ I s`; `¬C s ⇒` the invariants hold of `s`.
2. **Consecution.** `I s ∧ C s ∧ Next s s' ∧ C s' ⇒ I s'`.
3. **Invariants.** `I s ∧ C s ⇒` every invariant holds of `s`.
4. **Excluded successors.** `I s ∧ C s ∧ Next s s' ∧ ¬C s' ⇒` every invariant holds of `s'`.
5. **Bounds VCs.** For each arithmetic node `e` with path condition `π`: `I s ∧ C s ∧ π ⇒ −2^63 ≤ e ≤ 2^63 − 1`. Owed by `next` at `s`; by the constraints at `s'`; by the invariants and the mapping at `s` and at every `s'`, excluded or not.
6. **Simulation.** `I s ∧ C s ∧ Next s s' ∧ C s' ⇒` the image steps or stutters. Without `C s'` it is `SimOut`.
7. **Liveness** (§7), on the steps of 2 and on enabledness in the constrained system.

- **`C s'` cannot be assumed in a bounds VC of `next`.** The engine computes the successor and then filters it; an overflow while computing it is an error (`SafeC`: `(evA next).2 = false` at every state of the model). The pre-state's `C s` is what bounds the operands: with `counter[i] ≤ 3`, `counter[i] + 1` cannot overflow.
- In Lean these are the fields of `SafeCertC` and `RefCertC`: 1 is `init` and `global`; 2 is `step`; 3, 4 and 5 are `local_`; 6 is `sim`.
- The VCs are encoded over mathematical `Int`. Where the bounds VCs hold, every checked result equals the mathematical one, so the encoded `next` is the checked `next` (rev 5 §4).

### Checked division and remainder in #319 [impl]

Spock v0.18.0 (`59c04aa3b50a7cb5f9dc74837fcf101a427d4668`) expects
`audit2_5` to prove both operations over unbounded SMT integers. Vrai checks
the quotient against the signed 64-bit range. With invariant `true`, the
inductive step admits `x = -9223372036854775808`. Then `x / -1` would be
`9223372036854775808`, so the step fails its well-definedness obligation.
Starting at zero and dividing by −1 only reaches zero.

The remainder `x % -1` is zero even at that counterexample. Computing it
does not require a representable quotient. Both operations still reject a
zero divisor. The separate regressions
`audit2_5_checked_division_overflows_at_min` and
`audit2_5_remainder_by_minus_one_is_defined_for_every_int` check the exact
induction counterexample and the remainder proof respectively. The
`modmin` and `modzero` constant cases check proof and bounded symbolic
execution. See [the differential finding](diffo.md#finding-i64min---1).

### The invariant

`I` = `type_ok`, `inv` (as M1), and one new conjunct:

```
fn qb(self) -> Bool {
    let t = self.token;
    t.q <= (N - 1 - t.pos) * K && t.q >= 0 - (N - 1 - t.pos) * (N - 1) * K     // K = 3
}
```

- The bounds on `counter` and `pending` that rev 5 put in `bounds` now come from `C s`. `counter[i] ≥ −(N−1)·K` follows from `C`, `type_ok` and `inv`'s `sum(pending) == sum(counter)`.
- `qb`'s lower half bounds `q + counter[i]` from below; without `qb` the bounds VCs fail at every N (`noqb*`).
- `qb`'s upper half gives `q + counter[i] ≤ (N−1)·K`. At N ≤ 4 that is at most 9, so `pass_token` never leaves `four`'s constraint, which is what liveness needs.

### Measurement [measured, `/tmp/r5/rev6/con/con.spock`]

`spock prove` has neither the constraint assumption nor the bounds VCs, so both are prototyped in the spec:

- **Constraint.** `next_c` is `let t = self.next(); require t.state_constraint(); t`, and `state_constraint` is the first entry of `inductive`. So every VC has `C s` and `C s'`. `system_c` likewise.
- **Excluded successors.** `next_pre` is `require self.state_constraint(); self.next()`, with `inductive = [type_ok, inv, qb, near]` and no `C s'`; `near` is `counter[i] ≤ K + 1 ∧ pending[i] ≤ K + 1`.
- **Bounds.** Two hand-written predicates: `ovf_next` (five range checks per node and one more, each under its guard) and `ovf_inv` (every partial sum of `sum`, and the two additions with `q`).
- The constraint is `counter[i] ≤ 3 ∧ pending[i] ≤ 3 ∧ q ≤ Q`. `Q = 9` is `small`'s and `four`'s. At N = 5 and 6 there is no model in the tree; `Q = 3(N−1)` is the bound that `qb` implies.

`spock prove --no-cache --workers 4 --timeout 10 --solver z3`; obligations proved / total, wall time:

| model | N = 3, Q = 9 | **N = 4, Q = 9 (`four`)** | N = 5, Q = 12 | N = 6, Q = 15 | N = 5, Q = 9 | N = 6, Q = 9 |
|---|---|---|---|---|---|---|
| `safe`: obligations 2, 3, 5, 6 | 278/278, 0.5 s | **315/315, 0.55 to 0.64 s** | 352/352, 0.9 s | 389/389, 1.6 to 1.9 s | 352/352, 0.7 s | 389/389, **5.8 to 7.0 s** |
| `out`: 4, 5 at `s'`, `SimOut` | 274/274, 0.4 s | **311/311, 0.5 s** | 348/348, 0.7 s | 385/385, 1.5 s | 348/348, 0.7 s | 385/385, 1.5 s |
| `live`: fair refinement | 390/390, 0.6 s | **443/443, 0.6 s** | 496/496, 0.6 s | 549/549, 0.7 s | **fails** VC 2 | **fails** VC 2 |
| `direct`: leads-to | 449/449, 0.7 s | **523/523, 0.6 s** | 597/597, 0.7 s | 671/671, 0.7 s | **fails** VC 2 | **fails** VC 2 |
| `sub`: VC 5, unconstrained helper | 166/166 | **190/190** | 214/214 | 238/238 | 214/214 | 238/238 |
| `agree` | 172/172 | **196/196** | 220/220 | 244/244 | **fails** | **fails** |
| `noqb`: `safe` without `qb` | fails | fails | fails | fails | fails | fails |
| `free`: no constraint | fails | fails | fails | fails | fails | fails |

- **`four`'s obligations all prove**, each set in under 1 s: safety, refinement, excluded successors, the bounds VCs, fair refinement, leads-to, the sub-action VC and `agree`.
- `sub` and `agree` take under 0.6 s where they prove.
- **N = 5 and 6 with `q <= 9` fail liveness, and should.** With the token at node 1, `q = 9`, `counter[1] = 1` and every node passive, `pass_token` leaves `C`, so `system` is disabled in the constrained system. That state can be terminated and undetected, and the behaviour that stutters there is fair [argument; the solver's counterexample is not checked reachable]. The engine counts `system` as enabled there and discards the behaviour.
- `safe` at N = 6, Q = 9 takes 5.8 to 7.0 s in three runs: one refinement VC, as in rev 5. It is over M1's 5 s gate; `Q = 15` is not.
- Mutant: rank `pos` alone fails VC 3 at N = 4.
- **Engine cross-check at N = 3** (`chk3`): `spock check` under the constraint finds `small`'s 1,520,618 states, and `qb`, `near`, `ovf_inv`, and `C ⇒ ovf_next ∧ agree` hold on all of them and on the excluded successors (3.6 s). At N = 4 the same is [guess].
- Not measured: the prototype's pruning against the engine's on `four` itself (219 million states).

## 6. Changes needed in `spock prove`

**Today [measured, `toy/ign.spock`; impl].** `spock prove` neither refuses nor assumes constraints. The VCs are those of the unconstrained model, and the report does not list the constraint as unchecked.

- `spock prove --model four` proves 259/259 obligations in 0.6 s: the unconstrained statement over mathematical integers, with the invariants as the inductive set. It is not what `spock check` checks of `four`, and under checked integers it is false of the model (§2).
- A model whose invariant holds only under its constraint passes `spock check` and fails `spock prove` with a counterexample outside the constraint (`ign.spock`).
- The encoder already has the constraints (`encode.rs:556-560`, for `--symbolic`), and `--symbolic` asserts them (`symbolic.rs:516`). `prove.rs` uses them only for their own well-definedness (`:1466-1524`).

**Changes [prop].**

1. Assert the state constraints at `s_cur` in the VC prefix (`prove.rs:762-788`), and the state and step constraints at `s_next` in consecution, step properties of in-model steps, and refinement (`:1045`, `:1164`).
2. Add obligation 4 and `SimOut`: the same step VCs with the negated constraint at `s_next`, for the declared invariants only.
3. Initiation as obligation 1 (`:843`).
4. Emit the overflow check in every mode (`encode.rs:2709-2710`); `prove.rs` already turns `eval_checks` into obligations (`:866`, `:1084`, `:1366`).
5. Fairness helpers and enabledness VCs of ML-S use the constrained action.
6. Report: name the constraints as assumed.

Estimate: 1 to 2 weeks [guess]. The encodings exist; the prototype's obligations are the target.

## 7. Liveness obligations and machine closure

An experimental finite check also works without a ranking. It replays a legal
prefix to every indexed state, checks initial and successor coverage, and
computes the states with fair continuations. [Obligations.lean](../formal/Pipeline/Pipeline/Obligations.lean)
proves the equivalence with extension of every legal prefix. With the ordinary
unprojected rules, the constrained result is `MachineClosedC`. A failed
sub-action test need not refute closure. The exact check can still succeed
if a finite prefix leads out of the enabled region. See the
[experimental evidence rows](F0019-surface-semantics.md#experimental-temporal-obligations).

Rev 5 §6's VCs stand, on the constrained system. Enabledness is of the state-changing step **into the model**.

A ranking for one fairness condition `b` of the spec is a depth `d`, a length `len(s)` in `1..d`, and per position a rank term and a tag (a helper of the model, or `none`). The VCs are the fields of `ExitRep M.NextC M.FairnessC`, each under `Inv s`; for weak `b` also under `Q s := Enabled b (f s)`.

0. **Shape**: `1 ≤ len(s) ≤ d`.
1. **Rank is natural.**
2. **Node rule** (`LevelOK`, `Fair.lean:57`). Last position: a helper tag is enabled at `s` in the constrained system; `none` requires that `b` is strong and `¬Q s`. Earlier positions: the helper is strong and not enabled.
3. **Edge rule** (`ExitRep.step`, `Fair.lean:74-77`), for a state-changing `NextC` step that is not a `b` step at the image: no position rises below an equal prefix, and a constrained step of the helper at position `j` changes the prefix of length `j + 1`.
4. **Bounds VCs** (§5).
5. **Sub-action**: every state-changing step of each helper from an `Inv` state is a step of `next`. By `subActionC_of_steps` this is rev 5's VC, with no constraint in it. Rules A and B imply it as before (rev 5 §7); `subActB` is unchanged.
6. **`agree`** [prop, optional]: reported, not required. It says whether the theorem and the engine speak of the same behaviours.

- For `four`: helper `system`, rank `round·N + pos`, as rev 4. `live` is VCs 1 to 5 for the fair refinement; `direct` is the leads-to with `Reg := termination`, `Q := termination_detected`, plus `stay` (§5).
- Leads-to uses `U := Reg ∧ ¬Q` and no `Rec` or `Edge` condition (`SafeCertC.leadsToFC`).
- Rev 4's strong-fairness example `sfr` and its mutants were checked against `lvOKl` [measured r4]; they are re-run against `LevelOK` in ML-S.
- Not exact: `phantom` `avoids` is machine closed and fails VC 5 [measured r4]. Such models stay with the pipeline's enumeration.

### The ranking declaration [impl, ML-S]

A model setting, written with the expression grammar the other settings use, so the parser, the AST and the formatter are unchanged:

```
rankings = [ranking(target, case, ..), ..];

target := a spec that `refines` names     every fairness condition of that spec
        | a property in `properties`      leads_to(p, q) or eventually(q), p and q predicates
case   := when(guard, [level, ..])        where guard, a fn(self) -> Bool, holds
        | [level, ..]                     everywhere; only as the last case
level  := (rank, helper)
rank   := a fn(self) -> Int | an integer literal
helper := an action the model's fairness lists | none
```

For `four`: `ranking(async_termination_detection::main, [(State::rank, State::system)])` and `ranking(State::liveness, [(State::rank, State::system)])`.

- **Cases, not a length.** The first case whose guard holds gives the state's level list. This replaces rev 4's `len(s)` and state-dependent `helper_j(s)`: the helper of a position is fixed within a case. VC 0 is then that some case applies; it is not emitted when the last case has no guard. The depth is the longest list.
- **Position `j` is the pair of its rank and its helper**, compared rank first, as `tagOf`'s encoding `rank · (n + 1) + code` orders it, with code 0 for `none` and `k + 1` for the model's `k`-th fairness condition. No product is formed, so the encoding owes no bounds VC.
- **`none`** is a case's last level. Its obligation is that the property waits in no state of the case: `¬Q` for a fairness condition, weak or strong, and `¬(p ∧ ¬q)` for a leads-to. For a strong condition this is `LevelOK`'s `dead` clause; for a weak one it lets a ranking say where the condition is not enabled.
- **A helper before a case's last level must be strongly fair.** The front end refuses the ranking otherwise, so a model such as `sfr` with `finish` weakly fair does not load.
- **A helper is a fairness condition without binders**, named by its action. A fairness over binders still owes VC 5 and VC 6, for every value of the binders.
- **A property of the model that has the shape of a fairness condition**, `always(eventually(d)) || always(eventually(t))` or `eventually(always(d)) || ..`, is ranked as one, with `¬d` as its `Q` and `t` as its step. `ExitRep` is generic in both.
- **Leads-to** uses `Reg := p`. `eventually(q)` is `leads_to(true, q)`.
- The lowering is `spock_types/src/lower/ranking.rs`; the IR is `Model.rankings` and `Model.closure` (`spock_ir`), which the engine does not read.

## 8. `elab` on `four` [measured, `ProbeC.lean`]

| model | `elabFull` | `elabRefine … 0` |
|---|---|---|
| `small` | accepted, nothing ignored, not `plain`, 1 constraint | rejected: "refinement of a model with constraints or step properties" (`Elab.lean:1962`) |
| `four` | accepted; ignores `properties`, `refines`; not `plain`, 1 constraint | rejected, same |

- **Sizes at N = 4** (constructors of `TypedTLA.Expr` and `Action`): `next` 331, the constraint 32, the four invariants 570 together (`termination_detection`, `inv`, `type_ok`, declared types), `init` 148, mapping 60, fairness action 166 [last three measured r5].
- **Safety needs no change to the pipeline's statements**: `ElabSafeC ewd998 "four"` exists. `inductive` and `rankings`, which only `spock prove` reads, are in `ignoredKeys` [impl, M2a].
- **Refinement needs P1** (§9). Since ML-L `elabRefine` accepts both models, and the table's second column is what it answered before.
- **Symbolic evaluation** [measured r5]: `simp` unfolds a checked addition at a symbolic integer from its bound; the elaborated `termination_detection` (137 constructors) evaluates at the symbolic N = 4 state in 19 s; `next` unfolds in 5 s to a 49 KB goal that is **not closed**. The route is one equation per branch. The constraint adds a 32-constructor term per successor, smaller than the invariant that closes [guess that it closes likewise].

## 9. Milestones

Estimates are [guess] unless a measurement is cited.

**M1. ewd998 safety, mode S, unconstrained. Done [impl].**

**M1c. Constraints and bounds VCs in `spock prove` (1 to 2 weeks).**

- §6's changes 1 to 4 and 6. Add `qb` and `inductive = [State::type_ok, State::inv, State::qb]` to `small` and `four`; add N = 5 and 6 models with `q <= 3(N−1)`.
- **Exit.** `ci/proof_certs.sh`: `small`, `four` and N = 5, 6 all proved with emitted bounds VCs and obligation 4, under 5 s each (prototype: at most 1.9 s). Required failures: `four` without `qb`; `four` without its constraint.
- `proof3`..`proof8` fail once bounds VCs are emitted (decision 3).
- Corpus effect unknown: report how many `inductive` models change verdict.

**M1c as landed** (on `8c8fade`, z3 5.5.0, 4 workers, 10 s per obligation).

- [impl] Changes 1 to 4 and 6 of §6 are in `spock_smt/src/prove.rs` and `encode.rs`. Every obligation assumes the state constraints at `s_cur`. Consecution, in-model step properties and refinement assume the state and step constraints at `s_next`. Initiation is obligation 1. Obligation 4 and `SimOut` are separate obligations, labelled `... at a successor the constraints exclude` and `... at an initial state the constraints exclude`. The report names the constraints: a `note: assumed by spock prove` line, `assumed` in the JSON, and `assumed constraints: ...` in the verdict line.
- [impl] Constraints are evaluated in declaration order and the first false one ends evaluation, as the engine does: constraint `k` owes its bounds and other evaluation VCs at `s'` only where constraints `0..k` hold. Step constraints are evaluated only where the state constraints hold.
- [impl] **Deviation from §5 obligation 5.** A bounds VC is `operands in i64 ⇒ result in i64`, not `π ⇒ result in i64`. Every value the engine holds is an i64, so the hypothesis is sound, and without it a VC such as that of `x + 1` fails on a pre-state outside i64 that no invariant mentions. Scalar `Int`/`Nat` fields of `s_cur` (through structs) and unbound scalar constants are assumed in i64. Elements of maps, sets and sequences are not: a model must bound them by an invariant or a constraint.
- [impl] The EPR fast path declines a model with constraints. Each constrained step obligation is first put without its constraint hypotheses for 1 s (`unsat` there proves it), then restarted under two other z3 seeds (1 s, 2 s) before the full timeout. The restarts answer z3's seed variance: one refinement VC of `six` took from 0.2 s to over 15 s across ten seeds.
- [measured] `ci/proof_certs.sh`, required passes:

  | model | N | obligations | wall, 5 runs |
  |---|---|---|---|
  | `small` | 3 | 585/585 | 1.0 to 1.2 s |
  | `four` | 4 | 759/759 | 1.3 to 1.6 s |
  | `five` | 5 | 889/889 | 1.5 to 1.8 s |
  | `six` | 6 | 1007/1007 | 2.3 to 2.7 s |

  Required failures, all killed: `four` without `qb` (`State::pass_token`: integer overflow); `four` without its constraint (`State::send_msg`: integer overflow); `inv` without its third disjunct; `as_td` with `pos == 0`. The script allows one retry of a model over 5 s.
- [impl] `ewd998.spock`: `qb`, `ring_constraint`, `inductive` on `small` and `four`, models `five` and `six`; `proof3`..`proof8` removed.
- [measured] Corpus (`specs`, `examples`, `redteam/repros/smt`; 600 models, 5 s per obligation), against the prover before this change. Models with `inductive`: only `ewd998` changes (`small`, `four` failed → proved; `five`, `six` new and proved). `natural_stock`, `stock_ledger`, `p2s`, `p3_inductive` keep their verdicts; `p2ab_triage_safety_target_constrained` still fails, now at the excluded-successor obligation.
- [measured] Other verdict changes. Proved → failed, each a bounds VC that no invariant or constraint of the model discharges, so a correct failure of the checked-integer statement and not an overflow the bounded model reaches: `p2t_int_overflow_unchecked` (4 models, the repro's point), `ewd998_chan` `trace`, `increment_abstract` `two_threads`, `pcr_stages` `five`, `real_time_hour_clock` `mc`, `reset_cause` `one_reader` and `same_open_reader`. Failed → proved, constraints now honoured: `ok_symbolic_constraints` `beyond`, `p1r_triage_false_real_bug_constraint` `m`. Unknown → proved: `barriers` `six`. Unknown → failed on an overflow VC: `p2_prove_drops_unknowns` `fermat`, `span_tree_test` `four_nodes`. `stale_shrink` `tie_break_cascade` unknown → failed (index out of range, as the prior prover reports for `patient_too_short`).
- [measured] Cost: `examples/write_options.spock` (no constraints, many `unknown` obligations) takes 320 s against 243 s, from the restarts and the added VCs. z3 crashed once (SIGSEGV) on `stale_shrink` `patient_too_short` in the corpus run and not in nine reruns.
- [impl] Tests: `spock_smt/tests/constrained.rs` (new, in CI); `nat.rs`, `sum_expansion.rs`, `prove_and_symbolic.rs` and the CLI's `prove.rs`, `proof_progress.rs` updated for the bounds VCs. The triage progress test failed on both sides of M1c.
- **Triage progress ([#165](https://github.com/vrai-lang/vrai/issues/165)).** `just triage-progress` checks Z3 5.3.3, 5.4.2 and 5.5.0. With an abstract manager type, the quantified map-domain check can time out during induction, before triage starts. Two managers suffice to reproduce abort after commit. The test requires both counterexamples at depth three. For the non-inductive invariant it follows the induction failure through depths zero to six, even when checked arithmetic reports overflow obligations first.
- **Left.** i64 typing of collection elements. RFD 0018's wording on `Nat` predates checked integers.
- **Implemented since M1c.** By default, `spock prove` checks constrained initialization (NV0) before induction or ranking. Each admitted valuation needs a witness. A missing witness fails `init_nonempty`. A timeout leaves it unknown. The SMT check supplies no Lean certificate witness.
- **Suite grading ([#164](https://github.com/vrai-lang/vrai/issues/164)).** A stateful fixture can declare `expect = empty_init;`. With no unchecked requests, the suite matches a failed NV0 obligation or the explicit checker's empty initial set. On a missing witness, the prover retains the NV0 failure and checks initiation, including evaluation, state types and invariants on excluded states. It skips consecution and ranking. Only a sole NV0 failure can match. An undefined initializer or constraint takes precedence in grading even if the constraints exclude every state. Contradictory assumptions, skipped nonvacuity checks and unknown results cannot satisfy this expectation.

**ML-S. Liveness, mode S, against `four` (2 to 3 weeks, after M1c).**

- Ranking declaration in the front end; lowering through `action_moves`/`action_to` with the constraint; VCs 0 to 6; the leads-to VCs; rules A and B.
- **Exit, required passes**: `small`, `four`, N = 5 and 6 with `q <= 3(N−1)`: fair refinement and leads-to, each under 5 s (hand-lowered: at most 0.7 s); `agree` reported true for each; `sfr`; the `sfc` port; `gap4ok`; `phantom` `toggles`.
- **Exit, required failures**: N = 5 with `q <= 9` (VC 2); rank `pos` alone; rev 4's other three `ewd998` mutants; `sfr`'s three mutants and one with an enabled outer strong helper; `phantom` `stuck`; `toy/en.spock`'s `eventually` (VC 2, with `agree` false).
- Only then does `spock prove` stop reporting fairness as not checked, and only for models with a ranking.

**ML-S as landed** (on `5dbb157`, z3 5.5.0, 4 workers, 10 s per obligation).

- [impl] The declaration is §7's. Each ranking lowers to predicates of a state or of a step, which `spock prove` proves under `Inv = C ∧ I`; a step's, on the steps into the model that change the state. They are the fields of `ExitRep M.NextC M.FairnessC` with the invariant as the representation (`LiveCertC.exit`, and `SafeCertC.leadsToFC`'s `stay` and `E`).
- [impl] **Lowering.** `Q` and the spec's step are the predicates the refinement's fairness property already has (`action_moves`, `action_to` at the image). A helper's enabledness is `enabled` of `action_moves_within`: the action's steps that change what its fairness watches and satisfy the state and step constraints (`Fair.onC`). A helper's step is `action_to` with the same change; the VC it appears in assumes the step is in the model.
- [impl] **VCs.** 0 shape; 1 rank is natural; 2 node rule, one obligation per position (last helper enabled, earlier helper not enabled, `none`); 3 edge rule, one predicate per source case, per branch of `next`; 4 bounds, which each predicate owes as any other does, and here also for the arithmetic evaluated inside `enabled`; 5 sub-action, per fairness condition of the model, required of every model with a ranking; 6 `agree`, per fairness condition, asked and reported as `agree: true | false | unknown`, counted in no verdict. Leads-to adds `stay`.
- [impl] **Rules A and B** are `spock_ir::sub_action` (`spock_ir/src/subaction.rs`), a port of rev 4's `subaction.py`. Where one applies VC 5 is proved without the solver and the report names the rule; otherwise it is `¬enabled` of the action's changing steps that `next` does not take, put to the solver. The rules are trusted in mode S.
- [impl] **Report.** A property a ranking certifies leaves the `not checked` list only when every obligation of the model is proved. The report adds one line: what the rankings certify, how each fairness condition is a sub-action, and `agree`. `--json` has it under `liveness`.
- [impl] **Deviations.** Cases replace the length function (§7). The pair order admits a step that keeps a rank and lowers the helper's code, which rev 4's edge rule did not. The evaluation checks of one ranking predicate under one prefix are one obligation, not one per operation: 2001 obligations and 3.1 s for `four` before, 1335 and 1.6 s after. `small` is unchanged; the N = 3 liveness is on **`small_live`**, which is `small` with `four`'s property, refinement and rankings. Adding them to `small` takes `spock check` on it from 1.2 s to 9.2 s [measured], and by `spock_gpu/src/lower.rs:574` makes it ineligible for the GPU's parity test, which lists it (not run: no GPU here).
- [measured] `ci/proof_certs.sh`, required passes. The fair refinement and the leads-to are proved in one run with safety, so each is under the time of its row.

  | model | N | obligations | wall, 5 runs | `agree` |
  |---|---|---|---|---|
  | `small_live` | 3 | 1133/1133 | 1.2 to 1.4 s | true |
  | `four` | 4 | 1335/1335 | 1.5 to 1.7 s | true |
  | `five` | 5 | 1549/1549 | 1.7 to 2.0 s | true |
  | `six` | 6 | 1751/1751 | 2.1 to 2.4 s | true |
  | `ci/rank/sfr` `live` | | 54/54 | 0.13 s | true |
  | `ci/rank/sfc` `live` | | 12/12 | 0.05 s | true |
  | `ci/rank/gap` `ok` (`gap4ok`) | | 7/7 | 0.03 s | true |
  | `ci/rank/phantom` `toggles` | | 5/5 | 0.03 s | true |
  | `ci/rank/en` `free` | | 13/13 | 0.06 s | true |

- [measured] In [the failed job](https://github.com/vrai-lang/vrai/actions/runs/48934967339/job/150506112584)
  and [its rerun](https://github.com/vrai-lang/vrai/actions/runs/48934967339/job/150511606698)
  on the same commit, all four proofs completed. In table order their final times fell
  from 3593, 3988, 4806 and 6007 ms to 1442, 1876, 3232 and 3248 ms. The slowdown
  affected the whole family. The logs do not measure CPU contention directly.
  In ten more Gate jobs with proof timings (runs 49845642836 through 49902057906),
  `six` took 2270 to 3506 ms and 1.14 to 1.38 times as long as `five` (rounded outwards).
- [impl] For [#166](https://github.com/vrai-lang/vrai/issues/166), keep the 5 s target and
  one retry for a slow, complete proof. Only `six` can exceed the target after retry,
  up to 1.5 times a passing `five` in that job. Both use the ring constraint. The ratio
  leaves room above the sample and the original table's 2.4/1.7. The 5 s cap on `five`
  bounds `six` at 7.5 s. A slowdown shared by both can pass within those bounds.
  `just proof-timing-test` checks the recorded pair and the cutoffs.

- [measured] Required failures, all killed.

  | mutant | fails |
  |---|---|
  | N = 5 with `q <= 9` | VC 2, `State::system is enabled`; `agree: false` |
  | rank `pos` alone | VC 3 at `initiate_probe` |
  | `clean` without the `q` clause | VC 3 at `initiate_probe` |
  | `inductive` without `inv` | VC 2, among others |
  | guard reading of `Q` | VC 2 of the hand-written property, 1 obligation |
  | `sfr`, `halt` also where `b` | VC 2, the `none` case |
  | `sfr`, `finish` weakly fair | refused by the front end |
  | `sfr`, inner rank constant | VC 3 at `tick` |
  | `sfr`, outer strong helper enabled | VC 2, `State::finish is not enabled` |
  | `phantom` `stuck` | VC 5, by the solver |
  | `en` `cut`, `eventually` | VC 2; `agree: false` |
  | `sfc` `weak`; `gap` `nop` (extra) | VC 3 at `toggle`; VC 2 |

- **The guard reading** was a mutant of rev 4's generator. Here the lowering is fixed, so it is a property written out with `enabled(detect_termination)` at the image as its `Q` and ranked as `four`'s fairness is: it fails where the generated one passes.
- [measured] `spock check` agrees where it can: it passes `sfr` `live`, refutes `gap` `nop`, and passes `phantom` `stuck` and `en` `cut`, the two vacuous models that VC 5 and VC 2 reject.
- [impl] Tests: `spock_smt/tests/ranking.rs` (each VC and its mutant, rules A and B and the solver's VC 5, binders, bounds inside `enabled`, `agree`), `spock_types/tests/lower.rs` (what the declaration refuses), the CLI's `prove.rs` (the `not checked` list).
- **Left.** A ranking cannot depend on the binders of a spec's fairness condition, and a helper cannot have binders. Inside `enabled`, only overflow is owed, and only in ranking and closure predicates: the refinement's step simulation, M1c's, still owes nothing for the spec's `next` at the image. No corpus run: no model outside `ewd998` and `ci/rank` declares `rankings`, and a model without them is encoded as before. The Lean side of rules A and B (`subActB`) is ML-L's.

**P1. The pipeline's statement (pipeline thread; days for the statement).**

- `ConstrainedRefines`, `FairnessC`, `MachineClosedC`, `RefinesC`, `SimOut` per decision 2, `LeadsToFC`, and the lemmas of §3: 302 lines in scratch, compiled [measured]. `elabRefine` accepts a constrained model (drop the check at `Elab.lean:1962` for the model, keep it for the spec) and `ElabRefinesC` concludes `ConstrainedRefines`.
- Landed [impl]: `ConstrainedRefines` and the certificates by the pipeline thread; `SimOut`, `LeadsToFC`, the change to `elabRefine` and `ElabRefinesC` with ML-L.
- Not estimated: the pipeline's enumerating checkers for `ConstrainedRefines` on the corpus. This plan does not need them.

**M2a. Lean safety for `four` against `elab` (2 to 3 weeks; needs no P1).**

- Commit `SafeCertC`. A script generates the shallow state, `enc`, and `Inv s := ∃ x, s = enc x ∧ C x ∧ I x`.
- Proof route: evaluation equations for `init`, each branch of `next`, the constraint, the invariants, by `simp` on `evalM`/`evalActionM` at `enc x` (§8). Arithmetic by rev 4's tactic (`grind (splits := 40)`, 1.6 to 6.1 s per VC shape [measured r3, r4]); bounds by `omega`.
- **Largest unknown, week 1**: closing the per-branch `next` equations.
- Negative test: the CTI of the invariant without `qb`, as two literal states, by `decide`.
- **Exit.** `lake build` yields `ElabSafeC ewd998 "four"` (`Verify.lean:46`), standard axioms, no `native_decide`. Report: generated and hand-written lines, time per equation and per VC, total build, and the share of VCs closed by the default tactic.

Done [impl, measured; Lean 4.36, 4 cores]:

- **Theorem.** `Pipeline.Proofs.Ewd998.ewd998Four : ElabSafeC Gen.ewd998 "four"` (`Proofs/Ewd998/Four.lean`), axioms `propext`, `Classical.choice`, `Quot.sound`; no `native_decide`. `scripts/axioms.lean` audits it with `four_elab`, `next_eq`, `step_inv`, `init_eq`, `cti_not_local`.
- **The spike closed, and without splitting `next`.** One equation gives the whole of `next` at a symbolic state: `evalActionM next (env (enc x)) = ((succs x).map enc, false)` under `C x`, `I x` and `Near x` (every counter and `pending` at most 4, which `C` and `typeOk` imply). Rev 5's unfolding did not close because `simp` split on every evaluator `match`. `Pipeline/SymEval.lean` restates each evaluator case as a total function with rewrite rules at its answers, so `simp` computes and never splits; `omega` discharges each checked-integer bound as a side condition. It covers the constructors `four` uses, not all of `Expr` and `Action`.
- **`elab` is evaluated by the kernel**: `four_elab : elabModel Gen.ewd998 "four" = .ok four` is `Eq.refl`, 1.5 s. `init` is likewise the kernel's evaluation to the 1,024 initial states (`init_eq`, 13 s), and their invariant is `decide` (4 s).
- **`ignoredKeys` gained `inductive` and `rankings`.** Neither is read by `elab` or by the engine, so no model's meaning changes. Seven more corpus models elaborate (260 of 275); the pointwise comparison with the engine's IR agrees on all five `ewd998` models (`four`: 10,099 agreements, no mismatch) and on `stock_ledger`. `natural_stock` is still rejected, for `Nat`.
- **Report.**

  | measure | value |
  |---|---|
  | generated lines | 1,110: `Model.lean` 963 (the elaborated model, by `scripts/proofcert_model.lean`), `Shallow.lean` 147 (`St`, `enc`, `C`, `I`, `inits`, `succs`, by `scripts/proofcert_ewd998.py 4`). The syntax tree `Surface/Gen/Ewd998.lean`, 1,365 lines, is the corpus generator's |
  | hand-written lines | 258 specific to `four` (`Four.lean`), 355 generic (`SymEval.lean`), 226 of generators |
  | time per equation | constraint 0.13 s; `next` 3.2 s; invariants 0.04 s, 1.6 s, 4.7 s, 0.07 s (`inv` and `type_ok` are evaluated once per token position); `init` 13 s |
  | time per VC | 0.10 s (96 VCs, 9.9 s: `grind` 31 ms, kernel 52 ms each) |
  | total build | 36 s for `Model.lean` and `Four.lean`; 11 min 16 s for the package from its dependencies' caches, with the corpus proofs |
  | default tactic | 96 of 96 VCs by `simp only` on the definitions, then `grind` with no options; `splits := 40` was not needed. The 8 side goals of the invariant equations close by `grind` too |

- **Negative test, changed.** No two literal states show the CTI by `decide`: `pass_token` keeps the sum that `inv` bounds, so the counterexample to induction without `qb` is an overflow, not a broken invariant. The test is the state `cti` (`C` and `I` without `qb` hold by `decide`; `q = −2^63`), at which `next` evaluates to an error, so `¬ four.LocalC (enc cti)` (`cti_not_local`); its mathematical successor has `q` outside 64 bits (`ctiNext_out`).
- **Left.** `Four.lean` is written for N = 4: the generator takes N, but the proof's case split over the token position and the `init` evaluation were run at 4 only. The CI step that compares the two generated files with their generators has not run in CI. M2b's question, whether `Four.lean`'s 258 lines can be generated, is open.

**ML-L. Liveness in Lean (3 to 4 weeks, after M2a, ML-S and P1).**

- Commit `RefCertC`, `LiveCertC` and their theorems; `subActB` and its lemma.
- Goal side: enabledness of `system` in the constrained system by a state-dependent witness (`initiate_probe` at `pos = 0`, else `pass_token(pos)`), with `qb` showing that the witness is in the model.
- **Exit.** `ElabRefinesC ewd998 deps "four"`, `SimOut` per decision 2, and `LeadsToFC M termination termination_detected`, standard axioms.
- **Exit, strong instance**: `ClosedRefines` for `sfr` from a `LiveCertC` through `constrainedRefines_plain`. About 1 week of the estimate.
- **Exit, negative**: `subActB` rejects `phantom` `stuck`.

Done: the first exit [impl, measured; Lean 4.36, 4 cores, on `205fbae`]. Not done: the strong instance, `subActB` and its negative.

- **Theorems** (`Proofs/Ewd998/Live.lean`), axioms `propext`, `Classical.choice`, `Quot.sound`; no `native_decide`. `scripts/axioms.lean` lists them with their parts.
  - `ewd998FourRefines : ElabRefinesC Gen.ewd998 deps "four"`, with `deps` the tree of `async_termination_detection.spock`. `ElabRefinesC` is: `elabRefine` accepts, the spec is `plain`, `ConstrainedRefines M A f` and `SimOut M A f` (decision 2). The model's fairness is `weakly_fair(system)` with constrained enabledness; the spec's is `weakly_fair(detect_termination)`.
  - `ewd998FourLeadsTo : ElabLeadsToFC Gen.ewd998 "four" "liveness"`: `LeadsToFC M termination termination_detected`, with `M` and the two predicates those `elabFull` gives.
  - `fourNonvacuous`: the constrained system has a fair behaviour, and its image is a fair behaviour of the spec.
- **Statements added to `formal/Pipeline`** (P1's remainder; the pipeline thread had `ConstrainedRefines` and the certificates). `SimOut` and `LeadsToFC` (`Constrained.lean`), as §3 and §4 give them. `RefCertC.simOut` and `SafeCertC.leadsToFC` (`ProofCert.lean`). `ExitRep.single` (`Fair.lean`): `ExitRep` with one level and one helper. `ElabRefinesC`, `ElabLeadsToFC` (`Surface/Verify.lean`).
- **`elab` changed in two places.** `elabRefine` no longer rejects a model with constraints; the spec's check stays. Every statement and checker that was about a plain model says so itself (`ElabRefines`, `plainly2`), and `pipeline refine` rejects such a model with the old message, so `ci/refines_expected.txt` is unaffected [not run]. `elabParts` reads `leads_to(p, q)` into `Elabd.leads` where the model's fairness is modelled; `ignored` is unchanged.
- **The certificate.** `LiveCertC four td fourMap` over M2a's `cert`, so the invariant is `C ∧ type_ok ∧ inv ∧ qb`. Mapping: `as_td`. Ranking, for the refinement's fairness condition and for the leads-to alike: one level, rank `round() * N + token.pos`, helper `system`, as `rankings` declares. `elab` does not read `rankings`, so the Lean `rank` is written after the source and is not stated equal to it. The theorems do not depend on that: they need only that it is a ranking.
- **Node rule** (`sys_enabled`): where `termination` holds and `termination_detected` does not, `system` has a state-changing step into the model. The witness is `initiate_probe` at `pos = 0`, whose guard follows from `inv`, and `pass_token(pos)` elsewhere, whose sum `qb` keeps at most 9.
- **Sub-action, deviation.** VC 5 is proved semantically: `system`'s successors are the first four of `next`'s (`sys_sub`, from the two evaluation equations), and `subActionC_of_steps` gives machine closure. No syntactic rule is used, so rule B is not exercised and `subActB` is not written.
- **The spec is evaluated symbolically too.** `tdnext_eq`: the spec's `next` at a symbolic state is the encodings of 29 guarded successors. `terminate` chooses from the set `{termination_detected, terminated()}` of two unknown Booleans; `SymEval` gained `setInsert`, `setEmpty` and that choice (`evalOneOfList_bool2`). The spec's `init` and the 1,024 initial images are the kernel's evaluation.
- **Generated**: `Model.lean` now also has the spec `td`, the mapping and the two predicates (`scripts/proofcert_model.lean`; 1,347 lines, 963 before), each stated equal to `elabRefine`'s or `elabFull`'s answer by `kernel_rfl`. `Surface/Gen/AsyncTerminationDetection.lean` (447 lines) is the exporter's tree, in `ci/elabdiff.py`'s `GEN`.
- **Report.**

  | measure | value |
  |---|---|
  | hand-written lines | 626 specific to `four` (`Live.lean`): the shallow spec, its 29 successors and the ranking are written for N = 4. Generic: 206 added to `Constrained.lean`, `ProofCert.lean`, `Fair.lean`, `SymEval.lean`, `Verify.lean`, `Elab.lean` |
  | `elabRefine`, `elabFull` in the kernel | 2.9 s, 1.5 s |
  | evaluation equations | mapping, the two predicates, `system`: under 1 s together; the spec's `next` 1.5 s |
  | simulation | 24 VCs, 2.1 s (`simp only`, then `grind` with no options); that a step of the spec is among `next`'s successors, 3.5 s |
  | initial states | 1,024 images in the spec's `init`, `decide`, 5.8 s |
  | edge rule and `stay` | 96 VCs (24 successors, 4 token positions), 27 s, 0.28 s each; needs `maxHeartbeats` raised |
  | node rule | 4 cases, 0.5 s |
  | build | `Live.lean` 38 to 42 s wall (its theorems are elaborated in parallel; the times above are each alone); with `Model.lean` and `Four.lean` 76 s |

- **Not run**: the whole package and `scripts/axioms.lean` (which imports it); the new names were audited by the same check on `Live.lean` alone. The CI steps that regenerate `Model.lean` and the syntax trees were run by hand and agree.
- **Left.** The strong instance (`sfr`) and `subActB` with its negative (`phantom` `stuck`). `Live.lean` is for N = 4, as `Four.lean` is. `ElabRefines → ElabRefinesC` on a plain model is not proved (`SimOut` there follows from machine closure). No enumerating checker concludes `ConstrainedRefines`, `SimOut` or `LeadsToFC`.

**M2b. Generic generator (about 3 months).** Gate lifted by Josh on 2026-12-11 ("Start M2b now"). Exit: M2a's and ML-L's theorems regenerated with no per-spec proof, and `lock_hs/two_procs` at both indices.

Design [prop]. Everything specific to `four` in M2a and ML-L is of three kinds: the shallow model (`St`, `enc`, `C`, `I`, `inits`, `succs`, 147 generated lines by an ewd998-only script), the lemma lists and case splits that `sym_eval` and `grind` need (`ev_four`, `open_state`, the range and update lemmas), and the assembly of the certificate from the equations (`cert`, `holds_enc`, `next_enc`, `init_enc`, about 100 lines). M2b removes each kind:

1. **Assembly once.** A structure `ShallowCert M` holds `St`, `enc`, `C`, `I`, `Good`, `succs`, `inits` and the equations (`con_eq`, `next_eq`, `inv_eq` per invariant, `init_eq`) and VCs (`step_inv`, `init_inv`, `good_of`); `ShallowCert.safeCertC : SafeCertC M` is proved once. The same for `LiveCertC` with the mapping, the spec's shallow model and the ranking.
2. **The layout from the initial states.** `enc` is read off `init`'s values, which the kernel already computes: a Boolean or an integer is a field, a pair is two, a map keeps its keys and makes each value a field, and a variant whose payloads are all the same constant is an enumeration (a Boolean for two constructors). No type information from `elab` is needed, and nothing about the layout is trusted: `next_eq` proves that every successor is `enc` of something. Sets, sequences and maps whose keys change are refused.
3. **The shallow model from `sym_eval`, not from a second evaluator.** A command runs `sym_eval` on `evalActionM next (env (enc x))` under the hypotheses `C x`, `I x` and the bounds of one more step, and defines `succs` as the list it reaches, with `next_eq` as the proof `simp` produced. The same for the constraint, the invariants and `inductive` (each a Boolean term `b x`, so `C x := b x = true`). Where `simp` stops at a range or a sum with a bound that depends on the state, the command splits on the field's values, which `I` bounds (`open_state` today). There is one evaluator; the generated terms are whatever it reaches.
4. **The VCs by one tactic**: open the state, split as in 3, `simp only` on the definitions, `grind`. M2a closed 96 of 96 and ML-L all of its VCs this way.

Slices, each a commit with its measurement: S1 assembly for safety; S2 layout; S3 derivation command and `four` safety regenerated, then N = 3 and 5; S4 liveness assembly and `elab` reading `rankings`; S5 `four`'s refinement and leads-to regenerated, and `sfr`; S6 `lock_hs/two_procs`.

Implemented (S1 to S4c and S6, 2026-12-11; S5's `sfr` is not done):

- **S1.** `Pipeline/ShallowCert.lean`: `ShallowCert M` and `safeC`, proved once. The initial states are not a field: `ShallowCert` asks that `init` does not err, gives a state, and gives only states `enc x` with `C x ∧ I x` (`init_err`, `init_ne`, `init_inv`). `ShallowCert.InitList` derives these from a list, as M2a's hand-written `Four.lean` does.
- **Deviation from 3.** The shallow model comes from a partial evaluator in the generator (`Pipeline/Shallow/Gen.lean`), not from a `sym_eval` command: it writes `succs`, `C`, `I` and `H` as Lean source, and the proof still rewrites with `sym_eval`, so the kernel checks that the model evaluates to the generated terms. The generator is not trusted; it is a second evaluator only in the sense that a mistake in it makes a proof fail.
- **The initial states by `init`'s choices (S3c).** Listing the initial states costs their number: ewd998 has `N · 4^N` (24,576 at `six`), and `six`'s `init_eq` ran out of memory at 15 GB. `Pipeline/Shallow/Init.lean` proves `AllOk` (no error, every state holds `Q`) by `init`'s action: a `letAct` value and a choice's domain are evaluated by the kernel; a domain whose values are one exact shape (Boolean variables where they differ, `2^k` values for `k` variables) is proved once for the shape's variables (`allOk_oneOf_shape`); any other domain is a case per value. The writer is `Pipeline/Shallow/InitGen.lean`. The proof's cost is the sum of the domains' sizes (`2·2^N + N` for ewd998), not their product.
- **Generated** (`scripts/proofcert_shallow.lean`, `Pipeline/Proofs/Gen/Ewd998{Small,Four,Five,Six}`, in `Pipeline.Proofs.Big`; CI regenerates them and fails on a difference): `ElabSafeC Gen.ewd998 m` for `m` in `small`, `four`, `five`, `six`, standard axioms, no `native_decide`:

  | model | nodes | initial states | `Safe.lean` (one core) |
  |---|---|---|---|
  | `small` | 3 | 192 | 10 s |
  | `four` | 4 | 1,024 | 23 s |
  | `five` | 5 | 5,120 | 47 s |
  | `six` | 6 | 24,576 | 89 s |

  Each file is about 200 lines with no proof specific to the model. Time roughly doubles per node: the consecution goals grow with the successors and the token position's values. Before S3c (initial states listed) the times were 12, 33 and 118 s, and `six` did not fit in memory.
- **Leads-to (S4b).** `Pipeline/ShallowExit.lean`: one level of a ranking (§7) over a shallow model, on the states of a predicate `U`. It consists of a rank, the helper's successors (`helper_eq`), `dec` with `dec_enc`, and four conditions. The rank is not negative. The helper has a successor in the constraint (`en`). No step raises the rank (`edge_le`), and a helper step lowers it (`edge_lt`). All but `en` are universal over a list of successors. `en` need not exclude a stutter, since `edge_lt` does. `ShallowExit.exitRep` gives the `ExitRep` of `ExitRep.single`, proved once. `Pipeline/ShallowLeads.lean`: `ShallowLeads` adds the premise and conclusion as predicates of `St` (`p_eq`, `q_eq`) and `stay` (the region `p ∧ ¬q` steps only into `p`), with one exit on `p ∧ ¬q`. `leadsToFC` gives `LeadsToFC`. `Pipeline/Surface/Rankings.lean` reads the model's `rankings`. The generator writes `Leads.lean` where a `leads_to` property has a ranking of one case and one level with a helper. It concludes `ElabLeadsToFC Gen.ewd998 m "liveness"` for `m` in `four`, `five`, `six`, with standard axioms. `small` has no liveness property. The conditions evaluate nothing, so their tactic drops `Small` and does not split on the token's position. The exceptions are `en` and `rank_nn`, where `grind` otherwise reaches its case-split limit at six nodes.
- **Refinement (S4c).** `Pipeline/ShallowRef.lean`: `ShallowRef P A f` gives `ConstrainedRefines` and `SimOut`, proved once through `LiveCertC`. It has these parts:
  - a shallow image of the spec: `StA`, `encA`, the mapping `F` as a function of `St` that `f` evaluates to (`map_eq`), and the spec's successors at the image (`next_eqA`);
  - `init_sim`;
  - `sim`, which takes the successor's invariant;
  - for each fairness condition of the spec (weak only): its successors at the image (`fair_eq`), and a `ShallowExit` on the states where it is enabled at the image;
  - `sub`, which says each fairness action of the model steps only as `next` does.

  The generator evaluates the spec's actions at the mapped symbolic state, so the spec's successors are a function of `St`. Two generator changes were needed:
  - a choice from two Booleans that may not be known (`{td, terminated'}`) is written as `SymEval.evalOneOfList_bool2` evaluates it;
  - consecutive successors under one guard are merged by rewrite rules (`Shallow/Lemmas.lean`).

  The initial states map to the spec's by `init`'s choices (`InitGen` with another leaf). It splits on the choices the mapping copies, here the nodes' `active`, so the spec's matching initial states are a few. Without that split, `grind` searched all 2^N combinations and six nodes took 15 minutes. The generated theorem is `ElabRefinesC Gen.ewd998 deps m` for `four`, `five`, `six`, with standard axioms. That is `ConstrainedRefines` and `SimOut` of `async_termination_detection::main` under `weakly_fair(detect_termination)`, the ranking `rank` with helper `system`. The refinement ranking is the one whose target is not a `leads_to` property.

  | model | `Leads.lean` | `Ref.lean` |
  |---|---|---|
  | `four` | 8 s | 23 s |
  | `five` | 16 s | 45 s |
  | `six` | 35 s | 100 s |

  With S1 to S4c, M2a's and ML-L's theorems are regenerated from the model with nothing written per model. The hand-written `Proofs/Ewd998/Four.lean` and `Live.lean` (N = 4 only) stay as the reference.
- **`lock_hs/two_procs` (S6).** The generator writes `Pipeline/Proofs/Gen/LockHsTwoProcs`. Its `Ref0.lean` and `Ref1.lean` conclude `ElabRefinesC Gen.lockHs deps "two_procs" k` for refinement 0 (`lock::main`) and refinement 1 (`peterson::main`). Its `Safe.lean` concludes `SafeC` of the model that `elabFull` gives with the used files, including the absence of deadlock. All three use standard axioms. The model gained `inductive = [inv_hs, lock_inv, lock_held]`. `lock_held` (the lock is taken only by a process in `Cs` or `L2`) was added because `inv_hs ∧ lock_inv` is inductive but admits a deadlocked state: both processes at `L1` with the lock taken. `spock prove` proves the list (140 obligations, 0.3 s), but it does not check deadlock; the Lean proof does (`succs_ne`).

  | file | lines | one core |
  |---|---|---|
  | `Safe.lean` | 167 | 7 s |
  | `Ref0.lean` (to lock) | 294 | 4 s |
  | `Ref1.lean` (to Peterson) | 595 | 17 s |

  What `ewd998` did not need, all in the generator or proved once:
  - **Used files.** The state's types come from `lock`, so the model elaborates only with its used files. `Safe.lean` states its model through `elabFull` with `deps`, and `ElabSafeC`, which takes none, is not concluded. `elabRankings` takes `deps` too.
  - **Layout beyond the initial states.** The initial state shows one constructor of each variant (`L0`, `Top`). The layout joins the initial states' with those of up to 500 states that a breadth-first run of `next` reaches. Only the layout is read off them, and a wrong layout fails the proof, not its soundness. An enumeration of more than two constructors is nested sums, one tag field each. A payload is laid out under its tag. Where a tag is not known, `guardSV` sets the other constructor's fields to their defaults, so that equal values have equal states: without it, `F y ∈ asuccs x` failed on states that differ only in fields no constructor reads.
  - **Matches and map comprehensions in `sym_eval`.** `evalM_matchSum` (`caseR`, with `caseR_ite` for a constructor that is not known) and `evalM_mapOf` (`mapOfR`, `evalMapOfList_cons`). `elab` reads a payload through a match whose other arms give `false`, under a guard that the constructor is the one. `sym_eval_ctx` is `sym_eval` with `simp`'s `contextual` switch, so the guard reduces the match; the generator uses it where a variant has fields. Membership in a set literal goes through `mem_canonSet`.
  - **One proof per refinement index**, in its own namespace `…Ref{k}`. A spec without fairness needs no ranking: `ShallowRef.exit` now ranges over the spec's fairness conditions, so `exit`, `fair_eq` and `weak` are vacuous, and so is `sub` for a model without fairness.
  - **Deadlock.** For a model that checks it, `succs_ne` (every state of `C ∧ I` has a successor) gives `ShallowCert.quiet`. A model with a terminal predicate is refused.
  - `dec` and `dec_enc` are written only where a ranked level needs them. They do not hold where a payload's fields are free.
  - **A generator bug, found here.** The evaluator built a set literal `{a, b}` as an `if true` merge and dropped `b`. `ewd998` never met a set literal outside the two-Boolean choice. The kernel rejected the resulting invariant, as designed.

  M2b's exit holds: M2a's and ML-L's theorems and `lock_hs/two_procs` at both indices are generated with nothing written per model. Regenerating `ewd998` after S6 changed only tactic lines and lemma lists, not its shallow model.

**Dropped.** Rev 5's M1b (guarded models). M2e and X1, as in rev 5.

**M3, every N, and M5, corpus**: no exit, as in rev 4.

## 10. Risks

- **The statement differs from the engine's on enabledness** (§3). It is the stronger of the two, and equal on `four`. A reader may still take the engine's `ok` on a constrained model with fairness for more than it is.
- **M2a's closing step** closed (§9, M2a). Unmeasured: the same route at another N or another spec.
- **Constraints and bounds VCs over the corpus**: unmeasured. Models that `spock prove` proves today as unconstrained may need new conjuncts.
- **z3 variance**: one refinement VC takes 6 to 7 s at N = 6 with `q <= 9`.
- **Statement ownership**: P1, `LeadsToFC` and `inductive` in `ignoredKeys` are changes to `formal/Pipeline`. The ranking syntax crosses the front-end ownership in `spock/AGENTS.md`.
- **H2** (kernel evidence for real fairness on an infinite-state model): the constrained `four` is finite-state. Its certificate still does not enumerate, and `qb`, `inv` and the ranking are those of the unbounded protocol, but the theorem is about a bounded system.

## 11. Decisions

Decided since rev 5 (Josh): the target is refinement under constraints. Earlier decisions stand: checked 64-bit integers; `formal/Cert` retires; sub-action as the machine-closure obligation; the order; the strong-fairness exits.

For Josh:

1. **Enabledness in `ConstrainedRefines`.**
   - **A (recommended): the constrained system's**, as in §3. It implies the engine's statement, the sub-action rule gives machine closure, and `agree` reports where the two differ.
   - **B: the engine's (TLC's).** Then machine closure needs `agree` as a required VC, and models such as the toy have no certificate, although `spock check` passes them.
   - Either way, that `spock check` passes `toy/en.spock` is a finding for the engine's owners: a liveness verdict under constraints can be about no behaviour.
2. **`SimOut` as a fourth conjunct** of what `ElabRefinesC` concludes (recommended). With it the theorem implies every check the engine makes of `four`. It proves for `four` (`out`).
3. **The proof models.** Put `inductive` and `qb` on `small` and `four`, add N = 5, 6 with `q <= 3(N−1)`, and retire `proof3`..`proof8`, which cannot pass the bounds VCs (recommended). Or keep `proofN` until M1c lands.
4. **`LeadsToFC`**: accept it as the meaning of `leads_to` under per-action fairness and constraints, in `formal/Pipeline`. Without it ML-L's exit is `ElabRefinesC` alone. Open since rev 5.
5. **Rule B** as part of the syntactic rule (recommended), or send those models to VC 5 in SMT form. Open since rev 4.

## 12. Replaying the generated four-process certificate

The baseline and tool sources are commit `32eb6f732690a699022187942e58013575cc1a0e`.
In a detached checkout, `git grep -nE 'InitC|nonvacuous' -- formal/Pipeline/Pipeline/Proofs/Gen/Ewd998Four`
finds no match. The handwritten `Ewd998/Live.lean` already has `fourNonvacuous`.
The generated `Safe`, `Leads` and `Ref` prove their closed statements. The missing step
for their own `m` is to take the head using `init_ne`, obtain its encoding and constraint
from `initOk`, then apply `stateIn_eq`. In `Proofs/CertFour.lean`, `admissible` gives
`∃ s, m.InitC s` and `nonvacuous` uses machine closure and refinement to give a fair
behaviour and its fair image. The general proof now obtains its initial witness from `SafeC.hasInitC`.

For `Tr.Frontend.ofJson GenG.ewd998`, model `four`, the replay checks

- `safe` (`ElabSafeC`), including global checks and local safety at constrained reachable states.
  Integers are checked signed 64-bit, counters and pending counts are bounded above by 3,
  token q by 9, and deadlock checking is off.
- `leadsTo` (`ElabLeadsToFC`, `"liveness"`). On every constrained behaviour with weak
  fairness of `system` using constrained enabledness, termination at k implies detection
  at some j ≥ k. Existence of a fair behaviour does not establish that termination occurs.
- `refines` (`ElabRefinesC`, index 0). The target is plain. Safety, machine closure and
  fair refinement via `as_td` to `async_termination_detection::main` with weak fairness of
  `detect_termination` hold. `SimOut` covers even excluded successors of reachable states.

The two new deductions on generated terms use only standard Lean axioms. Connecting
the three statements to the graph uses compiled `native_decide` in `model_elab`,
`leads_elab` and `refine_elab`, respectively. The source witness check uses `refine_elab`.
Reproduction checks agreement with the Rust parser/exporter. It assumes that reading of
the files and the Lean translator and evaluator as semantics. It supplies no independent
parser validation or equivalence to the production engine.

A separately assigned Astra reviewer runs the following on Linux with Bash, GNU tools,
Python 3, rustup and elan. Set `candidate` to the full integrated SHA available locally.

```bash
set -e
review=$(mktemp -d)/four
git worktree add --detach "$review" "${candidate:?}"
cd "$review"
rustup toolchain install 1.97 --profile minimal
elan toolchain install leanprover/lean4:v4.36.0
bash formal/Pipeline/scripts/cert-four.sh
git status --short
```

Record the SHA, versions and exit status. Require all manifest entries, graph and five
generated files to match, all three rejection messages, a successful Lean check and a clean
tree. The exporter, graph printer and writer revisions are pinned by file digest in
`formal/Pipeline/scripts/cert-four.sha256`. Review changes to their dependencies against
the baseline. Repeat cold after integration changes including initialization changes.
`lean-full` covers the proof imports, proof regeneration and axiom audit. It does not run
this replay, source graph comparison or negative controls. Neither CI nor the author's
run discharges independent replay.

### Finite non-vacuity policy

Pass `--local --require-nonvacuity` to `spock prove` to require this policy.
It is off by default because some specifications intentionally exclude triggers.
The earlier `--experimental-nonvacuity` spelling remains an alias.

In addition to the SMT proof, the checker explores the concrete
constrained machine, even without rankings. It asks whether **every** reachable state
admits a suffix satisfying all fairness clauses together. A changing fair action counts
as enabled only if its target and step pass the constraints, even if the action is
absent from `next`. A take requires the actual legal pair. Implicit stuttering remains
available. JSON records the fair-state count and a prefix to a blocked state if one exists.

For temporal properties, a root implication needs an initial witness. Under `always`,
or for `leads_to`, the antecedent can hold at any reachable position. The state must
admit a fair suffix. The diagnostic separates unreachable antecedents from those
reachable only on trapped prefixes, per occurrence and universal binding. It checks
state antecedents through conjunctions and universal quantifiers. An empty family
does not pass. The diagnostic reports implications in history and branching-time
formulas (including bounded `leads_to`) as unsupported. The same applies to nested
contexts without a position rule and step or future triggers. An implication
inside a Boolean helper is unsupported, even beside a witnessed trigger.
This includes implications in a quantifier's domain expression or any helper
it calls. For a supported universal quantifier, each witness in the body
still appears in its own row.
An empty inner domain records the outer bindings that made it empty.

The opt-in policy requires closure, at least one applicable antecedent and
a fair witness for every occurrence and binding. JSON reports `machine_closed`
separately from `coverage`. The latter distinguishes `no_applicable_trigger`,
`witnessed`, `missing_witness`, `unsupported` and `inconclusive`. Per-occurrence
rows distinguish unreachable, trapped and empty-domain cases. The combined
`policy` is `passed`, `failed` or `inconclusive`. A blocked prefix or a definite
missing witness fails the policy. Closure alone with no trigger is inconclusive.
Random, stateless, view-reduced and symmetry-reduced models remain excluded.
A search stop or evaluation error discards partial results.

The JSON `nonvacuity` field is independent of the SMT `outcome` and `unchecked` list.
A definite failure rejects the run even under `--ignore-expect` (raw exit 10 after
SMT success). An unfinished search, including a stop at the 100,000-state budget,
or unsupported input cannot establish non-vacuity (raw exit 15 after SMT success).
The diagnostic requires NV0 and cannot be combined with `--no-vacuity`. These are
engine observations. A witnessed antecedent establishes neither the response nor
a replayable Lean certificate.

The hosted `just nonvacuity-corpus` check runs the finite policy over the F0023
inventory. It reports complete fairness analyses out of 104 fairness models and
counts a declared temporal request as active if at least one concrete antecedent
instance was checked. Generated refinement children do not inflate the 155
requests. The report lists concrete loader refusals and incomplete searches
separately. It does not rerun SMT.

## Shortcuts

Deliberately deferred work. Each one has an open [`shortcut`](https://github.com/vrai-lang/vrai/issues?q=label%3Ashortcut) issue that says what was skipped, why, the risk and what closes it. This is not the semantic scope.

- [#163](https://github.com/vrai-lang/vrai/issues/163) remains open for [general constrained closure and antecedent reachability](research/temporal-obligations.md). The ranking route in §7 can establish closure for a particular certificate. The finite non-vacuity policy above leaves independent certification and non-enumerable models open.
