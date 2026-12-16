# Verified verdicts for Spock models: plan, rev 5

Dec 9, 2026. Repo `vrai-lang/vrai`, branch `claude/project-thread-yjr7wr` (package `formal/Pipeline`, CI `pipeline.yml`), off main 59dfb84 (rebased onto current main in M1; PR 25 has since merged), Lean 4.36. Reviews of revs 1 through 4 are beside this file. See the [verdict comparison finding](review/findings.md#verdict-comparison).

Rev 5 makes the rev 4 review's three required edits and its polish:
- **R1.** One evaluation mode parameter (short-circuit or exhaustive), shared by Typed TLA and the IR. The simulation is proved over the mode, so symmetric verdicts also go through the IR.
- **R2.** Symmetric violations are un-renamed with the search's own hints. Errors that only exhaustive evaluation raises are inconclusive.
- **R3.** `Rep` carries the global facts. Three generic theorems (safety, `◇□`, `~>`) replace the per-checker proofs.

## Goal and scope

The goal is a Lean theorem for each successful check and each demonstrated violation.
Today only selected file verdicts have proofs. A Rust success or a CI comparison alone
gives no theorem. See F0019 for temporal coverage and the separate safety verdict.
Liveness violations (fair lassos) are M13's ("M13 status"). An error that only exhaustive
(symmetric) evaluation raises is reported inconclusive, with a fallback to the run without symmetry.

Josh's three directions are met as follows:

- **Proved once, for all models:**
  - the checker;
  - the lowering Typed TLA → spock_ir (calculus-to-IR adequacy);
  - symmetry reduction.

  The per-model objects that remain are the model term and the closed proposition `verify M = true`. Small models discharge it with `decide +kernel`. Large ones use `native_decide`, which adds one per-theorem axiom (`<thm>._native.native_decide.ax_1_1` in 4.36) and trusts the compiler.
- **No certificates.** The search runs inside `verify`, unproved, and the check that follows it makes its correctness irrelevant. Lean consumes no Rust artifact. A violation's trace is found in the term (`findViolation M`), not supplied.
- **Agreement tests outside the theorems.** The pointwise diff against Spock's own IR (M3 exit, M5) tests the trusted translation from `.spock` text. No theorem depends on it.

## Three generic soundness theorems

Every checker is an instance of three theorems over a representation relation: one for safety, one for `◇□`, one for `~>`. `Safe` and the liveness statements therefore change in one place each. The rev 4 review proved `rep_sound` and `stab_rep` in this form (`plan-rev4-evidence.lean`, standard axioms).

```lean
structure Rep (M : Model) (X : Type) where
  R      : Val → X → Prop          -- identity; enc; block permutation; enc after a block permutation
  T      : X → Prop                -- the checked set (membership in the state tree)
  checks : X → Prop                -- what the checker evaluated at x
  global : (∀ φ ∈ M.assumes, eval (fun _ => none) φ = .ok (.bool true)) ∧
           (evalAction (fun _ => none) M.init).2 = false ∧ ∃ s, M.Init s
  init   : ∀ s, M.Init s → ∃ x, R s x ∧ T x
  local_ : ∀ s x, R s x → T x → checks x →
             (evalAction (Model.env s) M.next).2 = false ∧ M.Holds s ∧ M.NotDead s
  step   : ∀ s x s', R s x → T x → checks x → M.Next s s' → ∃ x', R s' x' ∧ T x'
theorem rep_sound (r : Rep M X) (hc : ∀ x, r.T x → r.checks x) : Safe M

-- generic over S, N, P : S → Prop; instantiated with S := Val, N := M.Next,
-- P s := eval (Model.env s) φ = .ok (.bool true)
theorem stab_rep (R : S → X → Prop) (T : X → Prop) (rk : X → Nat)
    (hI : ∀ s, I s → ∃ x, R s x ∧ T x)
    (hS : ∀ s x s', R s x → T x → N s s' → s' ≠ s →
            ∃ x', R s' x' ∧ T x' ∧ rk x' ≤ rk x ∧ (¬ P s → rk x' < rk x))
    (hE : ∀ s x, R s x → T x → ¬ P s → Enabled N s)
    (σ : Behavior S) (h0 : I (σ 0)) (hN : NextOrStutter N σ) (hF : WeakFair N σ) :
    ∃ k, ∀ m, k ≤ m → P (σ m)
theorem leadsTo_rep (R : S → X → Prop) (T : X → Prop) (rk : X → Nat)
    (hP : ∀ s, P s → ¬ Q s → ∃ x, R s x ∧ T x)
    (hS : ∀ s x s', R s x → T x → ¬ Q s → N s s' → s' ≠ s →
            Q s' ∨ ∃ x', R s' x' ∧ T x' ∧ rk x' < rk x)
    (hE : ∀ s x, R s x → T x → ¬ Q s → Enabled N s)
    (σ : Behavior S) (hN : NextOrStutter N σ) (hF : WeakFair N σ) :
    ∀ k, P (σ k) → ∃ m, m ≥ k ∧ Q (σ m)
```

All three are compiled with standard axioms in `plan-rev5-evidence.lean` (`rep_sound'` is the form above, with `checks x` available to `step`).

`R` need not be functional, so the symmetric instance needs no canonical representatives. On the IR side, `enc_inj` discharges `s' ≠ s`.

`Safe` is the source-level statement, with deadlock and assumptions (rev 2 review finding 4):

```lean
def Safe (M : Model) : Prop :=
  (∀ φ ∈ M.assumes, eval (fun _ => none) φ = .ok (.bool true)) ∧
  (evalAction (fun _ => none) M.init).2 = false ∧ (∃ s, M.Init s) ∧
  ∀ s, Reachable M.Init M.Next s →
    (evalAction (Model.env s) M.next).2 = false ∧ M.Holds s ∧
    (M.deadlock → (evalAction (Model.env s) M.next).1 ≠ [])
```

Instances:

| Checker | `X` | `R` | Milestone |
|---|---|---|---|
| `verify` (Typed TLA) | `TT.Val` | `=` | M1 (today's `checkTree_sound`, re-derived) |
| `verifySym` (Typed TLA, representatives) | `TT.Val` | `∃ π ∈ Perm M.symmetry, s = π • x` | M4 |
| `verifyIR` (lowered) | `IR.Val` | `Canon s ∧ enc s = x` | M3 |
| `verifyIRSym` | `IR.Val` | `∃ π, s = π • x' ∧ Canon x' ∧ enc x' = x`, with the IR in exhaustive mode | M3 + M4, +2–4 days (below) |

## Verdicts and their statements

A stateful safety proof requires at least one initial state that satisfies the state
constraints (`SafeC.hasInitC`, #170). If no candidate survives, `pipeline verdict` reports
`empty_init` and exits 150, as long as no earlier check failed. There is no counterexample
trace in this case. Run `just init-constrained-test` for the two Lean checkers and
`just init-constrained-diff` for the initialization fixtures after `just init-constrained-build`
and `just init-constrained-rust`.

| Verdict | Theorem | Route |
|---|---|---|
| holds | `verify_sound : verify M = true → Safe M` (and the IR and symmetric variants) | all |
| exact state count (also through the IR, via `enc_inj`). Not implemented: no `verifyCount` exists, and the state counts in docstrings are unproved | `verifyCount M = some n → ∃ S, S.Nodup ∧ S.length = n ∧ ∀ s, s ∈ S ↔ Reachable M.Init M.Next s`: predecessor index per state, strict order checked on the tree's in-order list | Typed TLA; under symmetry the count is of orbits only with least-of-orbit representatives (`|G|` renamings per state), otherwise an upper bound |
| invariant violated | `replay_violation`, with `IsTrace` (newest first) and `isTrace_reachable` | Typed TLA (`findViolation M`, or `findViolationSym M` under symmetry, in the term) |
| evaluation error | `replay_error`, `init` error included | Typed TLA only: the IR errs where Typed TLA does not (i64, limits) |
| deadlock | `replay_deadlock (h : replayDead M tr = true) : IsTrace M tr ∧ ∃ s, tr.head? = some s ∧ evalAction (Model.env s) M.next = ([], false)` | Typed TLA |
| any of the three above | `replay_refutes : … → ¬ Safe M` (the non-vacuity check) | Typed TLA |
| `◇□P` under `WF(next)` | `stab_sound : checkStab M P = true → Safe M ∧ Stab M P`, an instance of `stab_rep` | all instances |
| `P ~> Q` under `WF(next)` | `leadsTo_sound : checkLeads M P Q = true → Safe M ∧ ∀ σ, M.Init (σ 0) → NextOrStutter M.Next σ → WeakFair M.Next σ → ∀ k, P (σ k) → ∃ m ≥ k, Q (σ m)`, an instance of `leadsTo_rep`. `checkLeads` checks, on the states reachable from a `P`-state before `Q`: every `P ∧ ¬Q` state is represented; every state-changing step from a `¬Q` state enters `Q` or strictly lowers the rank; every such state has a state-changing successor | all instances |
| `◇□P` violated | `refuteStab_sound : refuteStab M P l = true → ¬ Stab M P`, with the witness in `refuteStab_run`: `l.run` is a fair behaviour of `M`, `WF(next)` holds on it and `P` fails infinitely often | Typed TLA (the lasso `l` found in the term); M13 |
| `P ~> Q` violated | `refuteLeads_sound : refuteLeads M P Q l = true → ¬ LeadsTo M P Q` | Typed TLA; M13 |
| refinement violated | `refuteRefine_sound : refuteRefine M A f l = true → ¬ Refines M A f`: `l.run` is a fair behaviour of `M`, and the mapping errs on it or its image is not a fair behaviour of `A` | Typed TLA; M13 |

`Stab` is stated on `TypedTLA.Temporal`, whose `Enabled` and `WeakFair` use non-stuttering steps (`Temporal.lean:37-42, 86-89`):

```lean
def Stab (M : Model) (P : Expr) : Prop :=
  ∀ σ : Behavior Val, M.Init (σ 0) → NextOrStutter M.Next σ → WeakFair M.Next σ →
    ∃ k, ∀ m, k ≤ m → eval (Model.env (σ m)) P = .ok (.bool true)
```

`checkStab` uses the criterion the rev 2 review gave as complete for finite graphs. The rank comes from the SCC condensation, computed in the term and untrusted:
- the rank never increases on a state-changing step;
- it strictly decreases on every state-changing step out of a `¬P` state;
- every reachable `¬P` state has a state-changing successor.

The core is `stab_rep`. Completeness is claimed only after it is proved; until then the check is called sound and its rejections mean nothing.

**M2 status.** Implemented in `formal/Pipeline/Pipeline/Live.lean`, standard axioms:
- `stab_rep`, `leadsTo_rep`, `Stab` and `LeadsTo` as stated above.
- `stab_sound : checkStab M P t rk = true → Safe M ∧ Stab M P` and `leadsTo_sound : checkLeads M P Q t u rk = true → Safe M ∧ LeadsTo M P Q`, for any tree `t`, region `u` and rank `rk : Val → Nat`. Both are instances with `R` equality. `leadsTo_sound` instantiates `leadsTo_rep` with `P` strengthened by reachability.
- `verifyStabK`/`verifyStabN` and `verifyLeadsK`/`verifyLeadsN` with `*_sound`: the search, the region and the rank are in the term. The rank is the longest weighted path, computed by iteration to a fixed point (the fallback in the M2 row), not an SCC condensation. It reduces in the kernel.
- Verdicts: token ring 3×3 `◇□unique_token` and one leads-to in the kernel; 5×5 and 6×6 (spock's `six`) `◇□unique_token` by `native_decide`. Rejected: a `create_token` mutant, a false `◇□`, a false `~>`.

Done since: the `Stab` and leads-to instances through the plain IR ("M8 status") and on orbit representatives ("M7 status"). Still proposed: completeness of either check; fairness other than `WF(next)`; fair-lasso violations (M6).

## Symmetry (M4, and M3's exhaustive mode)

`plan-rev3-evidence.lean` compiles a counterexample to plain equivariance. Quantifiers, `choose` and `min`/`max` stop at the first decisive element in atom-index order, so a renaming turns an `ok` into an error. The fix is Spock's own rule (`SpockIR/Eval.lean:13-17`: under symmetry the engine evaluates exhaustively). It is one mode parameter `x : Mode` (`short | exhaustive`), on both evaluators:

```lean
def evalM : Mode → ValEnv → Expr → EvalRes            -- exhaustive: forallIn/existsIn visit every element
theorem evalM_short : evalM .short = eval              -- proved once; existing theorems untouched
theorem evalM_ok    : evalM .exhaustive ρ e = .ok v → eval ρ e = .ok v
def symOK (B : Blocks) : Expr → Bool                   -- no choose; no atom literal of a block
theorem evalX_equi  : symOK B e = true → π ∈ Perm B → Canon⋆ ρ →
                      evalM .exhaustive (π • ρ) e = (evalM .exhaustive ρ e).map (π • ·)
```

`π • ·` re-sorts sets and maps. The action analogue `evAM_equi` states equal error flags and equal membership up to `π`, not list equality: `oneOf` iterates in value order, and `π` changes that order. Membership is all `Rep.local_` and `Rep.step` need. Every set case uses one missing lemma, budgeted in M4: two sorted, duplicate-free lists with the same members are equal.

On the IR, `evalF` gains the same mode, used by `quantF` and `enabled`; `Mono.lean` and `Den.lean` take the parameter. `sim_e` is stated over the mode:

```lean
theorem sim_e (hR : EnvRel σ ρ env) (h : evalF x n c fuel env (lowerE σ e) = .ok w) :
  ∃ v, evalM x ρ e = .ok v ∧ Canon v ∧ enc v = w
```

Only the quantifier cases differ between modes. `verifyIRSym` runs the IR in exhaustive mode, so its `Rep` instance goes through: at a representative, the IR check gives `evalM .exhaustive ok`, `evalX_equi` carries it to every orbit member, and `evalM_ok` carries that to `eval`. Cost: +2–4 days over M3 + M4. Once M4's IR part adds the mode, the walk diff runs the reference evaluator in exhaustive mode on the symmetric corpus models to confirm it matches the engine there. `sim_a` is stated over the mode too, with `evAM`, the action form of `evalM`.

- **Carrier.** `Model` gains `symmetry : Blocks`, a list of disjoint atom-index blocks, one per symmetry type. `elab` and the hand terms give every atom type its own block (Paxos's acceptors and values share indices today, `Paxos.lean:92-93`; that is fixed in M4).
- **Constants.** Domain sets and constants (`QUORUMS`, type domains) are `Model.consts`, evaluated once and bound in the environment, never `letIn` inside expressions that `symOK` scans. `verifySym` checks that every generator fixes each one: Spock's rule, checked rather than trusted.
- **Group.** A renaming permutes each block and fixes everything else, so no `SymGroup` hypothesis is needed. `Perm B` is words of adjacent transpositions within blocks. With no Mathlib, "fixed by every generator implies fixed by every `π`" and closure under composition are then list inductions. A hint is such a word: untrusted, and checked by construction.
- **Reuse.** `TypedTLA/Symmetry.lean` (`:23-131`): `SymmetryAction` and the shape of `SymmetricSpec`. `reachable_orbit_quotient` needs a canonical `rep` and is used only for the exact orbit count. The `Rep` instance needs equivariance only at checked representatives, which `evalX_equi` gives. It does not need `SymmetricSpec` for `M` globally, which can fail where exhaustive evaluation errs and short-circuit evaluation does not.
- **`choose`.** 3 of the corpus's 12 symmetric specs use `choose`. M5/M6 widening: exhaustive `choose` errs unless its witness is unique or its domain value has no block atom. Both cases are equivariant. This is stricter than the engine, which is sound.
- **Deadlock** transfers: an empty successor list is equivariant.
- **Violations under symmetry.** The search keeps, per representative, its parent and the hint `π`. `findViolationSym M` composes the hints along the representative path into a concrete trace: untrusted, and linear in the path. It hands that trace to the existing `replay_*`, so there is no new theorem, and no unreduced re-search (which could cost up to `|G|` times the quotient search).
- **Exhaustive only where order is observable.** The engine evaluates exhaustively only over domains whose type can hold a permuted atom (`atom_ordered`, `spock_engine/src/compile.rs:2562-2570`, `symmetry.rs:181-189`). `evalM .exhaustive` follows the same per-domain rule: the domain's static type decides, and `evalX_equi` still holds because `π` fixes atom-free domains. So Lean and the engine agree on atom-free short-circuits.
- **Errors only exhaustive evaluation raises** (over atom-holding domains). Lean proves an error verdict when the un-renamed trace errs under `eval`. Otherwise the verdict is inconclusive and the model is rerun with `verify`, without symmetry.
- **Liveness under symmetry.** A step `s → π s` with `π s ≠ s` changes the state in `M` but is a self-loop in the quotient. `checkStabSym` classifies steps before renaming, and its rank must be orbit-invariant, so models with such cycles outside `P` are rejected, not mis-proved.
- **Coordination.** The "Fold symmetry into the end-to-end proof" thread has been told plain `evalF` equivariance is false. If it proves IR equivariance for an exhaustive `evalF`, `verifyIRSym` can use it in place of the composite instance; nothing here waits for it.

### M4 status

Implemented (`formal/Pipeline/Pipeline/SymModel.lean`, `IR/Sym.lean`, `IR/CheckSym.lean`, 461 lines; `Proofs/Sym.lean`, `Proofs/SymNative.lean`; standard axioms only, checked by `scripts/axioms.lean`). It is the composite route the "Coordination" item allows: the IR's own equivariance theorems, with no mode on Typed TLA.

- `verifyIRSym S` and `verifyIRSym_sound : verifyIRSym S tbls frame fuel = true → Safe S.closed`, an instance of `rep_sound` with `R s x := Canon s ∧ WF x ∧ ∃ g, g.Ok c ∧ enc s = x.rename g`. The search runs `SpockIR.evalS` (exhaustive over atom-holding domains) and keeps the least renaming of each state. The check is closure up to renaming.
- The proof at a representative: `SpockIR.successors_rename` and `predicate_rename` (equivariance and agreement, `SpockIR/Equivariant.lean`, `SymAgree.lean`) give the plain evaluator's answer on every renaming; M3's `Lowers` (`sim_e`, `sim_a`, unchanged) gives Typed TLA's. `Renaming.Ok` is closed under composition and inverse (`SpockIR/Group.lean`), which is all `Rep.step` needs.
- Atom blocks: `enc` gives atom `a` the IR type `a / 16` and keeps its index, so `cmp_enc` is unchanged. Paxos's values moved to block 1.
- Constants: `SymModel` carries them as closed expressions; `SymModel.closed` binds them with `letIn`/`letAct` around every part, and `lowerSym` puts their values in the IR context's constants. `tableOk` checks that each renaming fixes each constant.
- Hints are tables (`SpockIR.Renaming.ofTable`), not words of transpositions: a table that is not a permutation is the identity by construction, and `tableOk` rejects a table that lists a type outside the declared symmetry.
- Verdicts: Paxos `one_acceptor` with its declared symmetry and lost update with a bound for three processes (22 representatives of 84 states) in the kernel; Paxos `three_acceptors` with `symmetry = [Acceptor, Value]` by `native_decide` (443 representatives of 3,921 states, 2,682 generated: `spock check`'s numbers with that symmetry added), and `three_ballots` (17,153 of 185,369, `Proofs/Big`).
- Negative tests: the two-atom counterexample (`symCx_unsafe`, `symCx_rejected`, and `symCx_exhaustive`: the plain evaluator accepts the invariant at the representative, `evalS` does not); `hintOutside_rejected`; `junkHint_identity`; `constNotFixed_rejected`, `paxosLopsided_rejected`; `namedAtom_rejected`.

Deviations from the text above: no `evalM`, `evalX_equi`, `symOK` or `verifySym` on Typed TLA (the IR route makes them unnecessary; `symOK`'s role is played by `evalS`'s dynamic refusals); `Model` is unchanged and `SymModel` wraps it; `Perm B` is `Renaming.Ok`, not words; `choose` follows `evalS` (unique witness, or a domain whose order no renaming changes).

Not implemented in M4: `findViolationSym`, `checkStabSym` and leads-to under symmetry, and refinement on representatives (all done in M7, below); the exact orbit count as a theorem (still proposed).

### M7 status

Implemented (`formal/Pipeline/Pipeline/IR/SymParts.lean`, `IR/LiveSym.lean`, `IR/RefineSym.lean`, `IR/RefineSymVerify.lean`, `IR/ViolationSym.lean`, `Surface/ElabSym.lean`; `Proofs/SymLive.lean`, `Proofs/SymRefine.lean`, `Proofs/ElabRefineSym.lean`, `Proofs/ElabRefineSymNative.lean`; no `sorry`, standard axioms plus one `native_decide` axiom per listed compiled verdict, checked by `scripts/axioms.lean`). Every verdict uses M4's relation `RepSym c` unchanged.

- **Parts in contexts of their own.** A predicate, the mapping, each fairness action and the spec are lowered separately with the model's constants and symmetry (`lowerVal`, `lowerAct`, `lowerRef`; `Alike`), so a renaming that is `Ok` in the model's context is `Ok` in each. `Orb c g s x` (`Canon s`, `WF x`, `g.Ok c`, `enc s = x.rename g`) transports successors, enabledness, values and truth from a representative to the state (`Orb.step_iff`, `Orb.enabled_iff`, `Orb.val`, `Orb.bool`).
- **`Stab` and leads-to.** `checkStabSym_sound : Lowers M c → LowersVal φ cP → Alike c cP → checkStabSym c cP tbls t rk = true → Safe M ∧ Stab M φ`, an instance of `stab_rep`; `checkLeadsSym_sound : … → Safe M ∧ LeadsTo M φ ψ`, an instance of `leadsTo_rep`. `verifyStabSym_sound : verifyStabSym S P tbls frame fuel = true → Safe S.closed ∧ Stab S.closed (bindE S.consts P)` and `verifyLeadsSym_sound : … → Safe S.closed ∧ LeadsTo S.closed (bindE S.consts P) (bindE S.consts Q)` compute the ranks in the term. Steps are classified before renaming: a raw successor `y ≠ x` is a move even inside `x`'s orbit. `orbitAll` reads the region and the rank at every tree node that a renaming tried sends `y` to, which is the check that the rank is orbit-invariant.
- **Rejected, by design.** A cycle `s → π s` with `π s ≠ s` outside `P` admits no orbit-invariant strictly decreasing rank, so the check fails and the verdict is inconclusive; the caller reruns on the full state space. No Emerson–Sistla annotated quotient is implemented.
- **Refinement.** `checkRefineSym_sound : LowersRef M A f R → checkRefineSym M.fairness A.fairness R tbls t h = true → ClosedRefines M A f` (`Safe M ∧ MachineClosed M ∧ Refines M A f`): `refines_rep`, with `fair_exit` for each fairness condition of the spec, weak or strong, and `machineClosed_of_subAction`, all read at representatives. `verifyRefineSym_sound : verifyRefineSym S tbls frame fuel = true → ClosedRefines S.sm.closed S.sa.closed S.f` for a `SymRefine` (model, spec and mapping over one list of constants, and the blocks). Its fairness conditions (`enabledIn`, `levelB`, `leaveB`, `subB`, `holders`) are functions of lists over a `StateEq`, in `Refine.lean` and `RefineVerify.lean`; `ranksOf` is shared with `View.hints`.
- **Not a `View` instance (follow-up).** M8's checks are written once on a `View` ("M8 status"), and the checks on representatives are not an instance of it. `View.Sound` relates a state to its representation by a function `enc`, injective on canonical states, and each successor list holds exactly the encodings of the successors. On representatives the relation is `RepSym c`, which is not functional: a successor is classified at the raw target `y` and its rank is read at every tree node of `y`'s orbit (`orbitAll`). So two things exist twice: the `StateEq` helpers repeat `View.enabledIn`, `View.levelB`, `View.leaveB`, `View.subB` and `View.holders`, and `stabAtSym`, `leadsAtSym` and `refineAtSym` repeat the shape of `View.stabAt`, `View.leadsAt` and `View.refineAt`. Both sides are instances of the same generic theorems (`stab_rep`, `leadsTo_rep`, `refines_rep`), so no proof of fairness or ranking is repeated. One representation needs `View.Sound`, `Lists` and `Closed` restated over a relation with a per-edge reading of the rank, and `View.stab_sound`, `View.leads_sound` and `View.refine_sound` re-proved from it: proposed, not done.
- **Violations.** `findViolationSym S` keeps, per representative, its parent and the renaming composed from the hints, and un-renames the representative path into a concrete trace. `refuteSymB` gives it to `refutesB` (the replay of `Replay.lean`, split out of `refuteB`), so `refuteSymB_sound : refuteSymB S tbls frame fuel = true → ¬ Safe S.closed` is `refutesB_sound`: no new replay theorem and no unreduced search. Shown on lost update with 2 processes (8 representatives of 13, trace of 5 states) and 3. An error that only `evalS` raises yields no trace: inconclusive (`symCx_inconclusive`).
- **`.spock` files.** `elabRefineSym` and `elabModelSym` (`Surface/ElabSym.lean`) read `symmetry`: `symBlocks` gives type `i` of the setting block `i + 1`, and `hoist` turns the literals that hold permuted atoms into constants, which `tableOk` then checks. `ElabRefinesSym` and `ElabSafeSym` are the statements. `elabModel` and `elabRefine` are unchanged in meaning (`blockSize = 0`).
- **The 4 models of `ci/certs_sym.txt`**, each on spock's count of representatives (`scripts/counts.lean` compares them):

| model | states | representatives | theorem |
|---|---|---|---|
| `paxos` `one_acceptor` | 25 | 25 | `ElabRefineSym.paxosOneAcceptorVoting`, kernel |
| `voting` `three_acceptors` | 599 | 77 | `ElabRefineSymNative.votingThreeAcceptorsConsensus`, `native_decide` |
| `german_control` `two_nodes` | 1,461 | 735 | `ElabRefineSymNative.germanControlCmp`, `native_decide` |
| `german_data` `two_nodes` | 3,390 | 852 | `ElabRefineSymNative.germanDataControl`, `native_decide` |

- **Negative tests.** `passCycle_rejected` and `passFlagCycle_rejected` (the cycle outside `P`), `namedRank_rejected` (a rank that distinguishes orbit members), `lostLive3_false_rejected`, `lostFlagUnfair_rejected`, `lostFlagWrongMap_rejected`, `lostFlagNoStep_rejected`, `paxosIdentity_rejected`, `germanDataIdentity_rejected`, `votingSpecStronger_rejected`.

Not implemented: `Stab` on representatives for an elaborated model (`verifyStabSym` is not wired to `elabFull`'s `stabs`; no corpus model with a symmetry has such a property that `elab` accepts); a proof that `hoist` preserves meaning (it is part of `elab`, a definition); `elabModelSym` with used files (as `elabModel`); annotated quotients; the exact orbit count as a theorem; fairness on the 4 symmetric corpus models (they declare none, so their fair-exit and machine-closure obligations are empty; `lostFlag3` and `passFlag_fair` exercise them).

## Lowering Typed TLA → spock_ir, proved once (M3)

- **Values.** `enc` (pair → tuple, inl/inr → ctor 0/1, atom block `b` → atom `T_b`). `Canon` means sorted, duplicate-free and bitvector-free. `cmp_enc : Canon a → Canon b → IR.Val.cmp (enc a) (enc b) = TT.Val.cmp a b`, after renumbering Typed TLA's `tagRank` to the IR's (compiled with no proof edits). `enc_inj : Canon a → Canon b → enc a = enc b → a = b`, which liveness needs ("state-changing" must agree).
- **Environments.** `Scope` and `EnvRel`, with `EnvRel.put_fresh` proved once; `lower` rejects unbound variables.
- **Simulation.** `sim_e` for each constructor, and `sim_a` with three clauses: no error; every Typed TLA successor is canonical and its `enc` is listed; every listed IR successor is some Typed TLA successor's `enc`.
- **Strict lowerings.** `mem` → `subset (set [x]) c`; a `keys` guard on map index and update; guards on `len` and `seqIdx`.
- **IR state tree.** Ordered by `SpockIR.Val.cmp`, with membership sound by `Val.eqB_sound` (`Cert/Spock.lean:34-56`).
- **Which verdicts come through the IR.** `holds`, exact count, `Stab` and leads-to. Error verdicts never do: an IR error is inconclusive.

### M3 status

Implemented (`formal/Pipeline/Pipeline/IR`, 3,039 lines; `Proofs/IR.lean`, `Proofs/IRNative.lean`; standard axioms only, checked by `scripts/axioms.lean`):

- `enc`, `Canon`, `cmp_enc`, `enc_inj`; `tagRank` renumbered with no proof edits in `TypedTLA`.
- `lowerE` for every expression constructor except the six bit-vector ones, which it rejects; `lowerA` for every action constructor. `Scope` is a list of optional names (a nameless entry is a lowering temporary); a variable's local is its depth; the frame size `N` is a parameter of `verifyIR` (default 32).
- `sim_e` and `sim_a` (the three clauses, as `Listed`), in short-circuit mode.
- `verifyIR` and `verifyIR_sound : verifyIR M frame fuel = true → Safe M`, an instance of `rep_sound`. The state tree and its search are one generic `Tree α`, shared with `verifyK`.
- Verdicts through the IR: token ring 3×3, Paxos `one_acceptor`, lost update (kernel); token ring 4×4 and 5×5, Paxos `three_acceptors` (`native_decide`). `verifyIR` equals `verifyK` or `verifyN` on each model compared.
- Negative tests: `memOnMap_rejected`, `lenOfSet_rejected`, `chooseEmpty_rejected` (the Typed TLA run errs, `verifyIR` is false); `mem_nonstrict_unsound` (lowering `mem` to the IR's `mem` falsifies `SimE`; with that lowering the `mem` case of `sim_e` does not close).

Deviations from the text above: atoms encoded with type 0 until M4 gave them blocks; assumptions and invariants are lowered as one conjunction each; the `keys` guard also covers map update, and the sequence guard is `concat s (seq [])`.

Not implemented, still proposed: the pointwise diff against Spock's own IR (M3 exit); the exact count through the IR (`Stab`, leads-to and refinement through the IR are M8, done); bit vectors; retiring `formal/Cert`'s safety parts.

### M8 status: liveness and refinement through the IR

Implemented (`formal/Pipeline/Pipeline/View.lean`, 186 lines; `IR/Live.lean`, 148;
`IR/Refine.lean`, 60; `Live.lean` and `Refine.lean` rewritten over views; `Proofs/IRLive.lean`,
`Proofs/IRLiveNative.lean`, `Proofs/ElabRefineIR.lean`, `Proofs/ElabRefineIRNative.lean`; no
`sorry`, standard axioms plus one `native_decide` axiom per compiled verdict):

- **Statements.** `verifyStabIR_sound : verifyStabIR M P frame fuel cap = true → Safe M ∧ Stab M
  P`, `verifyLeadsIR_sound : … → Safe M ∧ LeadsTo M P Q`, `verifyRefineIR_sound : verifyRefineIR
  M A f frame fuel cap = true → ClosedRefines M A f`: the conclusions of the Typed TLA route.
- **One check, two value types.** A `View X` holds an order on `X` and the initial states,
  successors and per-fairness-action successors as lists. `View.Sound` relates it to a
  transition system through `enc` and a predicate `C`: `cmp` decides equality, `enc` is
  injective on `C`, and each list is sound and complete where it is defined (`sim_a`'s three
  clauses). `View.stab_sound`, `View.leads_sound` and `View.closedRefines` are proved once
  from `stab_rep`, `leadsTo_rep`, `fair_exit` and `refines_rep`. `checkStab`, `checkLeads` and
  `checkRefine` are the instance at `Val` with `enc := id`; the IR's is `R s x := Canon s ∧
  enc s = x`. `enc_inj` gives the state-changing agreement that enabledness and the
  sub-action condition need. `subB_sound` and the `Val`-only copies of the checks are gone.
- **Lowering.** `lowerModel M N fns` also lowers `M.fairness` to `model.fair` entries and each
  expression of `fns` (the predicates, the mapping) to a function (`lowerModel_fair`,
  `lowerModel_fn`; since M9 it is function `fnAt M fns j`, after the recursive functions, and
  no longer `j + 2`). `A` is lowered on its own; the mapping's value is looked up among `A`'s
  IR states.
- **Corpus.** Of the 19 corpus models of `ci/certs.txt` (23 refinements), 14 (17 refinements)
  are proved through the IR from the syntax tree: `increment_locked` (2), `peterson`,
  `lock_hs` (2), `increment_seq` (2), the effect token ring (kernel, with `gate` `fair` and
  `paxos` `one_acceptor`); `ewd840`, `par_reach`, `pcr_product`, `pcr_stages`, `paxos`
  `three_acceptors`, `voting` `three_ballots`, `vote_proof`, `voucher_transaction`, `barriers`
  (`native_decide`, with the other 3 of `ci/certs_sym.txt`). Each compiled theorem is
  `ElabRefinesAgree`: `verifyRefineIR` equals `verifyRefineN` and `ClosedRefines` holds. Token
  ring `Stab` through the IR: 3×3 (kernel), 5×5 and `token_ring.spock` `six` (compiled).
- **Refused by the lowering, until M9.** `tlcmc` `graph_7`, `scheduling_allocator` `refinement`,
  `allocator_implementation` `three_clients`, `write_through_cache` `two_procs` and `live` (6
  refinements). In each, one term (`init`, `next`, a fairness action, or the mapping) has more
  than 3·10^7 nodes as a tree: `elab` unrolls a recursive function or a fold 64 levels deep
  with shared subterms, Typed TLA evaluates only the branch taken, and `lowerE` writes every
  branch. `lowerWithin` counts nodes under a bound (`lowerCap`, 2^20) and refuses;
  `…_tooLarge` stated that, with `verifyRefineN` true, and `voteProof_frame` that
  `vote_proof` needed frames of 1,024 locals. With M9 `elab` emits `letRec`, one IR function
  per recursive function, and those statements are false of what it gives: the five models (6
  refinements) go through with the default frame, and `vote_proof` does with 32 locals. The
  theorems are replaced by `tlcmcReachabilityIR`, `schedulingAllocatorSimpleIR`,
  `allocatorImplementationSchedulingIR`, `writeThroughCacheInternalIR`,
  `writeThroughCacheLiveIR`, `writeThroughCacheLiveEachIR` and `voteProofConsensusIR32`, each
  `ElabRefinesAgree`. So all 19 corpus models (23 refinements) are proved through the IR.
- **Negative tests through the IR.** A wrong mapping (`flipWrongMap_rejected_ir`,
  `incrementLockedWrongMap_rejectedIR`, `paxosIdentity_rejectedIR`); fairness dropped
  (`flipDropped_rejected_ir`, `gateHeld_rejectedIR`, `effectsTokenRingUnfair_rejectedIR`,
  `ewd840Unfair_rejectedIR`, `pcrProductDropped_rejectedIR`) or weakened
  (`flipWeak_rejected_ir`, `gateStarved_rejectedIR`); a spec liveness the model violates; a
  fairness action outside `next` (`phantom_ir`, `ewd840Phantom_rejectedIR`); a token ring
  mutant that never stabilizes.
- **Cost.** The IR route is 1.5 to 3 times the Typed TLA route compiled (`barriers` 35 s
  against 13 s; `SpockIR`'s evaluator is not precompiled). The four new proof files build in
  73 s, 114 s, 199 s and 145 s on 4 shared CPUs; the kernel file peaks near 6 GB.

Not implemented, still proposed: a lowering that shares subterms (let-binding or memoising
`lowerE`; no corpus model needs it since M9); the exact machine-closure test of M9 through
the IR (`verifyRefineIR` shows machine closure by the sub-action condition alone); the checks
on orbit representatives as a `View` instance (they exist beside it, "M7
status"); completeness.

## Real `.spock` files (M5)

### M5 status

Implemented (`formal/Pipeline/Pipeline/Surface`, 1,842 lines; `tools/spock/ast_dump.rs`, 293;
`ci/elabdiff.py`, 286; `Proofs/Elab.lean`, `Proofs/ElabNative.lean`; standard axioms plus one
`native_decide` axiom per compiled verdict, checked by `scripts/axioms.lean`):

- **Exporter and decoder.** `ast_dump` writes `spock_syntax::parse`'s tree as JSON; `Decode.lean`
  reads it into `Surface.File`, a mirror of `spock_syntax::ast`.
- **`elabModel : File → String → Except String Model`** (`elab` is a Lean keyword), structural
  on fuel so that the kernel runs it. `elabFull` also returns the model's
  `eventually(always(p))` properties under `weakly_fair(next)` and the settings it ignored.
- **Verdicts.** `OfElab file model P := ∃ M, elabModel file model = .ok M ∧ P M`, the tree in
  the statement. Kernel: `paxos.spock` `one_acceptor` and `lost_update.spock` `one_proc` safe,
  `two_procs` refuted. `native_decide`: `token_ring.spock` `six` safe and its property `stab`;
  `paxos.spock` `three_acceptors` and `three_ballots`.
- **Pointwise diff** (`Surface/Diff.lean`, `ci/elabdiff.py diff`): per reachable state of
  spock's IR and per sampled typed state, successor sets, errors, every Boolean function of
  the state, and the declared types. 43 of 43 accepted corpus models agree.
- **Mutants** (`ci/elabdiff.py mutants`): of 102 valid one-token source mutants of the three
  specs, 96 killed, 71 of them invisible to count matching; 6 survivors are equivalent for
  the model's constants or in the ignored refinement mapping.
- **Census**: 43 of 255 models accepted (24 with nothing ignored), in 33 of 150 files.
- **CI**: `pipeline.yml` builds the two exporters in the in-tree `spock/`, checks the generated
  trees are current, and runs the census, the diff and the mutants.
- **Refusals** (Dec 11, after the Diffo audit): a model the diff does not compare (census
  refusal, `rejected` by `pipeline diff`, or no IR) is neither agreement nor disagreement, and
  before this it passed silently, so the compared share could shrink without a failure.
  `ci/elab_refused.txt` lists every such corpus model; `elabdiff.py diff --refused` fails on
  an unlisted refusal and on a listed model that is compared now (`ci/refusals.py`). The
  number of compared models is therefore exact, and each change to it is a line of that file.

Deviations from the text above:

- **No resolved tree exists.** `spock_types` lowers the parser's tree to `spock_ir` in one pass.
  The exporter therefore exports the parser's tree, and `elabModel` resolves names and infers
  types itself. Trusted for an M5 verdict: the parser, `ast_dump`, the decoder (and the printing
  of the tree as a Lean term), and `elabModel`. Not trusted: spock's resolver, type checker and
  lowering, which the plan's M5 row lists. In exchange `elabModel` is larger than an
  elaboration of a typed tree would be, and it does not type-check.
- **The diff's other side is the reference evaluator**, `SpockIR.Ctx` on the IR spock lowers the
  file to, not the engine. `ci/walkdiff.py` compares that evaluator with the engine, at the
  pinned `SPOCK_REV`; the M5 diff uses the in-tree `spock/`, whose syntax tree is newer than
  the pin's (interfaces, derived fields, `sum`, sequence comprehensions).
- **The 9 count-surviving invariant mutants** of the hand terms were not kept. Source mutants
  of the `.spock` files stand in for them.
- **Declared types** are an invariant made from the ranges in the state's type, as spock's
  engine checks them (RFD0001); a range inside a `Seq` or a variant is rejected.
- **Atoms** are `atomLit` by index within their type, as in the hand terms; blocks arrive
  with M4.

Still proposed: the census-ordered extensions (M6; the first five rejection reasons are
`step_properties`, `constraints`, sequences, builtins and other files' names, `match` in an
action); elaborated models through `verifyIR` and under symmetry; `Model.consts` in place of
inlined constants; a type check in `elabModel`, or a proof that it agrees with
spock's on accepted files.

## Refinement under fairness (M6a)

### M6a status

Implemented (`formal/Pipeline/Pipeline/{Closure,Fair,Refine,Scc,RefineVerify}.lean`, 1,290 lines;
`Surface/RefineDiff.lean`, 98; `Surface/SeqLayout.lean`, 72; `Surface/Elab.lean`, 1,563;
`Proofs/Refine.lean`, `Proofs/ElabRefine.lean`, `Proofs/ElabRefineNative.lean`; no `sorry`,
standard axioms plus one `native_decide` axiom per compiled verdict):

- **Statement.** `Model.fairness : List Fair`, each an action with a weak or strong flag.
  `Refines M A f`: on every behaviour of `M` that satisfies `M`'s fairness, `f` evaluates at
  every state and the behaviour of its values is a behaviour of `A` (steps or stutters) that
  satisfies `A`'s fairness. `MachineClosed M`: every finite prefix of a behaviour of `M`
  extends to a fair behaviour of `M`. `ClosedRefines M A f := Safe M ∧ MachineClosed M ∧
  Refines M A f`.
  These are about a model without constraints. For one with constraints,
  `ConstrainedRefines M A f := SafeC M ∧ MachineClosedC M ∧ RefinesC M A f`
  (`Constrained.lean`, F0017) is the same statement of the constrained system, with a fairness
  action enabled where it has a step into the model; it equals `ClosedRefines` on a plain
  model (`constrainedRefines_iff_closedRefines`), and only a certificate (`ProofCert.lean`)
  concludes it: no checker or `elabRefine` route does.
- **Proved once.** `fair_exit` (`Fair.lean`) is the liveness argument on the `Rep` pattern;
  `stab_rep` and `leadsTo_rep` are its case of one weak condition. `refines_rep` gives
  refinement from a simulation and one `ExitRep` per fairness condition of `A`.
  `checkRefine_sound : checkRefine M A f t h = true → ClosedRefines M A f` for any tree and
  any hints. `verifyRefineK` and `verifyRefineN` search and compute the hints in the term.
- **Machine closure** (`Closure.lean`, generic in the state type). `SubAction N fair P`: at
  every state of `P`, each fairness action that is enabled has a non-stuttering step that is
  a step of `N`. `fair_from`: under it, from every state of `P` (closed under `N`) there is a
  behaviour of `N` that satisfies every condition, weak or strong; the scheduler keeps the
  conditions in a queue, takes the first enabled one and moves it to the back. `fair_extends`
  extends a prefix. `machineClosed_of_subAction` is the instance for a `Model`, with `P` the
  reachable states. `checkRefine` checks the condition at every state of the tree (`subB`), so
  the verdict carries it per model: `ClosedRefines.nonvacuous` gives a fair behaviour of `M`
  and its image, a fair behaviour of `A`; `fairBehavior_through` gives one through every
  reachable state. `refines_of_no_fairBehavior` and `phantomStuck_vacuous` show what the
  condition excludes: a model with no fair behaviour refines everything.
- **Strong fairness.** A rank per state that is a list of naturals; its prefixes are classes,
  each tagged in the rank itself with a fairness condition of `M` or `dead`. A step never
  raises the rank below an equal prefix; a step of a class's action leaves the class; the
  innermost class is `dead` (and the state need not recur) or tagged with an enabled
  condition; every outer class is tagged with a strong condition disabled at the state. The
  ranks come from nested strongly connected components (`Scc.lean`, untrusted). The README
  states it in full.
- **From `.spock` files.** `elabRefine` reads `refines` and `fairness`, with the trees of the
  files the model uses. `ElabRefines file deps model k` has all trees in the statement.
  Added for the corpus: sequences, recursive functions, patterns, comprehensions with
  several binders, `flatten`, `sum`, methods of a used file's struct, effect handlers
  (README, "Added for the refinements of `ci/certs.txt`").
- **Corpus** (`ci/refines_expected.txt`, checked by `ci/elabdiff.py refines` in `pipeline.yml`).
  Every line is proved as `ElabRefines`, so with safety and machine closure:

| `ci/certs.txt` line | States | Fairness conditions of the model | Theorem, checked by |
|---|---|---|---|
| `increment_locked` `two_threads` (two entries) | 9 | 0 | `incrementLockedAbstract`, `incrementLockedRacy`, kernel |
| `peterson` `two_procs` | 42 | 0 | `petersonLock`, kernel |
| `lock_hs` `two_procs` (two entries) | 28 | 0 | `lockHsLock`, `lockHsPeterson`, kernel |
| `ewd840` `ring_of_3` | 302 | 1 | `ewd840Sync`, `native_decide` |
| `par_reach` `mc` | 393 | 2 | `parReachReachable`, `native_decide` |
| `pcr_product` `five` | 305 | 4 | `pcrProductStages`, `native_decide` |
| `pcr_stages` `five` | 83 | 4 | `pcrStagesClean`, `native_decide` |
| `tlcmc` `graph_7` | 2,590 | 1 | `tlcmcReachability`, `native_decide` |
| `paxos` `three_acceptors` | 3,921 | 0 | `paxosThreeAcceptorsVoting`, `native_decide` |
| `voting` `three_ballots` | 6,752 | 0 | `votingThreeBallotsConsensus`, `native_decide` |
| `vote_proof` `three_acceptors` | 6,962 | 0 | `voteProofConsensus`, `native_decide` |
| `voucher_transaction` `issue` | 4,199 | 0 | `voucherIssueLifeCycle`, `native_decide` |
| `write_through_cache` `two_procs` | 5,196 | 0 | `writeThroughCacheInternal`, `native_decide` |
| `allocator_implementation` `three_clients` | 17,701 | 43 | `allocatorImplementationScheduling`, `native_decide` |
| `write_through_cache` `live` (two entries) | 5,196 | 5, of which 2 strong | `writeThroughCacheLive`, `writeThroughCacheLiveEach`, `native_decide` |
| `scheduling_allocator` `refinement` | 1,690 | 7 | `schedulingAllocatorSimple`, `native_decide` |
| `barriers` `six` | 29,279 | 0 | `barriersSixBarrier`, `native_decide` |
| `examples/effects/token_ring` `live` | 6 | 1 | `effectsTokenRingLive`, kernel |
| `increment_seq` `seq_threads` (two entries) | 9 | 0 | `incrementSeqAbstract`, `incrementSeqRacy`, kernel |
| `ci/fair/gate` `fair` (not corpus) | 12 | 6, weak and strong | `gateFair`, kernel |

  19 of the 19 models. The 4 of `ci/certs_sym.txt` (`voting` `three_acceptors` 599 states,
  `paxos` `one_acceptor` 25, `german_control` 1,461 and `german_data` 3,390 `two_nodes`) are
  proved on the full state space here, and on representatives in M7 ("M7 status").
- **Strong fairness on the corpus.** `write_through_cache` `live` is proved with its two
  strongly fair actions. They are needed: with both made weak, or with any condition
  dropped, the check fails (`writeThroughCacheWeak_rejected`,
  `writeThroughCacheDropped_rejected`).
- **Diff.** `pipeline refdiff` compares `elabRefine`'s mapping, abstract model and both sides'
  fairness actions with the IR's refinement entry: 29 of 29 agree (39,479 comparisons).
  `pipeline diff` compares `next`, the invariants and the initial states of every accepted
  model, now with the trees of the files it uses: 129 of 129.
- **Negative tests.** Wrong mapping, dropped or weakened fairness, a spec liveness the model
  violates, and a fairness action outside `next` (`phantom` `stuck`, `ewd840Phantom_rejected`)
  are rejected, each with the safety half or the unmutated check passing. `gate` `starved`
  and `held` (`ci/certs_refused.txt`) are not shown. Sequence mutants (`.tail()` dropped,
  `0..` to `1..`, and the earlier operators, on `write_through_cache`,
  `scheduling_allocator` and `increment_seq`): 75 valid, 71 killed, the 4 survivors
  equivalent or in a temporal property.

Deviations from the text above:

- **Not through the IR** in M6a: the check ran on Typed TLA values only. M8 adds the IR
  instance ("M8 status"); on orbit representatives the check is M7's, beside `View` and not
  an instance of it ("M7 status").
- **Sequences were a layout, not Typed TLA's**, until M9 ("M9 status").
- **The sub-action condition is sufficient, not necessary.** M9 adds the exact test behind it.
- **Recursion was unrolled** 64 levels until M9.
- **Nothing is deleted**; see the next section.

Still proposed: completeness. (Refinement on orbit representatives is M7's, through the IR
M8's, and the exact machine-closure test M9's.)

## Sequences, recursion, checked integers, exact machine closure (M9)

### M9 status

Implemented, in this order. No `sorry`, no new axiom; `formal/Composed` builds unchanged.

1. **Sequence literals.** Typed TLA gains `seqSingle e` and `seqSlice s lo hi`, with `eval`,
   typing rules, `type_soundness`, `sem`/`wd`/`wd_adequacy`, the lowering (`seq [x]`, the
   builtin `slice`) and `sim_e`. `elab` uses Typed TLA's sequences (`Surface/SeqOps.lean`
   replaces `SeqLayout.lean`). Census and diff numbers are unchanged.
2. **Recursion.** Typed TLA gains `letRec f x body e` and `call f arg`. `eval` is not changed:
   it treats a call as an error, and every earlier theorem about it stands. A second
   structural evaluator, `evalM (m : Cfg) (δ : FnEnv)`, binds `f` to `body` unfolded
   `m.fuel` times from the function that errs, with `evalM_default : evalM {} .empty ρ e =
   eval ρ e`. This is a separate layer, not fuel threaded through `eval`: threading it would
   restate `type_soundness`, `wd_adequacy` and `formal/Composed` for a parameter they do not
   use. The Pipeline's statements (`Safe`, `Stab`, `LeadsTo`, `Refines`, `Lowers`) are in terms
   of `M.ev`/`M.evA`, which are `evalM`/`evalActionM` at `Model.cfg`; `safe_default` gives the
   old statements at the default mode. The lowering emits one IR function per `letRec` and an
   IR call per `call`; `sim_letRec` relates an IR call at call budget `k` to depth `k`, so
   `lowerModel` requires `SpockIR.maxDepth ≤ M.cfg.fuel`. `elab` emits `letRec`, with no
   unrolling; `ElabRefine.parReachReachable` and `ElabRefine.voteProofConsensus` are re-proved
   that way.
3. **Checked i64.** `Cfg.ints` is `math` or `checked64`; `checked64` applies the range check
   to integer literals and to the results of `+ - * / %`. `evalM_default` is the statement
   that `math` at depth 0 is today's `eval`. `sim_int`: under `checked64`, integer
   expressions agree with the IR in both directions (the same integer, or an error on both
   sides, the IR's an `undefined` error and not a limit). `elab` uses `checked64`, so every
   `Elab…` theorem is now about checked integers. `ci/overflow/overflow.spock` `doubling`:
   spock reports `integer overflow`; `overflowDoubling` proves the elaborated model unsafe.
4. **Exact machine closure.** `closedB` is `Cert`'s `LGraph.mcB` on the graph of the model's
   states; `closedB_sound` gives `MachineClosed M`. `checkRefine` runs it where the
   sub-action condition fails. `ElabRefine.phantomAvoids` is proved; `stuck` is still rejected.

Deviations and limits:

- **Two evaluators.** `eval` and `evalM` are separate definitions tied by `evalM_default`;
  `type_soundness` and `wd_adequacy` are about `eval`, and say nothing of `letRec`, `call`
  or `checked64`.
- **`sim_int` covers integer expressions only.** For the other constructors the simulation
  is one-directional as before (an IR answer is a Typed TLA answer). No theorem turns an IR
  error into `¬ Safe M`; `overflowDoubling` is a refutation on the Typed TLA side (`refuteB`).
- **`%` at `i64::MIN % -1`.** The Lean IR mirror answers 0 and `checked64` follows it; F0019
  records that the engine reports an overflow. Not resolved here.
- **Depth is per `letRec`**, counted from each outermost call, as the IR counts call depth.
  spock reports a call deeper than `maxDepth` as a limit; under `elab` it is an error of the
  model, which a verdict excludes.
- **The symmetry route rejects recursion** (`lowerSym` lowers with an empty table); so do
  M7's `lowerVal` and `lowerAct`.
- **The exact test runs on Typed TLA values only.** `View.refineOK` takes a flag for the
  sub-action condition; `checkRefine` runs it with the flag and, where that fails, without it
  and with `closedB`. `verifyRefineIR` (M8) and `verifyRefineSym` (M7) keep the sub-action
  condition.
- **Completeness is proved for machine closure only** (step 5, partly).
  `closedB_iff : closedB M S ix = true ↔ MachineClosed M` when `S` lists exactly the reachable
  states and `ix` is its index (`IndexOf`). Neither "every listed state is reachable" nor
  `IndexOf` is proved of the search's list and of `hints`' index, so they are not discharged
  for `verifyRefineK`/`verifyRefineN`.

Not done (rest of step 5): completeness of `checkStab` and of the refinement part of
`checkRefine` (the rank hints of `Scc.lean` are computed, not proved to exist whenever the
property holds).

## Liveness violations (M13)

### M13 status

Implemented (`formal/Pipeline/Pipeline/{Lasso,LiveRefute,FindLasso}.lean`, 679 lines;
`Proofs/Lasso.lean`, `Proofs/LassoNative.lean`, `Proofs/ElabLasso.lean`,
`Proofs/ElabLassoNative.lean`; `ci/live/token_ring_bump.spock`; no `sorry`, standard axioms
plus one `native_decide` axiom per compiled verdict):

- **Witness.** `Lasso S`: a stem and a non-empty cycle of states. `Lasso.run` is the
  behaviour that walks the stem and then the cycle for ever. A cycle of one state stutters.
- **Fairness on a run.** `Lasso.holds_iff : a.Holds l.run ↔ a.OnCycle l.cycEdges`, for weak
  and strong fairness, from `Lasso.infOften_iff` and `Lasso.evAlways_iff`;
  `Lasso.fairBehavior_iff` for `FairBehavior`. These are equivalences, on any state type.
- **Checks.** `fairLassoB_iff : fairLassoB M l = true ↔ M.FairBehavior l.run`, decided on
  `evA`. `refuteStab_sound`, `refuteLeads_sound` and `refuteRefine_sound` give `¬ Stab`,
  `¬ LeadsTo` and `¬ Refines`; the `…_run` theorems state the behaviour and what fails on it.
- **Search.** `FindLasso.find`, untrusted and structural, on the state graph of the
  refinement hints (`View.stateGraph`, `graphOf`, `obGraph`, which `View.hints` and `ranksOf` read too): reachable
  states, a fair strongly connected set by `Scc.level`, a closed walk, a stem.
  `refuteStabK`/`N`, `refuteLeadsK`/`N`, `refuteRefineK`/`N` and their `…_sound`.
- **Theorems.** `¬ Stab` for the `create_token` mutant (`tokenRingMutant_notStab`, kernel) and
  for `ci/live/token_ring_bump.spock` `bumped` through `elabFull`
  (`ElabLasso.tokenRingBumped_notStab`, kernel; spock reports the same property violated).
  `¬ LeadsTo` on the token ring. `¬ Refines` for the flip model's three mutants (kernel),
  `ci/fair/gate.spock` `starved` and `held` through `elabRefine` (kernel), and `ewd840`,
  `pcr_product`, `write_through_cache` and `paxos` with a fairness dropped, weakened or added
  to the spec (`native_decide`).

Deviations from the plan:

- **`FairCycle.lean` is cited, not used.** Its `fairCycleWitness_sound` proves that a fair
  accepting run exists and hides the run. `¬ Refines` is about the image of the run, and needs
  fairness to fail on it, so `Lasso.lean` proves the cycle conditions as equivalences on an
  explicit run. The conditions are the same (`CycleSatisfiesFairness`, `FairStutterState`).
- **`refuteStab` and `refuteLeads` ask for more than `Stab` assumes**: the model's fairness
  conditions as well as `WF(next)`. For the models `elabFull` gives a `◇□` property for, the
  fairness is `[weakly_fair(next)]` and the two coincide.

Not implemented: lassos through the IR route or on orbit representatives; completeness of
the checks or of the search; a `¬ LeadsTo` on a `.spock` file (`elabFull` gives only
`eventually(always(p))`).

## Effects (M11)

### M11 status

Implemented (`formal/Pipeline/Pipeline/{FreeVars,Fx,FxLink,FxModel,FxCommit,FxVerify}.lean`,
1,966 lines; `Surface/Elab.lean` `elabFx`, `Surface/Verify.lean`, `Surface/Diff.lean`;
`Proofs/ElabFx.lean`; no `sorry`, Lean's three axioms, every verdict in the kernel). Scope:
models whose state has one field of a bound interface, on today's explicit handle code. The
ambient shorthand (decided, not in the tree) desugars to this code, so it adds no case here.

- **Before.** `elabModel` already accepted all 6 models of `spock/examples/effects` (and 15
  of the 17 models of `spock/bench/effects` that bind an interface), by inlining the handler
  at each call: an operation was
  a call of the handler's action, the handler's state a field's value. A verdict about such a
  model says nothing about another handler. The census of `elabModel` is unchanged by M11:
  149 files, 261 models, 122 accepted, before and after.
- **Effect form.** `elabFx file model : FxModel` keeps each operation: the workload's
  `init`, `next` and fairness are `FAct`s (Typed TLA actions plus `op "Iface.op" arg x k`),
  the handler is `FxModel.ops` (per operation a Typed TLA action over the handler's state and
  the argument, returning the pair of next state and result), and the workload's state holds
  a placeholder in the interface's field. Both forms come from one elaboration
  (`elabParts`), which differs at an operation only. `elabFx` accepts the 4 models of
  `examples/effects/token_ring.spock` and rejects the 2 of `keyed_log.spock` (a field
  `Map<K, Log>`: one handler per key). Of `bench/effects`' 17 it accepts 14 (run by hand,
  not in CI: `fxcheck` shows 9 safe, at 6 to 4,199 states, and 5 are over 10^6 states or 120 s;
  `fxdiff` finds no mismatch on any of the 14); it rejects `huang` and `lamport_mutex` (`constraints`, as `elabModel`
  does) and `echo`, whose `type_ok` reads the handler's state.
- **Two readings of an effect model, and the theorem that they agree.**
  `FxModel.subst : Model` substitutes the handler (`FAct.inline`): its state is the pair of
  the workload's state and the handler's. `FAct.den` reads the workload as a program of
  `formal/Composed` (`Prog FxOp Val Unit Unit`) with its operations uninterpreted, and
  `hdOf F.cfg F.ops` reads the model's handler as a `Composed.Handler`. `inline_sim`: for a
  well-formed model (`FxModel.wfB`, decided: the handler's actions read only their state and
  argument, and the workload's names avoid the substitution's), the Typed TLA evaluation of
  the substituted action and the runs of `Prog.handle (hdOf F.cfg F.ops)` of the workload have the
  same successors and the same errors. Hence `behavior_iff`: the behaviours of `F.subst`
  are exactly the behaviours of the `Composed.EModel` bound to the model's own handler.
  This is conservativity for these models, proved once.
- **Verdicts.** `FxSafe F := F.wfB ∧ Safe F.subst ∧ F.Committed` and `FxRefines F A f :=
  F.wfB ∧ ClosedRefines F.subst A (fxMap f) ∧ F.Committed`; on files, `ElabSafeFx file model`
  and `ElabRefinesFx file deps model k`. `verifyFxK`, `verifyFxN`, `verifyFxRefineK/N` decide
  them, with the existing search and checks on `F.subst`.
- **The link.** `F.Conforms R h t₀ := Prog.HSim R h (hdOf F.cfg F.ops) ∧ R t₀ pre`: the model's
  handler simulates `h` on good outcomes, through a relation `R` of handler states, over any
  state type. `FxSafe.transfers`: if `FxSafe F` and `F.Conforms R h t₀`, every invariant of
  the workload holds at every state of every behaviour of the model bound to `h`
  (`F.Behavior h t₀`, defined by `Composed.EModel.step`, with no reference to `F.ops`).
  `FxRefines.transfers`: every finite prefix of such a behaviour maps to a prefix of a fair
  behaviour of the spec. Both go through `Composed.EModel.step_sim`
  (`formal/Composed/Composed/EffectSubst.lean`), the step lemma under `behaviour_subst`.
  `errFree_subst`: under `Prog.ESimW` as well, no step fails. `FxSafe.nonvacuous`: the
  model's own handler conforms and has a behaviour. `notConformsB_sound` is the link read
  backwards: a replayed trace of the workload over another handler to a false invariant
  shows that handler conforms under no relation.
- **Commit rule.** `Strands h A ρ w`: a run of `A` under `h` from `w` performs an operation
  and then has no run to finish. `F.Committed`: at no reachable state of `F.subst` does `next`
  strand under the model's handler. `FAct.strands` decides it per state (`strands_iff`), and
  `verifyFx*` requires it at every reachable state. It is semantic and per handler: spock's
  rule (`require` after an operation is refused) is syntactic and independent of the
  handler. `ring_strict.spock`, which spock refuses, is `FxSafe` over `Bag` and stranded over
  `Lossy`.
- **Theorems** (`Proofs/ElabFx.lean`, kernel): `ElabSafeFx` for `token_ring.spock` `bag`,
  `fifo`, `lossy` and `live`; `ElabRefinesFx` for `live` against `ring_spec::main` with
  `weakly_fair(deliver)`; `tokenRingBag_transfers`. 6 states each.
- **Negatives** (`ci/effects`). `Dup` (`recv` keeps the message): `dupUnsafe : ¬ Safe` of the
  substituted model, and `dupNotConforming`: `Dup` conforms to `Bag` under no relation.
  `dup_refines`: not verified. `Sink` (`send` drops the message and says Delivered): safe,
  the refinement holds against the spec without its fairness and is not verified with it.
  `strictLossyStrands : Safe F.subst ∧ ¬ F.Committed`.
- **Diff.** `ci/elabdiff.py effects` runs `pipeline fxdiff` and `fxrefdiff` on every model
  of `ci/effects_expected.txt`: the effect form with its handler substituted against spock's
  IR of the same model, at reachable states and typed samples. Token ring: 621 comparisons
  per model, 0 mismatched; `live`'s refinement 27. A model's effect form against another
  handler's IR mismatches (run by hand).

What the link does not say:

- **It is to `formal/Composed`, not through `formal/Discipline`.** `Discipline` proves its
  theorems for `EModel.ofIR`, its own translation of an IR with `WT` and `SCommitted`
  hypotheses. `elabFx`'s output is not shown to be that translation of spock's IR; the diff
  tests it against spock's IR with the handler inlined. `Pipeline` does not import
  `Discipline`.
- **Liveness does not transfer.** `refines_subst_fair` gives the whole refinement under
  another handler only from a fair behaviour of the substituted model with the same workload
  states; that one exists when the handler's behaviour is fair is `Composed`'s `fair_subst`
  with `Reflects`, not connected here. Deadlock freedom and `Committed` do not transfer
  either: both can fail under a conforming handler that offers fewer outcomes.
- **`HSim` is about good outcomes.** A handler that always fails conforms. Freedom from
  errors needs `ESimW` in addition.
- **`Committed` is not `Prog.Committed`.** `Composed`'s driver theorem (`driver_commit`) asks
  a syntactic condition for every handler; `F.Committed` is about the model's handler at
  reachable states.
- **Invariants and mappings read the workload's state.** The handler's declared types are an
  invariant of `F.subst` (`hinvs`) and do not transfer. A function of the workload that reads
  the handler's state is rejected.
- **No conformance is proved between corpus handlers** (`Fifo` or `Lossy` to `Bag`); each
  model is verified with its own.
- **With M9 and M10.** The effect form has a mode (`FxModel.cfg`), which `F.subst` keeps and
  `elabFx` sets to `elabCfg`; `FAct.den`, `hdOf`, `Strands` and the link theorems take it, so
  each statement is under the mode of the model it is about (`eval_congr` and
  `evalAction_congr` are about `evalM` and `evalActionM`). `elabFx` rejects a model with a
  constraint, a step property or a terminal predicate, and a model without states;
  `ElabRefinesFx` also states that the spec has none (`Model.plain`).

Still proposed: a field of handlers per key (`keyed_log`); two interfaces in one state; the
link through `Discipline`'s IR; fairness transfer; a refuter for refinements.

## Certificate retirement

| Item | Fate | When |
|---|---|---|
| `Pipeline/Emit.lean`, `scripts/gen.lean`, `Proofs/TokenRingStates33.lean`, `Proofs/TokenRingTree44.lean`, `Proofs/PaxosTreeOne.lean`, CI step "the emitted state trees are what the search finds" | deleted; proofs become `verify M = true` | M1 |
| `pipeline.yml` axiom gate | allow-list by theorem name for `native_decide` axioms | M1 |
| Symmetry certificates (PR 25): `Cert/Sym.lean` (1,149 lines), `Cert/SpockSym.lean` (241), `Cert/SpockSymFair.lean` (717), `Cert/Kernel/SymRing.lean`, `ci/certs_sym.txt`, `ci/cert_sym_mutants.py`, the version 4 emission in `spock_engine` (`cert.rs`, `search.rs`) | deleted (M12). Safety under a symmetry is `verifyIRSym` (M4); the 4 refinements of `ci/certs_sym.txt` are `ElabRefinesSym` on spock's counts of representatives (M7); the mutants' counterparts are the negative tests (`hintOutside_rejected`, `constNotFixed_rejected`, `namedRank_rejected`, `germanDataIdentity_rejected`). `spock check --certificate` now refuses a model with a symmetry, as it did before F0015. F0015 stays as the record of the design | M12 |
| `formal/Cert` safety parts, `certificates.yml` safety jobs | superseded by `verify`/`verifyIR` | M3 |
| `formal/Cert`'s check of spock's certificates (`certify`, `certifyIR_sound` and the rest of `Cert/Spock.lean` after `World`; `SubAction`, `FairShape`, `ChunkLocal`, `Bin`; the kernel-checked files `Cert/Kernel/*` and `KernelBig`), `spockcert`, `certificates.yml`, `kernel-big.yml`, `ci/certs.txt`, `ci/certs_refused.txt`, `ci/certs.sh`, `ci/kernel_certs.sh`, the mutant scripts | deleted (M12, "M12 status"). Every line of `ci/certs.txt` is proved as `ElabRefines`, with machine closure, and listed in `ci/refines_expected.txt`. Kept: `Cert/Spock.lean`'s `World` (the IR's reading of a refinement, which `IR/Check.lean`, `Surface/RefineDiff.lean` and `spockwalk` use), the generic theory (`ProgressLex`, `ObsFair`, `Live`, `NodeCert`, `Closure`), which `tlccert` (F0016) is an instance of, and `spock check --certificate` without symmetry, which F0016's Spock/TLC differential reads | M12 |

### M12 status

Done, on the owner's decision ("Retire the per model certificates"). A verdict on a model is
a theorem of `formal/Pipeline` about the model's elaborated meaning; no Lean program checks a
certificate that spock wrote for a model. About 41,200 lines are deleted, 36,411 of them
generated kernel files.

Deleted:

- **The checker of spock's certificates** (`formal/Cert`, about 40,000 lines): `spockcert`
  (`Main.lean`); `Cert/Spock.lean` after `World` (`File`, `certify`, `certify_sound`,
  `certifyIR_sound`, the chunk and part theorems: 1,028 lines to 276); `SubAction`,
  `FairShape`, `ChunkLocal`, `Bin`; the kernel-checked certificates `Cert/Kernel/*` (11
  files) and `KernelBig` (`ewd840`, 25,046 lines).
- **Symmetry certificates** (F0015): `Cert/Sym.lean`, `Cert/SpockSym.lean`,
  `Cert/SpockSymFair.lean`, and in `spock_engine` the version 4 emission (`SymRaw`,
  `quotient`, `Symmetry::images`, `Renamer::rename`).
- **The binary layout** of a certificate (`Certificate::write_binary`, `Cert/Bin.lean`).
- **CI**: `certificates.yml`, `kernel-big.yml`, `ci/certs.sh`, `ci/kernel_certs.sh`,
  `ci/kernel_big_paths.py`, `ci/cert_lib.sh`, `ci/cert_mutants.py`, `ci/cert_sym_mutants.py`,
  `ci/bin_mutants.py`, `ci/vacuous/avoids10.spock`, and the lists `ci/certs.txt`,
  `ci/certs_sym.txt`, `ci/certs_refused.txt`. Earlier sections of this plan name the three
  lists: their lines are the sections of `ci/refines_expected.txt`, the one list
  `pipeline.yml` reads (`ci/elabdiff.py refines`).

Kept, and why:

- **`Cert/Spock.lean`'s `World`**: what the IR determines about a refinement (the mapping,
  the spec's actions, the fairness instances and their enabledness), by the Lean IR
  evaluator. `Pipeline/IR/Check.lean` and `Surface/RefineDiff.lean` use it, and `spockwalk`
  writes it for the walk diff (`spockir.yml`), which still tests the engine against it. The
  file no longer imports the certificate theory.
- **The generic certificate theory** (`Sim`, `ObsFair`, `ProgressLex`, `Live`, `NodeCert`,
  `LiveComplete`, `Closure`, `Explicit*` and the others `Cert.lean` imports): `tlccert`
  (F0016, TLC's refinements) is an instance of it, and `Pipeline/MachineClosure.lean` uses
  `ClosureTest`. `allIdx_of_get`, which `ExplicitComplete` took from `Sym.lean`, is in
  `NodeCert.lean`. `tlc-certificates.yml` builds the package and gates its axioms, as
  `certificates.yml` did.
- **`spock check --certificate`, version 3, JSON** (`spock_engine/src/cert.rs`, the ranker
  included) and `spockworld` with its loader (`Cert/SpockLoad.lean`, 156 lines to 48):
  F0016's Spock/TLC differential (`tlc/differential.sh`) reads the file. `spockworld` checks
  that its graph is the Lean evaluator's and writes it as an explicit World, and
  `tlc/transport.py` carries spock's ranking to TLC's World, where `tlccert` checks it. So
  spock still writes the file, and nothing checks it as a certificate of the spock model.
  Deleting the emitter too needs `spockworld` to enumerate the graph itself and the
  differential to drop the transported ranking: the owner's decision.
- **`certificates.yml`'s other two jobs**, which were not about certificates: the Rust tests
  and F0017's `spock prove` gate (`ci/proof_certs.sh`) are `spock.yml`.

What the certificates had and the proofs have not:

- A certificate was about spock's IR as the engine emitted it. `ElabRefines` is about
  `elabRefine` of the syntax tree, a definition tested against the IR pointwise
  (`ci/elabdiff.py refines`).
- Nine refinements were kernel-checked on the IR term. Eight have kernel proofs in the
  pipeline (`Proofs/ElabRefine.lean`, `Proofs/ElabFx.lean`; `avoids10` was a fixture of a
  certificate form, and `phantom` `avoids` is its model). `ewd840` (302 states) has only
  `native_decide` (`Proofs/ElabRefineNative.lean`): `elabRefinesK` on it passed 13 GB within
  a minute and was stopped. Its verdict now trusts the compiler as well as the kernel.
- `braf` under its symmetry had a certificate (outside CI, 644 s) and is not among
  the pipeline's theorems.

Checked for this change, locally: `lake build` of `formal/SpockIR`, `formal/Cert` (with the
axiom gate) and `formal/Pipeline` with `Proofs.Big`, `scripts/axioms.lean` and
`scripts/counts.lean`; `ci/elabdiff.py refines` on `ci/refines_expected.txt` and `gen
--check`; the walk diff and its seeded bugs with `spockwalk`; `cargo test` of `spock_ir`,
`spock_types`, `spock_engine` and `spock-cli`; `spockworld` on certificates of `peterson`,
`ewd840` and `write_through_cache` `live`, and `tlccert` on the last one's World. Not run:
the workflows themselves, and the TLC side of the differential (it needs TLC and
`tlaplus/Examples`).

## What exists (measured)

| Model | Distinct (Lean = spock) | Generated (Lean = spock) | Lean verdict |
|---|---|---|---|
| Token ring 3×3 | 27 | 72 | kernel, literal tree 2 s; in-term structural search 3 s |
| Token ring 4×4 | 256 | 896 | kernel, 17 s (literal), 29 s (in-term, rebalanced) |
| Token ring 5×5 | 3,125 | 13,750 | `native_decide` 4.7 s (with 3×3, 4×4); kernel out of 13.7 GB |
| Paxos `one_acceptor` | 25 | 82 | kernel 5 s |
| Paxos `three_acceptors` | 3,921 | 23,467 | `native_decide` 16 s |
| Paxos `three_ballots` | 185,369 | 1,350,916 (spock) | `native_decide` 22.6 min (interpreted; `precompileModules` next) |

Kernel/compiler rule: the kernel is used up to 256 states measured, and every verdict reports its route. Count matching validates the actions only, partly: 9 of 13 invariant mutants and 1 of 3 action mutants survive it. The pointwise diff (M3 exit) replaces it for the hand terms.

Measured change cost: `mapOf` took 96 added lines and 0 edits in 4 minutes. It lives in `/tmp/exp` today; M1 commits it to the branch.

## Trust

| Stage | Trusted besides kernel (and compiler for `native_decide`) |
|---|---|
| M1–M4 | hand Typed TLA terms, which count matching does not cover for invariants; Typed TLA's unbounded integers stand for i64 |
| after M3 | hand terms validated by the pointwise diff against Spock's IR (successor sets per state; invariant truth on reachable and sampled typed states) |
| M5 | proposed: the parser, resolver, resolved-AST export, Lean decoder; `elab` as the definition of Spock's meaning, tested by the pointwise diff. Implemented: the parser, the syntax-tree export, the Lean decoder, and `elabModel` (which resolves names itself); the resolver is not trusted ("M5 status") |
| M11 | as M5, with `elabFx` as the definition of a model's effect form, tested by the same diff with its handler substituted. The link's theorems add no trust; `formal/Composed`'s handler semantics is the definition of binding another handler |

| spock setting | Lean statement |
|---|---|
| invariants | `Holds` (a superset is reported as such) |
| errors | `Safe`'s error conjuncts; `replay_error` |
| deadlock (default on) | `Safe`'s deadlock conjunct; `replay_deadlock` |
| assumptions | `Safe`'s first conjunct |
| declared types | an explicit `type_ok` invariant from `elab` (M5) |
| `weakly_fair(next)` with `◇□` or `~>` | `Stab`, leads-to (19 of the corpus's 78 `fairness =` lines are exactly `[weakly_fair(State::next)]`) |
| per-action `weakly_fair` and `strongly_fair`, `refines` | `Refines` (M6a), where `elabRefine` accepts the model. A model it rejects has no verified verdict: spock's answer for it is checked by no theorem (the certificate route is deleted, M12). Properties under per-action fairness: M6 |
| symmetry | `verifyIRSym`; `verifyStabSym`, `verifyLeadsSym`, `verifyRefineSym`, `refuteSymB` (M7) |
| evaluation error under symmetry | a theorem when the un-renamed trace errs under `eval`; otherwise inconclusive, rerun without symmetry |
| `terminal` | not covered; `elab` rejects it (no corpus spec sets it) |
| i64, `limit`, `unsupported` | not modelled; IR errors are inconclusive |

## Cost of later changes

| Change | Proof diff |
|---|---|
| Rust lowering, engine, JIT, search | none |
| IR op added | none, unless it short-circuits: then an exhaustive-mode case in `evalF` and `sim_e` |
| IR op's meaning changed | 1–3 `sim_*` lemmas, 20–80 lines |
| Surface sugar in `elab` | none; one trusted clause, covered by the pointwise diff |
| Typed TLA expression with an analogue | ~100 lines (measured) + a `sim_*` case + an `evalX`/`evalX_equi` case + a `symOK` clause: ~200 lines |
| Typed TLA expression without an analogue | 250–400 lines |
| Order-observing construct (`choose`, `min`) | as above, and excluded from symmetric models by `symOK` |
| Typed TLA action constructor | `evA`, `evAM`, `sim_a`, `Composed.denote`: ~200 lines |
| Recursion (fuel in `eval`) | 600–1,000 lines: every `eval` theorem, `evalX` and its two theorems; one-time |
| Value order or representation | non-local: `Order.lean`, `cmp_enc`, `Canon`, `evalX_equi` |
| `Safe` or a new model setting | `Safe`, `rep_sound`, one instance obligation each: ~50–100 lines |
| `Scope`/`EnvRel`/`Sem` shape | non-local within M3's proof |
| Resolver output, `elab` layout | churn in trusted code and the diff's state map |
| Toolchain upgrade | proof repair, usually small |

## Milestones

| | Work | Days | Accept (and negative test) | Kill or redirect if |
|---|---|---|---|---|
| M0 | checker, soundness, two models, kernel theorems | done | — | — |
| M1 | `Rep`/`rep_sound`; `Safe` with deadlock and assumptions; `verify` with in-term search; replay verdicts with `findViolation`; exact count; retire the emitted trees; axiom allow-list; `mapOf` committed | 2–4 | `three_ballots` by `native_decide`; `increment_racy` (hand term) gives `replay_refutes`; empty init and a duplicated state are rejected | `native_decide` on `three_ballots` over 30 min after `precompileModules`: profile `eval` (not a fallback to the IR, whose speed is unmeasured) |
| M2 | `checkStab`, `checkLeads`, their soundness; token ring `Stab` | done (status under "Verdicts and their statements") | token ring 3×3 `Stab` in the kernel; a `create_token` mutant that never stabilizes is rejected | the SCC rank does not reduce in the kernel: compute it in the term, check only |
| M3 | lowering proved once; `verifyIR` instance; pointwise diff of both hand terms against Spock's IR at exit | 8–14 | `sim_e` for every lowered constructor; `verifyIR` agrees with `verify` on all models; a lowering of `mem` to `memOf` breaks a proof; a model whose Typed TLA run errs is rejected by `verifyIR` | quantifier and comprehension lemmas open after 7 days: ship the proved subset, keep Typed TLA as the verdict route; M4 is unaffected |
| M4 | `evalM` mode, `evalX_equi`, `symOK`, atom blocks, `Model.consts`, `Perm B` as words, sorted-list extensionality, `verifySym` instance; IR exhaustive mode and `verifyIRSym` (after M3) | done by the IR route alone (status under "Symmetry") | a symmetric Paxos model on representatives; the review's two-atom counterexample is rejected; a non-block hint is rejected | `evalX_equi` over 7 days: restrict `symOK` to the corpus's symmetric models' constructs |
| M5 | resolved-AST exporter, decoder, `elab`, census, pointwise diff on the corpus | 7–12; done, on the parser's tree ("M5 status") | token ring and Paxos `elab` pass the diff; the 9 surviving invariant mutants are killed | over 12 days for these two models |
| M6a | refinement with weak and strong fairness on `Rep`; retire `formal/Cert` | 8–12; done: 19 of 19 corpus models with machine closure; nothing deleted ("M6a status") | the 18 corpus refinement certificates re-proved | — |
| M6 | census-ordered extensions; per-action fairness; fair-lasso violations (done as M13); `choose` under symmetry | by census | — | under 50% of models elaborate after the top 5 extensions |
| M7 | symmetry beyond safety: `Stab`, leads-to and `ClosedRefines` on representatives, `findViolationSym`, `symmetry` through `elab` | done ("M7 status") | the 4 refinements of `ci/certs_sym.txt` on spock's representative counts; a cycle `s → π s` outside `P`, a non-invariant rank and a broken refinement are rejected | cycles closed by a renaming need annotated quotients: rejected instead |
| M8 | `Stab`, leads-to and refinement through the IR: the checks generic in the value type, `verifyStabIR`, `verifyLeadsIR`, `verifyRefineIR` | done: 14 of 19 corpus models (17 of 23 refinements), and with M9's `letRec` all 19 ("M8 status") | `verifyRefineIR = verifyRefineN` on each model that goes through; a wrong mapping and a dropped fairness are rejected through the IR | — |
| M9 | sequence literals; recursion (`letRec`, `evalM`); `checked64`; exact machine closure | done; completeness for machine closure only ("M9 status") | corpus diff unchanged; `par_reach` and `vote_proof` without unrolling; spock's overflow verdict on `doubling`; `phantom` `avoids` proved, `stuck` rejected | — |
| M10 | `elab` coverage by census: `step_properties`, constraints (PR 41's `SpockIR/Constraint.lean` semantics), `match` in actions, `terminal`, cross-file calls, bit vectors; or adopt F0019's checked TT+ elaboration if Josh proceeds with it | by census; in part (PR 61): constraints, step properties and `terminal` (`SafeC`), a model without states (`Assumed`), `subsets`, `enabled`, a comprehension over a set of sequences; the corpus share is not re-measured in this plan | at least half of the 255 corpus models elaborate and pass the pointwise diff | F0019 lands first: port the verdict layer to TT+ instead |
| M11 | effects end to end: `elabFx` (operations kept, the handler apart), verdicts on the handler-substituted model, the link to `formal/Composed`'s handler substitution, the commit rule per reachable state | done for one interface per state ("M11 status") | the token ring of `examples/effects` over three handlers, and `live`'s refinement; a mutant handler is refuted and shown not to conform; a guard on an operation's result is refuted | the Discipline link stalls: ship the verdicts on substituted models and state the gap (the link is to `formal/Composed`; the gap is stated) |
| M12 | retire `formal/Cert` refinement, `spockcert`, `certificates.yml`, `ci/certs*.txt` (and after M7, the symmetry certificates) | done, checked locally; the workflows have not run on it ("M12 status") | every workflow green without them; the retirement table's conditions hold | the owner keeps them for the engine-emitted trusted base until M8 |
| M13 | liveness violations as theorems: fair lassos found in the term, checked against the source semantics | 3–5; done ("M13 status") | `¬ Stab` for the `create_token` mutant; a fair-lasso refutation of a broken refinement; an unfair lasso and a cycle that is not closed are rejected | — |

Dependencies: M2 and M4's Typed TLA part need only M1. M4's IR part (exhaustive `evalF`, `verifyIRSym`) needs M3. M6a needs M3 (it reuses the IR route). M7 needs M4 and M6a; M8 needs M2, M3 and M6a; M12 needs the owner's decision, and M7 for the symmetry certificates. M7–M13 were added on Dec 9 after M1–M6a merged; the day estimates of M10 and M12 are guesses, not measurements.

Totals:
- To proved safety, `◇□` and leads-to verdicts with symmetry on hand terms, with the IR adequacy proof and symmetry through the IR: M1–M4, 18–32 days.
- Real `.spock` files: add M5, 7–12 days.
- Retiring `formal/Cert` entirely (refinement, strong fairness): add M6a, 8–12 days.
- Corpus coverage waits for M5's census.

## Risks

- **M3 is the long pole.** Prior art in this repo: `Mono.lean`, 529 lines; `Discipline/Sound.lean`, 3,078. Its kill criterion leaves verdicts intact.
- **`evalX` differs from `eval` on symmetric models only.** It errs where `eval` short-circuits, so it is stricter, as Spock's engine is.
- **`elab` is a definition, not a theorem.** It is tested pointwise, on finite samples.
- **Integers.** A verdict at `Cfg.ints = math` (the hand translations) is about mathematical integers; an elaborated model's is about `checked64` (M9).
- **Kernel scale.** Measured to 256 states. Above that the compiler is trusted.
