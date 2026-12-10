# Proof certificates for Spock refinements: implementation plan (rev 5)

- Status: plan, rev 5, 2026-12-10. RFD **F0017**. Rev 4 is the previous version of this file.
- Repo: `joshvera/spock-composed-semantics`, `origin/main` = `c40087f`. Lean ran against a worktree of `c40087f`. The `spock` binary is `0.13.0 (96b0761)`; `git diff 96b0761 origin/main -- spock/crates/spock_smt spock/crates/spock_ir` is empty, and it proves `proof3`..`proof8` as CI does. z3 5.5.0, Lean 4.36.0, 4 cores.
- Purpose: an inductive invariant, a refinement mapping and a lexicographic ranking, discharged by SMT (**mode S**) and then in Lean (**mode L**), so that the cost of a check does not depend on the number of states. Target: `ewd998` at N = 4, whose model `four` has 219 million states.
- Marking: **[impl]** in the tree at `c40087f`. **[measured]** run for this revision; scratch is in `/tmp/r5/`, and nothing in the repo was edited. **[measured r4]** run for rev 4. **[prop]** proposed. **[guess]** an estimate with no measurement behind it.

## Changes from rev 4

1. **The theorems conclude the pipeline's statements.** `SafeCert` gives `Safe M`; `LiveCert` gives `ClosedRefines M A f`, the body of `ElabRefines`; a leads-to follows from one more `ExitRep`. All three are compiled against `formal/Pipeline` with standard axioms (§3). Nothing depends on `formal/Cert`: `World.ofIR`, `HRun`/`ARun`, `lvOKl`/`edgeLex`, `TForm` and `spockcert` are gone from the plan.
2. **Checked 64-bit integers.** Spec mode is deleted. Every arithmetic result owes a bounds obligation (§4).
3. **Finding: the unconstrained `proofN` models are not `Safe` under checked integers.** `send_msg` increments without bound, so no certificate exists for them. With `send_msg` guarded by a bound `K` and one more inductive conjunct, N = 3..7 prove with the bounds obligations (§4). Josh must choose the target model (§10).
4. **M2e is dropped.** There is no second integer semantics to link.
5. **`elab` accepts both specs** once it ignores the key `inductive`. The elaborated `next` has 331 constructors at every N (§5).
6. **The ranking rule is the pipeline's `ExitRep`**, which differs from rev 4's in one clause: an outer strong helper must be disabled, not merely strong (§6).
7. **Rules A and B imply the pipeline's `SubAction`**, and are restated on `elab`'s action terms (§7).
8. Milestones redone: M1 done; M1b, ML-S, M2a against `elab`, ML-L, M2b gated. X1 is dropped (§8).

## 1. Scope

A proof certificate is an inductive invariant plus per-step obligations. Its cost depends on the spec and the invariant, not on the reachable graph, which every verdict of the pipeline enumerates today: the kernel up to 256 states, `native_decide` above, and 22.6 min for Paxos at 185,369 states (F0018, "What exists").

In scope: safety, refinement up to stuttering, fair refinement under weak and strong fairness with machine closure, and leads-to. Out of scope: inference of invariants and rankings, non-functional mappings, effects, symmetry.

## 2. What exists

- **M1 is merged [impl].** `spock prove` proves `ewd998` `proof3`..`proof8` (`sum` expanded at fixed N, `ci/proof_certs.sh`). Re-measured: 184 to 259 obligations at N = 3..6 in 0.45 to 0.82 s, N = 7 in 1.5 s, N = 8 in 7.8 s. It reports the refinement's fairness as not checked.
- **`spock prove` integers are mathematical [impl].** `emit_int_overflow_check` (`spock_smt/src/encode.rs:2709`) records the i64 check only for constant definitions (`EvalCheckMode::ConstConcrete`, `:2710`).
- **The pipeline is merged [impl]** (F0018, `formal/Pipeline`). A model's meaning is `elabModel`/`elabRefine` of the parsed file (`Surface/Elab.lean:1909`, `:1955`), under `elabCfg`, which is `checked64` (`:306`). Its verdicts are `Safe`, `Stab`, `LeadsTo`, `Refines` and `ClosedRefines`.
- **`formal/Cert` is retiring** (F0018 M12). Only its IR evaluator stays, and this plan does not use it.

## 3. The theorems

### Statements [measured: `/tmp/r5/lean/ProofCert.lean`, 113 lines, 0.5 s, standard axioms]

```lean
structure SafeCert (M : Model) where
  Inv    : Val → Prop
  global : M.Global
  init   : ∀ s, M.Init s → Inv s
  step   : ∀ s s', Inv s → M.Next s s' → Inv s'
  local_ : ∀ s, Inv s → M.Local s   -- next does not err; invariants are true; not dead

theorem SafeCert.safe (P : SafeCert M) : Safe M

structure RefCert (M A : Model) (f : Expr) extends SafeCert M where
  F       : Val → Val
  mapOk   : ∀ s, Inv s → M.ev (Model.env s) f = .ok (F s)
  absInit : ∀ s, M.Init s → A.Init (F s)
  sim     : ∀ s s', Inv s → M.Next s s' → A.Next (F s) (F s') ∨ F s' = F s

structure LiveCert (M A : Model) (f : Expr) extends RefCert M A f where
  exit : ∀ b ∈ A.Fairness, Nonempty
    (ExitRep M.Next M.Fairness (ObU b F) (ObRec b F) (ObEdge b F) (fun s x => x = s) Inv)
  sub  : Pipeline.SubAction M.Next M.Fairness Inv

theorem LiveCert.closedRefines (P : LiveCert M A f) : ClosedRefines M A f

def LeadsToF (M : Model) (P Q : Expr) : Prop :=
  ∀ σ, M.FairBehavior σ → ∀ k, M.ev (Model.env (σ k)) P = .ok (.bool true) →
    ∃ m, m ≥ k ∧ M.ev (Model.env (σ m)) Q = .ok (.bool true)

theorem SafeCert.leadsToF (C : SafeCert M) (Reg : Val → Prop)
    (enter : ∀ s, C.Inv s → P true at s → Reg s ∨ Q true at s)
    (stay  : ∀ s s', C.Inv s → Reg s → M.Next s s' → Reg s' ∨ Q true at s')
    (E : ExitRep M.Next M.Fairness (fun s => Reg s ∧ ¬ Q true at s) (fun _ => True)
           (fun _ _ => True) (fun s x => x = s) C.Inv) : LeadsToF M P Q
```

- `P true at s` abbreviates `M.ev (Model.env s) P = .ok (.bool true)`.
- The representation relation is equality and the checked set is `Inv`: the pipeline's `Rep` pattern with a predicate where its checkers have a state tree.
- `ClosedRefines M A f` is `Safe M ∧ MachineClosed M ∧ Refines M A f`. For a file it is `ElabRefines file deps name k` (`Surface/Verify.lean:121`), the proposition the pipeline proves for the corpus by enumeration.
- **Leads-to needs a statement the pipeline does not have.** `LeadsTo` (`Live.lean:369`) assumes `WF(next)` only, and `elab` reads only `eventually(always(p))` under `fairness = [weakly_fair(next)]` (`Elab.lean:1596-1598`). `ewd998`'s property is a `leads_to` under `weakly_fair(State::system)`, which `elab` lists as ignored [measured]. `LeadsToF` is the same formula over `M.FairBehavior`; for `fairness = [weakly_fair(next)]` its fairness hypothesis is `LeadsTo`'s. Adding it is a change to the pipeline's statements [prop].
- **The leads-to is proved on the model, not through the spec.** Rev 4's five-hypothesis route through the refinement is dropped.

### Pipeline lemmas reused [impl]

| what | where |
|---|---|
| `Model`, `Init`, `Next`, `Global`, `Local`, `Safe` | `Pipeline/Model.lean:42`, `:88`, `:93`, `:102`, `:107`, `:115` |
| `FairOn`, `FairOn.Holds`, `LevelOK`, `ExitRep`, `fair_exit` | `Pipeline/Fair.lean:38`, `:43`, `:57`, `:65`, `:103` |
| `SubAction`, `fair_from`, `fair_extends` | `Pipeline/Closure.lean:37`, `:124`, `:231` |
| `Model.Fairness`, `MachineClosed`, `Model.SubAction`, `machineClosed_of_subAction` | `Pipeline/MachineClosure.lean:36`, `:45`, `:50`, `:54` |
| `Refines`, `ClosedRefines`, `ClosedRefines.nonvacuous`, `ObU`/`ObRec`/`ObEdge`, `refines_rep` | `Pipeline/Refine.lean:39`, `:52`, `:57`, `:67-76`, `:79` |
| `OfElab`, `ElabSafe`, `OfElabRefine`, `ElabRefines` | `Pipeline/Surface/Verify.lean:36`, `:41`, `:114`, `:121` |
| `inI64b`, `IntMode.chk`, `IntMode.chk_of`, `evalM`, `evalActionM` | `TypedTLA/Mode.lean:41`, `:50`, `:57`, `:92`, `:348` |
| `NonStutterStep`, `Enabled`, `WeakFair`, `StrongFair` | `TypedTLA/Temporal.lean:37`, `:41`, `:86`, `:91` |

`LiveCert.closedRefines` is `refines_rep`, `machineClosed_of_subAction` and `SafeCert.safe`. `SafeCert.leadsToF` is one use of `fair_exit`. `rep_sound` (`Rep.lean:42`) is not used: `SafeCert.safe` is a short induction on `Reachable`.

### Trusted base

| mode | trusted | not trusted |
|---|---|---|
| **S** `spock prove` [impl] | front end, lowering, `spock_smt`, z3 | — |
| **L** Lean [prop] | `elab` as the definition of the model; that the `File` literal is the source's tree (`ast_dump`, `pipeline lean`); `TypedTLA.evalM`; the kernel | the front end's lowering, the IR, `spock_smt`, the solver, the shallow model, rankings |

Mode L no longer trusts the lowering or an IR decoder. `elab` is tested against the IR by the pipeline's pointwise diff, not proved.

## 4. Checked 64-bit integers

Decided (Josh): integers are checked 64-bit everywhere, and overflow is an error. `IntMode.chk` applies the range check to integer literals and to the results of `+ - * / %` (`Mode.lean:50`).

### The obligation [prop]

For every arithmetic node `e` evaluated by `init`, `next`, an invariant, the mapping or a fairness action, with path condition `π` in evaluation order:

- **Bounds VC**: `Inv s ∧ π s ⇒ −2^63 ≤ e(s) ≤ 2^63 − 1`. A fold such as `sum` owes one per partial sum.

In Lean these are not new fields. `SafeCert.local_` says that `next` does not err and that every invariant evaluates to `true`; `RefCert.mapOk` says that the mapping evaluates. The bounds VCs are what those fields need.

**Mode S.** The encoder computes the check already and drops it outside constants. The change is to record it as an `eval_check` in every mode (`encode.rs:2709-2710`); `prove.rs` turns `eval_checks` of branches and invariants into obligations (`:866`, `:1084`, `:1366`). Estimate: days [guess]; the well-definedness machinery is in place.

**Why the other VCs stay valid.** They are encoded over mathematical `Int`. At a state where the bounds VCs hold, every checked result equals the mathematical one, so the encoded `next` is the checked `next`. The bounds VCs use `Inv` at the pre-state only, so there is no circularity with consecution.

**Certificate-side arithmetic is unbounded.** Ranks are `Nat`, and `Inv` is a Lean `Prop` over a shallow state with `Int` fields. Neither is evaluated by `elab`. Mode S does evaluate the model's `inductive` functions, so there their sums owe bounds VCs.

### Measurement [measured, `/tmp/r5/ovf/`]

The prototype writes the bounds VCs by hand as one invariant, `no_overflow`: ten range checks, nine of them per node, for the arithmetic of `initiate_probe`, `pass_token`, `send_msg`, `recv_msg`, `termination_detected` and every partial sum of `sum`, each under its guard. `spock prove --no-cache --workers 4 --timeout 10 --solver z3`:

| variant | N = 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| `ovf0`: `proofN` as merged, plus `no_overflow` | 223/224 **fails** | 256/257 | 289/290 | 322/323 | 355/356 | fails |
| `ovfK3_nobounds`: `send_msg` guarded, K = 3 | 227/228 **fails** | 260/261 | 293/294 | 326/327 | 359/360 | fails |
| `ovfK3`: guarded, K = 3, `inductive` gains `bounds` | 249/249, 0.8 s | 282/282, 0.8 s | 315/315, **8.0 to 9.1 s** | 348/348, 2.2 s | 381/381, 1.1 s | 413/414, unknown |
| `ovfK56`: the same with K = 2^56 | 249/249, 0.7 s | 282/282, 0.8 s | 315/315, 0.5 to 1.0 s | 348/348, 2.4 s | 381/381, 1.2 s | 413/414, unknown |

- **`ovf0` fails at every N**: the invariant does not bound `counter`. This is not a weakness of the invariant. From an initial state with an active node, 2^63 − 1 sends reach a state where `counter[i] + 1` overflows; `next` errs there, and `Safe` (`Model.lean:115`) requires that it does not. So `Safe`, and with it `ClosedRefines`, is **false** of the elaborated `proofN` [argument, not machine-checked].
- **Guard**: `send_msg` requires `counter[i] < K` and `pending[j] < K`.
- **`bounds`** (new inductive conjunct): `counter[i] ≤ K`, `pending[i] ≤ K`, `counter[i] ≥ −(N−1)·K`, and `−(N−1−pos)·(N−1)·K ≤ q ≤ (N−1−pos)·K`. Without it the guarded model fails too.
- The N = 8 unknown is `pass_token satisfies refines`, the VC that M1 reports and does not gate on.
- K = 3 at N = 5 takes 8.0 to 9.1 s in four runs, over M1's 5 s gate. K = 2^56 does not.
- **The guarded model with K = 3 has `small`'s reachable states at N = 3**: `spock check` counts 1,520,618 distinct states for both, and `no_overflow` and `bounds` hold on all of them. That the same holds at N = 4 for `four`'s 219 million is [guess]: at N = 4 the constraint `q ≤ 9` follows from `bounds`.

### Liveness when an evaluation can err

`LiveCert`'s soundness survives unchanged.

- A step is membership in the candidate list, whatever the error flag (`Model.lean:91-93`); `any` appends candidates and ORs the flags (`Mode.lean:369-374`). `Enabled` and both fairness notions are defined on that relation (`Temporal.lean:37-42`, `:86-93`). So `Refines`, `fair_exit` and `refines_rep` carry no error hypothesis, and `LiveCert.closedRefines` is proved for any model.
- Errors enter through `Safe M`, the first conjunct of `ClosedRefines`.
- **What the SMT side must add [prop].** The liveness VCs mention enabledness and steps of three kinds of action. Helpers that pass rule A or B (§7) evaluate expressions of `next`, which `next`'s bounds VCs cover. A helper that needs VC 5 in SMT form owes its own bounds VCs. The spec's fairness actions and the spec branch that witnesses `sim` owe bounds VCs at `f(s)` under `Inv s`. For `ewd998` the last set is empty or immediate: `detect_termination` has no arithmetic, and the image of a send or a receive computes the model's own `pending[j] ± 1`.
- Measured with the guarded model and `no_overflow` [`/tmp/r5/live/`]: rev 4's liveness VCs (generated `Q` and `C`, ranking `round·N + pos`) prove at N = 3..8, 378 to 643 obligations, at most 0.71 s, for K = 3 and K = 2^56.

## 5. `elab` on the two specs [measured, `/tmp/r5/elab/`, `/tmp/r5/lean/`]

Syntax trees by `tools/spock/ast_dump.rs` built from `c40087f`; `pipeline census` and a probe run with `lake env lean --run`.

| model | `elabFull` | `elabRefine … 0` |
|---|---|---|
| `ewd998` `small` | accepted, nothing ignored | no refinement |
| `ewd998` `four` | accepted; ignores `properties`, `refines` | **rejected**: "refinement of a model with constraints or step properties" (`Elab.lean:1962`) |
| `ewd998` `proof3`..`proof8` | **rejected**: "the model setting inductive" (`Elab.lean:1696`) | rejected, same |
| `proofN` without the `inductive` line, N = 3, 4, 6, 8 | accepted; fairness modelled (1 condition) | accepted |
| the same, guarded (K = 3) | accepted | accepted |
| `async_termination_detection` `four` | accepted; ignores `properties` | — |

- **One change is needed**: add `inductive` to `ignoredKeys` (`Elab.lean:1610`) [prop]. It is a proof hint with no meaning in `Safe`.
- **Sizes** (constructors of `TypedTLA.Expr` and `Action`; characters of the printed term):

| term | N = 3 | 4 | 6 | 8 |
|---|---|---|---|---|
| model `next` (guarded: 350; 12.6 KB) | 331; 11.9 KB | 331 | 331 | 331 |
| model `init` | 148; 6.5 KB | 148 | 148 | 148 |
| invariants (`termination_detection` and declared types) | 178 | 193 | 223 | 253 |
| fairness action `system` | 166; 5.6 KB | 166 | 166 | 166 |
| mapping `as_td` | 60; 1.7 KB | 60 | 60 | 60 |
| spec `next` / `init` / fairness | 157 / 70 / 27 | 157 / 79 / 27 | 157 / 97 / 27 | 157 / 115 / 27 |

  Quantifiers over `Node` stay as `forallIn` and `oneOf` over `rangeSet 0 (N−1)`; only `sum` is expanded, 15 constructors per node.
- **The kernel computes the term**: `elabRefine … = .ok _` for the guarded model at N = 4 by `decide +kernel`, 2.8 s for the file with its 142 KB tree literals, standard axioms (`ElabK.lean`).
- **The state** at N = 4 is a nested pair of four maps with literal keys `0..3`, then `pos`, `q` and the token colour: 9 Booleans and 10 integers in the shallow model.

**Symbolic evaluation, M2a's largest unknown, partly measured.**

- A checked addition at a symbolic integer: `simp` unfolds `evalM` under `elabCfg` to `.ok (.int (c + 1))` from the bound, and to `.err` from its negation (`Sym.lean`, 0.4 s).
- An invariant: the elaborated `termination_detection` (137 constructors) evaluates to a Boolean at the fully symbolic N = 4 state, given five bounds hypotheses. `simp` unfolding takes 1 s; a 512-way case split closes it in 19 s, standard axioms (`Sym2.lean`).
- `next`: `simp` unfolds the elaborated guarded `next` at the symbolic state in 5 s, leaving a 49 KB goal of nested matches. `repeat' split` on it exceeds the default heartbeats. **Not closed** (`Sym3.lean`). The route is one equation per branch, since `any` is append, each the size of the invariant above [prop].

## 6. The obligations

Enabledness is of the **state-changing** step (`Temporal.lean:41`). The pipeline has no fairness views. Rev 4's view-changing step is the same thing when the view is the whole state, which holds for every fairness that `elabFair` accepts (`Elab.lean:1486`) and for `ewd998`. Rev 4's lowering through `action_moves`/`action_to` and its gap tests (`gap.spock` rejected at VC 2 [measured r4]) stand.

A ranking for one fairness condition `b` of the spec is, as in rev 4, a depth `d`, a length `len(s)` in `1..d`, and per position a rank term and a tag: a helper of the model, or `none`. The VCs are the fields of `ExitRep` with `U`, `Rec`, `Edge` from `ObU`, `ObRec`, `ObEdge` (`Refine.lean:67-76`). Each is under `Inv s`; for weak `b` also under `Q s := Enabled b (f s)`, and VC 3 under `Q s ∧ Q s'`.

0. **Shape**: `1 ≤ len(s) ≤ d`.
1. **Rank is natural.**
2. **Node rule** (`LevelOK`, `Fair.lean:57`). Last position: a helper tag is enabled at `s`; `none` requires that `b` is strong and `¬Q s`. Earlier positions: the helper is strong **and not enabled at `s`**.
3. **Edge rule** (`ExitRep.step`, `Fair.lean:74-77`), for a state-changing step that is not a `b` step at the image: no position rises below an equal prefix (`NoUp`), and a step of the helper at position `j` changes the prefix of length `j + 1`.
4. **Bounds VCs** (§4).
5. **Sub-action** (§7).

- **Difference from rev 4.** Rev 4 let an outer strong helper be enabled. `LevelOK` requires it disabled; where it is enabled the list must end at that position. `sfr`'s levels satisfy this by inspection (`finish` needs `b`; the longer list is used where `¬b`); the VC is not re-run. A ranking that satisfies rev 4's rule should convert by truncating at the first enabled helper [guess].
- **Tags.** `ExitRep.tag` is a function of the rank prefix. The generator encodes position `j` as `rank_j · (n + 1) + code(helper_j)`, as `tagOf` does (`Refine.lean:132`) [prop].
- **Leads-to** uses the same VCs with `U := Reg ∧ ¬Q`, no `Rec` or `Edge` condition, plus `enter` and `stay` (§3).

### ewd998 [measured, `/tmp/r5/live/`, guarded model, bounds VCs included]

- Fair refinement: helper `system`, rank `round·N + pos` (rev 4 §7.6, unchanged): N = 3..8 all proved, at most 0.71 s (§4).
- **Leads-to, directly**: `Reg := termination`, `Q := termination_detected`, the same rank and helper, `stay`, and VC 5:

| N | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| obligations | 437 | 511 | 585 | 659 | 733 | 807 |
| wall, s | 0.62 | 0.61 | 0.58 | 0.66 | 0.73 | 0.68 |

  Same times for K = 2^56. Mutant: rank `pos` alone fails VC 3 at `initiate_probe`.
- Rev 4's strong-fairness example `sfr`, its mutants and its 24-state kernel check were against `lvOKl` [measured r4]. They are to be re-run against `LevelOK` in ML-S.

## 7. Machine closure

**The pipeline's rule [impl].** `SubAction N fair P` (`Closure.lean:37`): at every state of `P`, each fairness action that is enabled has a state-changing step that is a step of `N`. `machineClosed_of_subAction` (`MachineClosure.lean:54`) takes it on the reachable states.

**The match.**

- VC 5 says that *every* state-changing step of helper `H_k` from an `Inv` state is a step of `next`. With enabledness, which supplies one such step, this gives `SubAction M.Next M.Fairness Inv`. It is stronger than the pipeline's condition, which asks for one step.
- `Inv` contains the reachable states, and `SubAction` is antitone in `P`, so `LiveCert.sub` gives `Model.SubAction`. This step is in `LiveCert.closedRefines` [measured].
- Rules A and B give containment of candidate lists, hence VC 5. Containment does not depend on errors: `any` appends the candidates of its branches (`Mode.lean:369-374`).
- **So A, B and VC 5 are each sufficient for the pipeline's rule, and none is weaker than it.**

**Restated on `elab`'s terms [prop].** Rev 4 stated the rules on the IR and planned Lean lemmas over `Cert`'s `Den`. `elab` inlines calls, and its actions have five constructors: `ret`, `letAct`, `req`, `any`, `oneOf`.

- Rule A: the helper's action is reached from `M.next` through `any` and through `oneOf` over a closed domain, with the helper's `letAct x v` (what `elabFair` makes of a fairness binder, `Elab.lean:1513-1514`) matched to the `oneOf x dom` when `v ∈ dom`.
- Rule B: every leaf of the helper is such an occurrence under added `req` and `letAct`.
- One Lean function `subActB` with `subActB a M.next = true → ∀ s s', M.Act a s s' → M.Next s s'`, by induction on the action.

The corpus count (86 of 92 fair models pass A or B; 11 of 12 with `refines` [measured r4]) was on the IR and is not redone on `elab`'s terms. The pipeline's own check `subB` (`Refine.lean:248`) is per state and enumerates.

**Not exact.** `phantom` `avoids` is machine closed and fails VC 5 [measured r4]. The pipeline proves it with `closedB`, which enumerates. Such models stay with the pipeline's verdict, where rev 4 said the explicit certificate.

## 8. Milestones

Estimates are [guess] unless a measurement is cited.

**M1. ewd998 safety, mode S. Done [impl].**

**M1b. Bounds VCs in `spock prove` (about 1 week).**

- Emit the overflow check in every mode. Add the guarded proof models and `bounds`, if Josh picks option A (§10).
- **Exit.** `ci/proof_certs.sh`: guarded `proof3`..`proof6` all proved with the emitted bounds VCs; N = 7, 8 reported. Required failures: the unguarded model (`ovf0`); the guarded model without `bounds`. The 5 s gate needs K = 2^56 or a 10 s gate (§4).
- Corpus effect unknown: other `inductive` models may fail the new VCs. Report the count.

**ML-S. Liveness, mode S (2 to 3 weeks, after M1b).**

- Ranking declaration in the front end; lowering through `action_moves`/`action_to`; VCs 0 to 5 as `LevelOK` and `ExitRep.step`; the leads-to VCs; rules A and B.
- **Exit, required passes**: guarded `ewd998`, N = 3..8, fair refinement and leads-to, each under 5 s (hand-lowered: at most 0.73 s); `sfr`; the `sfc` port; `gap4ok`; `phantom` `toggles`.
- **Exit, required failures**: `gap.spock`'s ranking; rev 4's four `ewd998` mutants; `sfr`'s three mutants, and one where an outer strong helper is enabled; `phantom` `stuck`.
- Only then does `spock prove` stop reporting fairness as not checked, and only for models with a ranking.

**M2a. Lean safety for ewd998 against `elab`, N = 4 and 6 (2 to 3 weeks).**

- `inductive` in `ignoredKeys`. Commit `SafeCert`, `RefCert` and their theorems. A script generates the shallow state, `enc`, and `Inv s := ∃ x, s = enc x ∧ InvSh x`.
- **Proof route**: evaluation equations for `init`, each branch of `next`, the invariants, the mapping and the spec's branches, by `simp` on `evalM`/`evalActionM` at `enc x` (§5). Arithmetic by rev 4's tactic (`grind (splits := 40)`, 1.6 to 6.1 s per VC shape at N = 4 and 6 [measured r3, r4]); bounds by `omega`.
- **Largest unknown, week 1**: closing the per-branch `next` equations. Unfolding is measured; closing is not.
- **Negative test**: the CTI of the invariant without `p3`, as two literal states, by `decide`.
- **Exit.** `lake build` yields `ElabSafe ewd998 "proof4"` (`Verify.lean:41`) and the simulation half of `RefCert`, with the three standard axioms and no `native_decide`. Report: generated and hand-written lines, time per equation and per VC, total build at N = 4 and 6, and the share of VCs closed by the default tactic.

**ML-L. Liveness in Lean (3 to 4 weeks, after M2a and ML-S).**

- Commit `LiveCert`, `LeadsToF` and their theorems (in scratch today). `subActB` and its lemma.
- Goal side: enabledness of `system` by a state-dependent witness (`initiate_probe` at `pos = 0`, else `pass_token(pos)`).
- **Exit.** `ElabRefines ewd998 deps "proof4"` (`Verify.lean:121`) and `LeadsToF M termination termination_detected` for the same `M`, standard axioms.
- **Exit, strong instance**: `ClosedRefines` for `sfr` from a `LiveCert`. About 1 week of the estimate.
- **Exit, negative**: `subActB` rejects `phantom` `stuck`.

**M2b. Generic generator (about 3 months).** Gate: Josh reviews M2a's report. Exit: M2a's and ML-L's theorems regenerated with no per-spec proof, and `lock_hs/two_procs` at both indices.

**Dropped.** M2e (`engine_le_spec`): one integer semantics. X1 (`spockcert --all`): `spockcert` retires, and `ElabRefines` takes the index `k`.

**M3, every N, and M5, corpus**: no exit, as in rev 4.

## 9. Risks

- **The target** (§10): no certificate exists for the unconstrained model.
- **M2a's closing step** is unmeasured (§5).
- **Bounds VCs over the corpus**: unmeasured. A model that is safe only because its constraint hides overflow fails them by design.
- **z3 variance**: one refinement VC decides N ≥ 7, and K = 3 costs 9 s at N = 5.
- **Statement ownership**: `LeadsToF` and `inductive` in `ignoredKeys` are changes to `formal/Pipeline`. The ranking syntax crosses the front-end ownership in `spock/AGENTS.md`.
- **H2** (kernel evidence for real weak and strong fairness on an infinite-state model): would be closed for weak fairness by ML-L, and for strong fairness only by `sfr`, a toy.

## 10. Decisions

Decided since rev 4: checked 64-bit integers; `formal/Cert` retires; rev 4 §11's four decisions stand (sub-action as the machine-closure obligation, the order, the strong-fairness exits, M1's gate).

For Josh:

1. **The target model.** Under checked integers the unconstrained `proofN` is not `Safe`.
   - **A (recommended): guard `send_msg` by a constant `K`** in the proof models and add `bounds`. Measured to prove. The pipeline's statements apply as they are. The theorem is about the guarded model; with K = 3 it has `small`'s states at N = 3 [measured] and presumably `four`'s at N = 4 [guess].
   - **B: keep `constraints`.** Then `Refines` and fairness under constraints must be defined in the pipeline; `elabRefine` rejects such models today, and only `SafeC` exists.
   - **C: mathematical integers for proof models.** `Cfg.ints = math` exists, but this reverses the project-wide decision.
2. **`LeadsToF`**: accept it as the meaning of `leads_to` under per-action fairness, in `formal/Pipeline`. Without it ML-L's exit is `ElabRefines` alone.
3. **K and the gate**, if A: K = 3 matches `four` and needs a 10 s gate at N = 5; K = 2^56 keeps 5 s.
4. **Rule B** as part of the syntactic rule (recommended), or send those models to VC 5 in SMT form. Open since rev 4.
