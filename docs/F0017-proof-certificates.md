# Proof certificates for Spock refinements: implementation plan (rev 4)

- Status: plan, rev 4, 2026-12-09. Proposed RFD number: **F0017**. Rev 3 was graded 3.5/5 (`plan-review-3.md`).
- Repo: `joshvera/spock-composed-semantics`, `origin/main` = `efdf93b`. The `spock` binary reports `0.13.0 (6454956)`, the branch head, an ancestor of `efdf93b`; `git diff origin/main HEAD -- spock` is empty, so it is the same spock. `formal/` differs between the two (11 files), so all Lean here ran against a `git archive` of `efdf93b` (`/tmp/rv3/main`, the reviewer's clean build). z3 5.5.0, Lean 4.36.0, 4 cores.
- Note (F0018 M12): `spockcert`, `certifyIR` and `ci/kernel_certs.sh`, which route **L** and step X1 build on, are deleted; verdicts on a finite model are theorems of `formal/Pipeline` (`docs/F0018-verified-pipeline-plan.md`, "M12 status"). `spock prove` and `ci/proof_certs.sh` (M1) are unaffected; the gate runs in `spock.yml`.
- Decisions taken (Josh): mathematical `Int` in one **spec mode**; `sum` ported to the F0012 fold; M2b starts only after M2a's report is reviewed; liveness under weak and strong fairness after the safety prototype.
- Marking: **[impl]** in the tree at `efdf93b`. **[measured]** run for this revision; scratch is in `/tmp/r4/`, and nothing in the repo was edited. **[measured r3]** run for rev 3 and reproduced by its reviewer. **[prop]** proposed. **[guess]** an estimate with no measurement behind it.

## Changes from rev 3

1. **Enabledness is of the view-changing step everywhere** (review issue 1). VC 2, `Q`, `C` and the sub-action VC are lowered through `action_moves`/`action_to` (`lower/make.rs:123`, `:92`), which the front end already uses for `spock check`'s fairness [impl]. `gap.spock` is now rejected at VC 2; ewd998 still passes (§7.5, §7.6).
2. **`Q` is generated, not written** (issue 2). It is the IR's own `(…, disabled)` function, negated. ewd998 re-measured with the generated `Q` and `C`: N = 3..16 all proved, at most 0.87 s. The guard-enabledness `Q` is kept as a required-failure mutant.
3. **Strong spec instances** (issue 3). The ranking declaration has `none` levels and a length, so it is prefix-closed by construction. New example `sfr` refines a spec with `strongly_fair`; it and three mutants are measured in mode S, and its level lists are kernel-checked on a shallow model. It is in both ML exits.
4. **`liveness` has a Lean semantics** (issue 4): `TForm.holds`, and `LiveCert.leadsTo`, proved with standard axioms. ML-L's exit states that formula.
5. **The syntactic sub-action rule is specified and counted** (issue 5): rules A and B, 86 of 92 fair corpus models, 11 of 12 among the models with `refines`; the SMT form covers the rest.
6. Liveness is scoped to spec mode (issue 6). Exits, estimates and §9 are corrected (issues 7 to 10). `rk` for `initiate_probe` is discharged in Lean.
7. §11: the reviewer's recommendations on the four decisions are adopted, with their conditions.

## 1. Integer semantics (decided: spec mode)

`Ctx.load` and `World.ofIR` take a `Mode := engine | spec`, fixed at load [prop]. Spec mode skips the i64 check (`Eval.lean:62`) and the `2^24` element limits (`:110`, `:280`, `:517`). Both certificate kinds are theorems about `World.ofIR prog k .spec`.

- Prototype [measured r2]: 25 changed lines in `Eval.lean`; not re-applied to `efdf93b`.
- **Spec mode is not purely mathematical.** It keeps `maxDepth`, the 20-element `Subsets` limit and the nesting budgets (`Eval.lean:44-56`), so a mode-S "proved" does not imply that a certificate exists.
- Engine link, **safety only**: `engine_le_spec : definedFree prog → eval_engine = .ok v → eval_spec = .ok v`, lifted to `Run` [prop, unproved], milestone M2e. 0 of 52 corpus IRs contain `Defined` [measured r2].
- **Liveness is a theorem about spec mode only.** Fairness is not monotone in the set of runs, so `engine_le_spec` does not carry it. The engine-mode statement would need agreement of `enabled (HRun k)` in both modes at states where the engine's evaluation is `.ok`; it is not planned.

## 2. Purpose and scope

A proof certificate is an inductive invariant plus per-step obligations. Its cost depends on the spec and the invariant, not on the reachable graph as an explicit certificate's does (F0014 §2).

Target: `ewd998` at N = 4 refines `async_termination_detection::main` **without the state constraint**, first for safety and then with fairness, so that `ewd998`'s `liveness` follows.

In scope: safety refinement up to stuttering; fair refinement by lexicographic ranking, for weak and strong spec instances and helpers; machine closure. Out of scope: invariant and ranking inference, non-functional mappings, effects.

## 3. What exists

- **`spock prove` proves safety refinement [impl]**, with well-definedness obligations. It reports `refines …: fairness` and `deadlock` as not checked. **It keeps doing so until ML-S's exit passes** (§11.2).
- **`enabled(a)` in `spock_smt` is guard enabledness** (`encode.rs:4041-4070`): `enabled(self.nop())` is provable for a no-op [measured r3]. `steps_to(a, t)` is "`a` can produce `t`", with no change clause.
- **The front end already makes the view-changing step [impl].** For each spec fairness instance, `fairness_formula` (`lower/refine.rs:167`) adds the action `a (a change)` (`action_moves`), the function `(…, disabled)` = `!enabled(<a>)` at the image, and `(…, taken)`. In the IR of `ewd998` `four` these are action 17 and functions 16 and 17 [measured, `--ir-json`]. `spock prove` does not read them today.
- **ewd998 safety** (hand-unrolled `sum`, `inductive = [type_ok, inv]`, `--timeout 10`) [measured r3]: 176 to 248 obligations at N = 3..6, all proved in 0.38 to 0.89 s; N = 7 takes 3.4 to 4.1 s; N = 8 is `unknown` at 10 s. One VC dominates, `pass_token satisfies refines`, and its time is not stable.
- **Lean [impl].** `certify_sound_act` (`Spock.lean:872`), `certifyIR_sound` (`:948`); `RunInit`/`RunNext`/`AbsNext` (`:694-707`); `HRun`/`ARun` (`:810-817`), runs that change the instance's view; `lex_core'` (`Live.lean:165`); `edgeLex`/`lvOKl` (`ProgressLex.lean:45-64`). Temporal properties are raw JSON (`SpockIR/Syntax.lean:203`).

## 4. The safety theorem and the trust story

### Statement [measured r3: `L.lean`; standard axioms]

```lean
structure SafeCert (w : World) where
  Inv     : Val → Prop
  initNe  : ∃ s, w.RunInit s
  init    : ∀ s, w.RunInit s → Inv s
  step    : ∀ s s', Inv s → w.RunNext s s' → Inv s'
  absInit : ∀ s, w.RunInit s → w.AbsInit (w.f s)
  sim     : ∀ s s', Inv s → w.RunNext s s' → w.AbsNext (w.f s) (w.f s') ∨ w.f s = w.f s'
  initOk  : okB w.c.initStates = true
  fOk     : ∀ s, Inv s → okB (callFn w.c w.map [s]) = true
  nextOk  : ∀ s, Inv s → okB (w.c.successors s) = true

theorem SafeCert.sound (P : SafeCert w) : okB w.c.initStates = true ∧ (∃ e, w.RunBehavior e) ∧
    ∀ e, w.RunBehavior e → (∀ t, fOk and nextOk at e t) ∧
      ∃ ea, w.AbsBehavior ea ∧ ∃ g, StutterExpands g ea (fun k => w.f (e k))
```

- **Erring evaluation.** With `initOk` and `nextOk`, a model that `spock check` rejects for an evaluation error in `init` or `next` gets no certificate.
- **Not covered, compared with `certify`**: the spec's `init` (`Spock.lean:326`), a ground check that can be a field [prop], and totality of the spec's `next` at `f s`.
- **Views.** `w.view` falls back to `default` when the view function errs (`Spock.lean:194-197`), which silently disables the helper. `LiveCert` gains `viewOk : ∀ k s, Inv s → okB (view fn of k at s)` [prop].
- **Constraints.** `SafeCert` ignores `World.refused`: sound for safety, and the theorem is named `…_unconstrained_refines`. For liveness the generator refuses a model with `w.refused` [prop].

### Every refinement index [prop]

The generator emits one certificate per index and `theorem all : ∀ k < prog.model.refinements.length, Certified prog k`; `spockcert --all` fails unless every index passes. Explicit certificates for index 1 of `lock_hs/two_procs` and `increment_locked/two_threads` pass `spockcert` today [measured, `/tmp/r4/x1/`, with the branch-head `spockcert`]. `spock prove` covers both refinements of `lock_hs` [measured r3].

### Trusted base

| mode | trusted | not trusted |
|---|---|---|
| **S** `spock prove` [impl] | front end, lowering (including `action_moves`), `spock_smt` (`encode.rs`, 6,991 lines), z3 | — |
| **L** Lean certificate [prop] | front end and lowering; that the IR literal is the source's IR (`spockcert --ir` [impl]); the IR decoder, **and `TForm.ofJson` for the property**; `SpockIR.Eval` in spec mode, `Den.actionD`, `Composed.Act.Run`; the Lean kernel | `spock_smt`, the solver, hints, the shallow model, rankings |

## 5. How Lean gets the obligations

**The obligations are Lean propositions over `World.ofIR`; spock's SMT-LIB is never an input to Lean; solver output is untrusted hints.** M2a does this by a generated shallow model; M2b by a verified generator, `vcs_sound`.

Hand-generated VCs over `Int` and `Bool` variables; tactic: case split on `i` and `pos`, then `grind (splits := 40)`. Wall time of `lean`, standard axioms:

| shape | N = 4 | N = 6 | N = 8 | N = 12 | source |
|---|---|---|---|---|---|
| `recv` (consecution), `grind` | 2.2 s | 5.8 s | 13.6 s | 54 s | [measured r3] |
| `pass` (consecution), `grind` | 1.6 s | 4.2 s | 9.8 s | — | [measured r3] |
| `sim` (refinement step of `pass_token`) | — | 2.5 to 3.5 s | 6.2 s | 29 s | [measured r3] |
| `rk` (rank decrease, `pass_token`) | 2.4 s | 6.1 s | — | — | [measured] |
| `rki` (rank decrease, `initiate_probe`) | 2.2 s | 5.5 s | 10.6 s | — | [measured], new |

- `grind` at the default `splits := 9` fails `sim` at N ≥ 6; the generator emits `splits := 40`.
- `rki` is the branch where `round` changes and where all mode-S mutants fail. Its mutant (rank `pos` alone, goal `pos' < pos`) fails in Lean too [measured].
- Rev 3's `rk` with goal `r' < r` is a different, false goal, not a weaker one; its failure shows only that the hypotheses are consistent.

## 6. Theories

Unchanged from rev 3. Mode S encodes `Int`, ranges, enums and finite-key maps [impl]; mode L uses Lean `Int`, case splits and one variable per key [prop]. F0012 `sum` is an encoder error today (`encode.rs:3901`); M1 expands it at fixed N. Unbounded maps, sets and abstract types are M3 and after.

## 7. Liveness

### 7.1 Statement [measured r3: `L.lean`, `MC.lean`; reviewer's `Asm.lean`; standard axioms]

`K` indexes the model's fairness instances (helpers, `w.HRun k`, strong where `w.sf k`), `I` the spec's (`w.ARun i`). Both are runs that **change the instance's view**. For spec instance `i`, `Q` and `C` are fixed, not supplied:

- `Q i s := enabled (w.ARun i) (w.f s)`; `C i s s' := w.ARun i (w.f s) (w.f s')`.

```lean
structure LiveCert (w : World) extends SafeCert w where
  depth : Nat
  lv    : w.I → Val → List (Level w.K)          -- Level κ = Nat × Option κ
  len   : ∀ i s, Inv s → (lv i s).length ≤ depth
  node  : ∀ i s, Inv s → (w.spec[i].strong = true ∨ Q i s) →
    ∃ en q, lvOKl w.sf en q (lv i s) = true ∧
      (∀ k, en k = true → enabled (w.HRun k) s) ∧ (Q i s → q = true)
  edge  : ∀ i s s', Inv s → w.RunNext s s' → ¬ C i s s' →
    (w.spec[i].strong = true ∨ (Q i s ∧ Q i s')) →
    ∃ hb, (∀ k, w.HRun k s s' → hb k = true) ∧ edgeLex hb (lv i s) (lv i s') = true

theorem LiveCert.sound (P : LiveCert w) (e) (he : w.RunBehavior e)
    (hfair : ∀ k, fairness (w.sf k) (w.HRun k) e) :
    ∃ ea, w.AbsBehavior ea ∧ (∃ g, StutterExpands g ea (fun k => w.f (e k))) ∧
      ∀ i, weak_fairness (w.ARun i) ea ∧ (w.spec[i].strong = true → strong_fairness (w.ARun i) ea)

def SubAction (w : World) (Inv : Val → Prop) : Prop :=
  ∀ k s, Inv s → enabled (w.HRun k) s → ∃ s', w.RunNext s s' ∧ w.HRun k s s'

theorem machineClosed_of_sub … (sub : SubAction w Inv) (e₀) (he₀ : w.RunBehavior e₀) (N) :
    ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.RunBehavior e ∧ ∀ k, fairness (w.sf k) (w.HRun k) e

theorem LiveCert.three (P : LiveCert w) (sub : SubAction w P.Inv) : …   -- certifyIR_sound's three conjuncts
```

`LiveCert.three` is the reviewer's 13-line assembly, re-checked here [measured]. The `FairSpec.behaviors` form of `refines_spec` is still [prop].

### 7.2 The ranking declaration [prop]

Per spec fairness instance, a ranking gives a depth `d`, a length `len(s)` in `1..d`, and for each position `j < d` a rank term `rank_j(s) : Int` and a tag `helper_j(s)`, which is a model fairness instance or `none`. The level list at `s` is `[(rank_j s, helper_j s) | j < len s]`. A length, not per-level guards, makes the list **prefix-closed by construction**. `none` marks a region with no `Q` state. Surface syntax is the front-end session's choice; the IR form is the three functions.

### 7.3 The obligations, as SMT [prop; measured by hand, §7.6 and §7.7]

`<a>` is the view-changing step of instance `a`. Each VC is under `Inv s`; for a **weak** spec instance also under `Q` (VC 3: `Q s ∧ Q s'`); for a **strong** one under nothing more.

0. **Shape**: `1 ≤ len(s) ≤ d`.
1. **Rank is natural**: `rank_j(s) ≥ 0` for `j < len(s)`.
2. **Node rule.** (a) For `j < len(s) − 1`, `helper_j(s)` is a strong helper, not `none`. (b) If the last tag is helper `k`, then `enabled(<H_k>)(s)`. This is the one existential goal.
3. **Edge rule**, per branch of `next`, for a step that is not a `C` step: `edgeLex` unfolded to depth `d`. Walking positions from 0: while `(rank_j, helper_j)` agree on both sides, the step is not an `<H_{helper_j}>` step; at the first disagreement `rank_j(s') < rank_j(s)`; if either list ends, nothing more.
4. **No-`Q` regions**: if the last tag is `none`, then `¬Q(s)`.
5. **Sub-action**: `Inv s ∧ <H_k>(s, s') ⇒ Next(s, s')` (§7.4).

**Lowering.** Every enabledness and every step predicate goes through the front end's own constructions, never through `enabled(a)` on the raw action:

| term | generated IR | exists today |
|---|---|---|
| `Q(s)` | `!disabled_i(s)`, i.e. `Enabled(action_moves(A_i, changes_i), [f s, args])` | yes, in the refinement's fairness property |
| `C(s, s')` | `taken_i(s, s')`, i.e. `Enabled(action_to(A_i, Some(changes_i)), [f s, args, f s'])` | yes |
| `enabled(<H_k>)(s)` | `Enabled(action_moves(H_k, changes_k), [s, args])` | `fairness_property` builds it for the model's own fairness |
| `<H_k>(s, s')` | `Enabled(action_to(H_k, Some(changes_k)), [s, args, s'])` | same |
| VC 5 | `!Enabled(M_k, [s, args])`, where `M_k` binds `t` from `action_moves(H_k)` and requires `!steps_to(next, t)` | new; same shape as `action_to` |

The encoder needs no new primitive: `Enabled` of a `Bind`/`If`/`Stop` action is what `steps_to` already is. `Q` in a hypothesis is skolemized; `enabled(<H_k>)` in a goal is a finite disjunction over branches and bounded binders. Tested in both polarities [measured, `/tmp/r4/en/exact.spock`, 18/18]: for an action with a self-loop branch and a changing branch, `enabled(<a>)` is proved, where the reviewer's sufficient form `enabled(a) ∧ ¬steps_to(a, self)` fails; `!enabled(<a>)` is proved for a no-op, and for a step that changes the state but not the declared view.

Measurements below write `action_moves` as a surface action, `let t = self.a(); require t != self; t`. Its IR equals the front end's `(a change)` action up to the operand order of `!=` [measured, `--ir-json` diff].

### 7.4 Machine closure: the sub-action obligation

- **It implies machine closure** for finitely many weak and strong helpers on any state space [measured r3: `machineClosed_of_sub`]. VC 5 implies `SubAction`, because a view change gives `s' ≠ s`.
- **It is not exact.** `ci/vacuous/phantom.spock`'s `avoids` is machine closed and fails VC 5. Models like it keep the explicit certificate.
- **Vacuous models** [measured, `/tmp/r4/en/phantom4.spock`, SMT form]: `stuck` fails VC 5, `toggles` passes, `avoids` fails.

**The syntactic rule.** Stated on the IR. A helper instance is `(a, args)` after following wrapper actions (a closure `|s| s.step(p)` is an action whose body is one tail call). A *tail call* is `Bind { action, args, then: Yield(local) }`.

- **Rule A (tail call in `next`).** `next` reaches a tail call of `a` by a path through `Any`, `OneOf` over a whole type or over a closed set expression, and inlined tail calls, and nothing else. No `If` (so no `require`), `Let`, `Match`, non-tail `Bind`, state-dependent `OneOf` or `Random` on the path. The call's arguments cover the instance's: `self` for `self`; a path binder, each used once, for an argument, where a type binder covers any argument and a set binder covers only a fairness binder over the same closed set; equal constants otherwise. `a = next` passes.
- **Rule B (restriction or union).** Every yielding leaf of `a`'s body is a tail call that passes A or B. Guards, lets and choices on the helper's side are allowed: they only shrink it. This covers `require g; self.process(p)` and `any { self.rsp(p), self.do_rd(p) }`.
- Otherwise VC 5 goes to the solver. Lean side: `run_stepD_any` (`Den.lean:293`) for `Any`, and one lemma each for `OneOf` and inlining [prop].

ewd998's `require i != 0` is inside `system`, not on the path from `next`: rule A.

**Count** [measured, `/tmp/r4/corpus/subaction.py` over `--ir-json` of all 213 corpus models]:

| | models declaring fairness | pass A | pass A or B | instances: A / B / fail |
|---|---|---|---|---|
| all of `spock/specs` | 92 | 68 | 86 | 148 / 26 / 10 |
| the 29 with `refines` | 12 | 9 | 11 | 20 / 7 / 3 |
| … whose spec has fairness | 10 | 7 | 9 | |

- The six failing models: `allocator_implementation/three_clients` (a `next` binder over a state-dependent set; the only one with `refines`), `bcast_folklore` (a non-tail bind under a state-dependent set), and `aba_asyn_byz`, `bcast_byz`, `inner_sequential`, `inner_serial` ("no tail call"; not inspected).
- **The SMT form covers a failure**: VC 5 for `bcast_folklore/four` is proved in 0.45 s; for `dijkstra_mutex/three` (rule B) in 0.39 s [measured, `/tmp/r4/corpus/vc5/`].
- Until ML-L, rules A and B are trusted in mode S.
- Also rejected: an `Inv` too weak to exclude an unreachable state where the helper leaves `next`; and a fairness action that `next` wraps with a frame update, correctly for `HRun`.

### 7.5 The enabledness gap is closed [measured, `/tmp/r4/en/`]

`gap.spock` (reviewer): `nop` requires `!done` and changes nothing; `fairness = [weakly_fair(nop)]`; ranking: one level, helper `nop`, rank 0. `spock check` refutes the fair refinement.

| file | lowering | `spock prove` | `spock check` |
|---|---|---|---|
| `gap.spock` | rev 3: `enabled(self.nop())` | 13/13 proved (**unsound**) | fairness violated |
| `gap4.spock` | rev 4: `enabled(<nop>)` | **16/17: `init` doesn't establish VC 2** | fairness violated |
| `gap4ok.spock` | rev 4, helper `finish`, model `weakly_fair(finish)` | 13/13 proved | ok |

VC 2b is now the SMT image of `enabled (w.HRun k) s`, clause for clause (a run of the action, and a changed view), by the construction `spock check` uses for fairness. Lean agrees: `noop_never_enabled` (`Asm.lean:297`).

### 7.6 Worked target: ewd998 → AsyncTerminationDetection [measured, `/tmp/r4/live/`]

- **Fairness.** Model: `weakly_fair(State::system)`. Spec: `weakly_fair(State::detect_termination)`. Both weak; views are the whole state.
- **Ranking** (user-written): depth 1, helper `system`, rank `round(s) · N + token.pos`. `clean` := all nodes white, token white, `token.q = sum(counter, pos+1, N-1)`; `round = 0` if clean, `1` if no node above `pos` is black, else `2`.
- **Generated** (`gen4.py`): `Q` = `enabled(<detect_termination>)` at `as_td(s)`; `C` = `<detect_termination>` from `as_td(s)` to `as_td(s')`; VC 1; VC 2b with `<system>`; VC 3 with `<system>`; VC 5 in SMT form (rule A also passes). Rev 3's hand-written `lq` and `live_reflect` are gone.

`spock prove gN.spock --model live --no-cache --workers 4 --timeout 10`, `inductive = [type_ok, inv]`, no constraint:

| N | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 12 | 16 |
|---|---|---|---|---|---|---|---|---|---|
| obligations | 313 | 358 | 403 | 448 | 493 | 538 | 628 | 718 | 898 |
| wall, s | 0.49 | 0.52 | 0.51 | 0.51 | 0.52 | 0.60 | 0.68 | 0.69 | 0.87 |

All proved. At N = 4, 161 are consecution and well-definedness, 197 are liveness. All nine files come from one generator run.

Mutants at N = 4, all rejected:

| mutant | fails |
|---|---|
| `guardq`: `Q` lowered by `enabled(detect_termination)` (rev 3's reading) | VC 2 (357/358), at a state where termination is already detected |
| `rankpos`: rank `pos` alone | VC 3 at `initiate_probe` |
| `noq`: `clean` without the `q` clause | VC 3 at `initiate_probe` |
| `noinv`: `inductive` without `inv` | VC 2 and VC 3 |

`guardq` is the reviewer's 421/422 failure, now a regression test: the generated `Q` passes where the guard reading fails.

**From fairness to the property.** `LiveCert.leadsTo` (§7.8) needs three spec-side facts and two pull-backs. In mode S: `terminated` is stable, `terminated ∧ ¬termination_detected` enables `<detect_termination>`, and its step sets `termination_detected` (56/56, 0.18 s); `termination(s) = terminated(as_td(s))` under `Inv` (172/172, 0.32 s). `termination_detected` is a field of the image.

### 7.7 Strong fairness

No SMT obligation mentions "infinitely often"; `lex_core'` consumes it once, in Lean. A strong helper sits at an outer level and need not be enabled there (VC 2a, 2b). A strong spec instance owes VCs 0 to 4 at every `Inv` state.

**New example `sfr`** [measured, `/tmp/r4/sf/`]: a refinement **with a strong spec instance**.

- Spec `sf_spec::main`: `toggle` flips `b`; `fin` needs `b`; `fairness = [strongly_fair(fin)]`.
- Model: adds a counter `n` and a flag `off`. `tick` counts `n` down; `toggle` (at `n = 0`) flips `b` and resets `n`; `finish` needs `b`; `halt` (at `¬b`) sets `off` for good. Fairness: `weakly_fair(tick)`, `weakly_fair(toggle)`, `strongly_fair(finish)`. `Inv`: `off ⇒ ¬b`, `0 ≤ n ≤ 2`.
- Levels: `[(0, none)]` where `done ∨ off`; `[(1, finish)]` where live and `b`; `[(1, finish), (n, tick or toggle)]` where live and `¬b`.

Unlike `sfc`, it exercises a strong spec instance, a `none` region with VC 4, and an inner rank that decreases.

| variant | `spock prove` (VCs 1 to 5, generated `Q`, `C`; VC 0 is immediate) | `spock check` |
|---|---|---|
| `sfr` | 29/29 proved, 0.09 s | ok |
| `haltany`: `halt` also where `b` | VC 4 fails | fairness violated |
| `weakfinish`: `finish` weakly fair | VC 2a fails | fairness violated |
| `norank`: inner rank constant | VC 3 fails at `tick` | ok (the ranking is wrong, not the model) |

**Lean** [measured, `/tmp/r4/lean/Sfr.lean`, 0.9 s, standard axioms]: on a shallow model of `sfr` (24 states), `lvOKl` holds at every `Inv` state and `edgeLex` on every non-`C` step, by `decide`; with `finish` weak, `lvOKl` fails. This checks the level lists against the Lean rule; it is not yet a `LiveCert` over `World.ofIR`.

### 7.8 `liveness` in Lean [measured, `/tmp/r4/lean/T.lean`: 120 lines added to `Asm.lean`, 1.8 s, standard axioms]

```lean
inductive TForm | state (f : FnId) | step (f : FnId) | not (p) | and (p q) | or (p q)
  | implies (p q) | always (p) | eventually (p) | leadsTo (p q)

def atomS (c : Ctx) (f : FnId) (s : Val) : Prop := callFn c f [s] = .ok (.bool true)
def TForm.holds (c : Ctx) : TForm → pred Val       -- over LeslieSim.always / eventually
  | .state f => state_pred (atomS c f) | … 
  | .leadsTo p q => always (tla_implies (p.holds c) (eventually (q.holds c)))

theorem LiveCert.leadsTo (P : LiveCert w) (i : w.I) (tf df : FnId) (T D : Val → Prop)
    (stable : ∀ a b, T a → w.AbsNext a b → T b)
    (en : ∀ a, T a → ¬ D a → enabled (w.ARun i) a)
    (st : ∀ a b, w.ARun i a b → D b)
    (pullT : ∀ s, P.Inv s → atomS w.c tf s → T (w.f s))
    (pullD : ∀ s, P.Inv s → D (w.f s) → atomS w.c df s)
    (e) (he : w.RunBehavior e) (hfair : ∀ k, fairness (w.sf k) (w.HRun k) e) :
    (TForm.leadsTo (.state tf) (.state df)).holds w.c e
```

- `TForm` is the linear fragment of `spock_ir::Temporal` (`lib.rs:763`) with closed atoms. `All`, `Any`, `Branch`, `Past`, `Probability` and atoms with arguments are outside it and are refused.
- An erring atom is false. `spock check` reports an error instead; ML-L adds `okB` obligations for the property's atoms under `Inv` [prop].
- `TForm.ofJson` decodes the IR's JSON. On `ewd998` `four`, `State::liveness` ↦ `leadsTo (state 5) (state 4)`: functions `termination` and `termination_detected` [measured]. Like the IR decoder it is `partial` and outside the kernel, so the generator emits the `TForm` term and `spockcert --ir` compares it [prop]. That comparison is trusted (§4).
- The five hypotheses are Lean facts over the evaluation equations of M2a (the spec's actions included), not `spock prove` results.

### 7.9 Lifting to Lean

The obligations *are* the fields of `LiveCert (World.ofIR prog k .spec)`. Mode S proves SMT versions first, as a fast check. Mode L discharges the fields by the safety pipeline: hypothesis side by M2a's evaluation equations; goal side (enabledness, sub-action) by a run of the helper's program from a supplied witness, which depends on the state (`initiate_probe` at `pos = 0`, else `pass_token(pos)`); arithmetic by §5's tactic (`rk`, `rki`).

## 8. Milestones

Estimates are [guess] unless a measurement is cited.

**M1. ewd998 safety, mode S (about 1 week).**

- Encode F0012 `sum` at fixed N by expansion, with a range VC; port `ewd998.spock`'s `sum`; add models `proof3`..`proof8` without the constraint.
- Split each refinement VC on `f s = f s'`. At N = 8 the non-stutter half takes 0.26 s to over 60 s by z3 seed (rev 3), 2.3 to 7.1 s for the reviewer's seeds [measured r3], so N = 8 does not gate.
- **Exit.** `spock prove specs/ewd998.spock --model proofN --no-cache --workers 4 --timeout 10 --solver z3`: N = 3..6 all proved, each under 5 s wall. N = 7 and 8 reported with the slowest VC. Mutants: `inv` without `p3` yields a CTI; `as_td` with `token.pos == 0` fails init.

**M2a. Shallow Lean pipeline for ewd998 safety, N = 4 and 6 (2 to 3 weeks).**

- `Mode` at load; commit `SafeCert.sound`. A script generates the shallow state, `enc`, and `Inv s := ∃ x, s = enc x ∧ InvSh x`.
- **Proof route**: evaluation equations, by unfolding the evaluator on the IR literal (`initStates`, `successors (enc x)`, `callFn map [enc x]`, and the spec's actions). They give `initNe`, `initOk`, `fOk`, `nextOk` and both directions for `RunNext` and `AbsNext`.
- **Largest unknown, week 1:** whether the `successors` equation goes through by `simp` on a symbolic `x`. Unmeasured. If it fails, M2b's representation layer comes first.
- **Differential run**: `ci/walkdiff.py` in engine mode and `--mode spec`, as in rev 3.
- **Negative test**: `theorem : InvNoP3 x₀ ∧ y₀ ∈ nextSh x₀ ∧ ¬ InvNoP3 y₀` by `decide`, with `x₀`, `y₀` the literal states of the mode-S CTI. `decide` does not search `Int`.
- **Exit.** `lake build` yields `ewd998_n4_unconstrained_refines` with the three standard axioms. Report: generated and hand-written lines, time per equation, per-VC time, total build at N = 4 and 6, **and the share of VCs closed by the default tactic**.

**M2e. `engine_le_spec` (1 to 2 weeks; ungated).** Exit: the lemma and its lift to `RunBehavior`, for the safety conclusion only (§1), and the generator's `definedFree` check.

**ML-S. Liveness, mode S (2 to 3 weeks, after M1).** Rev 3 said 1 to 2; this adds the ranking declaration in the front end, lowering through `action_moves`/`action_to` in both polarities, the VC 5 action, rules A and B, and work on both sides of the ownership split.

- **Exit, required passes**: ewd998 `proofN` with the **generated** `Q` and `C`, N = 3..8, all liveness obligations under 5 s wall each (hand-lowered: at most 0.60 s); `sfr`; the `sfc` port; `gap4ok`; `phantom` `toggles`.
- **Exit, required failures**: `gap.spock`'s ranking (VC 2); the four ewd998 mutants of §7.6, `guardq` included; `sfr`'s three mutants; `sfc`'s weak-only mutant; `phantom` `stuck` (VC 5).
- **Exit, report**: rules A and B over the corpus reproduce §7.4's counts from the implementation, and every model failing both is listed with its VC 5 result.
- Only then does `spock prove` stop reporting `refines …: fairness` as not checked, and only for models with a ranking.

**ML-L. Liveness, mode L (3 to 4 weeks, after M2a).** Rev 3 said 2 to 3; it rests on M2a's unmeasured unfolding and needs the state-dependent witness.

- Commit `L.lean`, `MC.lean`, `LiveCert.three`, `TForm` and `LiveCert.leadsTo` (all exist in scratch).
- **Exit.** `lake build` yields `ewd998_n4_live` with standard axioms, stating: (a) `LiveCert.three`'s conclusion; (b) `(TForm.leadsTo (.state tf) (.state df)).holds c e` for every fair behavior `e`, with `tf`, `df` the IR ids of `termination` and `termination_detected`, and the term checked against the IR property by `spockcert --ir`.
- **Exit, strong instance**: `sfr_live`, a `LiveCert` over `World.ofIR` for `sfr`, concluding `strong_fairness (w.ARun fin)`. It needs a second shallow model and the spec's equations: about 1 week of the estimate. `Sfr.lean` is its ranking half.
- **Exit, negative**: a Lean theorem that `stuck` has no `SubAction`.
- Report per-VC time at N = 4 and 6.

**Stretch, not gating.** `scheduling_allocator/refinement`, the one corpus refinement whose spec has a strong instance [measured, §7.4 script]; `alternating_bit/two_data`, whose safety is `unknown` in mode S [measured r2].

**X1. Every refinement index (days; ungated).** `spockcert --all`, the index loop in `ci/kernel_certs.sh`, kernel files for index 1 of `lock_hs` and `increment_locked` (their certificates pass today, §4).

**M2b. Generic `vcs_sound` and generator (about 3 months).** Gate: Josh reviews M2a's five numbers. Exit: M2a's and ML-L's theorems regenerated with no per-spec proof, and `lock_hs/two_procs` at both indices.

**M3. Every N** and **M5. Corpus**: no exit, by design. M5 reports mode S and mode L outcomes over the 29 models with `refines`, of which 10 refine a fair spec.

## 9. Coverage of finding H2

Rows 2 and 4 are forecasts about unbuilt milestones.

| H2 part | status |
|---|---|
| Theorem about an opaque evaluator | Closed on `main` by the PR 7 merge, not by this plan |
| Kernel evidence has one weak helper and no strong one | **Would be partly closed by ML-L**, which is behind M2a's largest unknown: a kernel-checked fair refinement with a real weak helper on an infinite-state model. Strong fairness would be covered only by `sfr`, a toy; that is not H2's "real WF and SF". An explicit `Kernel/*.lean` certificate with `strong := true` is still missing |
| No ewd840 kernel artifact | **Not covered** |
| Only refinement index 0 | **Would be closed by X1** for explicit certificates; for proof certificates once `theorem all` exists |

H1 (vacuous pass) is covered for proof certificates by §7.4, more strictly than for explicit ones.

## 10. Spike status and risks

- Done [measured]: the Lean meta-theory for safety, liveness, machine closure and the property; ewd998's liveness VCs with generated `Q` and `C`, N = 3..16; a strong spec instance in mode S and on a shallow Lean model; the sub-action rules over the corpus; five VC shapes in Lean.
- Not run: the lowering inside `spock` (measured through surface actions with the same IR); evaluator unfolding on a symbolic state; spec mode on `efdf93b`; `engine_le_spec`; a `LiveCert` over `World.ofIR` for any model.

Risks: one z3 VC decides safety at N ≥ 7. M2a's unfolding. Ranking syntax and lowering cross the front-end ownership in `spock/AGENTS.md`. The `Q` existential in hypotheses was cheap on three specs only.

## 11. Decisions

The reviewer's recommendations are adopted:

1. **Sub-action as the machine-closure obligation: accepted.** Conditions met in this revision: the rule is written down and counted (§7.4). The explicit certificate remains the route for `avoids`.
2. **Order: accepted.** ML-S after M1, ML-L after M2a, both before M2b. `spock prove` reports fairness as not checked until ML-S's exit passes with `gap.spock` rejected.
3. **Strong-fairness exit: accepted.** `sfc` gates a strong helper; `sfr` adds the strong spec instance; `alternating_bit` is not awaited. Neither toy is cited for H2.
4. **M1's gate is N = 3..6.**

Still for Josh:

- **Rule B** (helper-side unfolding): accept it as part of the syntactic rule, or send those 18 models to the solver. Recommended: accept; it is the same containment argument.
- **Liveness in spec mode only** (§1): accept, or add the enabledness-agreement lemma to M2e (not estimated).
- **`scheduling_allocator/refinement`** as the first real strong-spec target after ML-S: stretch (recommended) or gate.
