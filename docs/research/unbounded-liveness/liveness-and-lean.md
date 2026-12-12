# Liveness inference and the Lean side (milestones L2 onward)

- Status: design, **rev 15**, 2026-12-11. **Rev 15 changes this line only** (review 14's items are all in `l1-build.md`); the rev 14 text is `liveness-and-lean-rev14.md`. Rev 14 changed its status line only. **Rev 13 changed no rule: its status line, and three pointers that now name the text instead of `l1-build.md`'s stubs** (§3.3's heading to §14; `plan.md`'s rows for L1-S and IC point here, to §14 and §15; review 12, N-7). L1 is stated as 7 weeks in `l1-build.md` §11; no estimate in this file changes. The rev 12 text is `liveness-and-lean-rev12.md`. **Rev 12 changed nothing in §1 to §13 and appended two sections moved from `l1-build.md`, which keeps a stub for each:** §14, the optional Spacer oracle (L1-S), and §15, the in-house checker track; both are work after L1. The rev 11 text is `liveness-and-lean-rev11.md`. **Rev 11 changed two sentences:** L2's exit names the budget its bakery row runs at and a check time the learner's certificate can meet (§9; review 10, N-7), and §3 step 6 says which limit the learner's rounds ran at. The rev 10 text is `liveness-and-lean-rev10.md`. **Rev 10 changed only what depended on Spacer or on PR 63 being unmerged:** the invariant source of L2 is L1's candidate source, by default the solver-free learner (§2's column (d), §3 steps 4, 6 and 9, §3.3, §4.1, §4.3's row for option C, §8, §10), with one new measurement (§3 step 6); the Lean spike's checkout is `main` (§6) and its check joins wrapped lines (review 9, N-10); three stale references are fixed (review 9, N-7). Ranking synthesis itself is unchanged: predicate abstraction, SCCs and CEGIS. Earlier history: rev 9 changed §6 only ( the checkout is named, the local check fails on a missing `#print axioms` line, `precompileModules` on macOS is a condition; rev 6 added the verdict paragraph at the head of §9; rev 7 added its last three sentences; rev 8 adds one sentence after them, on the worker share, and moves the Lean spike from the repository's CI to the owner's Mac: §6, with the estimates and rows of §5, §9, §10 and §11 that follow from it)). Part of the plan indexed by `plan.md`. Nothing here gates the first build; `l1-build.md` is the L1 specification and stands alone. Measurements are in `evidence.md`.
- Commits: vrai `main` at `dc4667b`, which contains PR 63 (`788249a`); every measurement used PR 63's binary and every Lean claim is read at `788249a` and marked [read] (`formal/Pipeline` did not change between the two commits [impl: `git diff --stat 788249a dc4667b -- formal/Pipeline` is empty]). z3 5.5.0. No Lean toolchain was available. No generic checker, TLC or Apalache is involved.
- Purpose: unbounded liveness by synthesized certificates in the existing `inductive` + `rankings` format, checked by `spock prove` and replayed in Lean. Forms promised: `leads_to`, `eventually`, `always(eventually)` under weak and strong fairness and constraints. `eventually(always(q))` is a later milestone (L4e), not a promise.
- Marking: **[measured]** run for this plan ; **[measured, reviewer]** run by a reviewer, not rerun here. **[impl]** read in the tree. **[read]** Lean read, not compiled. **[prop]** proposed. **[guess]** an estimate. **[lit]** §13.

## 1. Statements and scope

### 1.1 Statements

What exists [read]: `SafeC M` from `SafeCertC M` (`ProofCert.lean:33-70`); `LeadsToFC M P Q` (`Constrained.lean:522`) from `SafeCertC.leadsToFC` (`ProofCert.lean:74-98`); `ConstrainedRefines` (`:503`) from `LiveCertC` (`ProofCert.lean:122-151`). All are about a closed `Model`.

Needed and not in the tree (owners and estimates in §5):

- **S1** a certified leads-to that carries closure and a non-empty `InitC`, and the safety counterpart with a non-empty `InitC`;
- **S2** a model family over unbound constants (`elab` rejects an unbound constant, `Surface/Elab.lean:893-910`);
- **S3** `eventually(q)` and `always(eventually(q))` in `elab` (it reads only `leads_to`, `Elab.lean:1784-1788`);
- **S4** `eventually(always(q))` under per-action fairness and constraints;
- **S5** a refutation checker for `¬LeadsToFC` (an extension of `Lasso.lean` and `LiveRefute.lean`);
- **S6** lexicographic ranks under weak fairness.

Safety (L1) needs S1's safety half and, for models with unbound constants, S2. So a Lean theorem for a model with an unbound constant, safety or liveness, needs three things, none of which has a date: S2 (undecided, D3), F0017's M2b (gated on its owner's review of M2a), and L5 on top of both.

### 1.2 Property forms

| form | reading | certificate | status at `788249a` |
|---|---|---|---|
| invariant `inv` | `SafeC` | `inductive` | [impl] checked by `spock prove`; inference is L1 |
| `leads_to(p, q)` | `U := Reg ∧ ¬q` | `rankings` | [impl] in the lowering (`ranking.rs:276`); Lean statement exists; inference L2 |
| `eventually(q)` | `leads_to(true, q)` | same | [impl] in the lowering (`ranking.rs:279`); no Lean statement (S3); inference L2 |
| `always(eventually(q))` | `leads_to(true, q)` | same | [prop] one arm in `goal` (`ranking.rs:254-283`); no Lean statement (S3) |
| `eventually(always(q))` | `U := true`, `Rec := ¬q` | `ExitRep` with `Rec` | [prop]. `goal` refuses it today: "isn't a fairness condition, a leads_to or an eventually of predicates" [measured, reviewer]. Needs a lowering goal and S4. L4e |
| a spec's fairness under `refines` | `ObU`/`ObRec`/`ObEdge` (`Refine.lean:67-76`) | `LiveCertC.exit` | [impl] for hand-written rankings; inference L4d |
| `all i: T { .. }`, fairness written as a closure over a binder | one ranking per element | F0017 §9: a helper cannot have binders | L4c; until then such models are out of reach |
| nested or branching formulas | | | out of scope; `spock check` |

### 1.3 What "unbounded" means under checked 64-bit integers

- **An integer field is never unbounded.** The unconstrained `bakery2.spock` `proof` model proves 167/167 on `main` (mathematical integers) and fails at PR 63 with `integer overflow (tmp1 = 9223372036854775807)` [measured; r1]. With no theorem that `next` evaluates there is no liveness theorem either.
- "Unbounded" is therefore one of: (1) a **parametric bound**, an unbound constant that bounds the integers through a constraint or assumption (`B ≤ 2^62`), with a proof for every `B` (bakery; `ewd998`'s shape); (2) **unbounded collections** (`Seq`, `Set`, `Map` grow with no overflow VC); (3) **unbound scalar constants** fixed along a behaviour (`drain`). (1) and (3) are defined by an unbound constant, which is what `elab` cannot state today (S2).
- **A constraint changes the liveness statement.** Under constrained enabledness a process whose next step leaves the model is not enabled, so `trying ~> critical` is false at the bound. The goal carries an escape: `leads_to(trying, critical ∨ full)`. `agree` (F0017 VC 6) is `false` for the bakery [measured], correctly: the engine counts the excluded step as enabled. §8 handles the consequences.
- **Two classes of model with an unbound constant** (defined in `l1-build.md` §1). *Data-parametric*: the constant bounds values and the model fixes the number of processes and every key type; cases (1) and (3) above, and the class nuXmv covers. *Process-count*: the constant sizes a key type or a quantifier domain (`type Proc = 1..=N`), as does an unbound type (`type Proc;`). Everything in this file is for the data-parametric class: all six liveness spike models of §3.1 are in it. Process-count models are out of scope for L2 to L6: they need quantified invariants and rankings [lit, 9, 10]. For safety, L1's learner already infers two such models and L1 attempts the class without promising it; the spike PC0 after L1 (`plan.md` §3.2) says how far that goes. No milestone here depends on its result, and nothing here infers a quantified ranking.
- The theorem is about the checked, constrained model; a goal at the bound carries an explicit escape. A statement "reaches `q` or overflows" is not proposed.

### 1.4 What the user still writes

The user writes, and the report lists as inputs: the constraint and the assumption that bound the integers (`b_ok`: `B ≤ 2^62`, chosen so that `B + k` fits); the **escape disjunct** of the goal (`full`, including `tmp1 ≥ B`), which is the human insight in the bakery proof; `deadlock = false` where intended; for collections, the measure is found (`len`) but content invariants are not (§3.3). Inference supplies the invariant, the case split, the ranks and the helpers.

### 1.5 What exists for liveness

- **Rankings [impl].** `rankings = [ranking(target, when(guard, [(rank, helper), ..]), ..)]`, lowered by `spock_types/src/lower/ranking.rs` (685 lines) to the fields of `ExitRep`. VC 5 (sub-action) is owed for **every** fairness condition, helper or not, from states of `inductive` (`ranking.rs:285-335`) [measured].
- **Lean [read].** `fair_exit` (`Fair.lean:103`) is generic in the state type, the step relation and the fairness list; it does not mention `Model`. The only instance is hand-written for N = 4 (`Proofs/Ewd998/Live.lean`, 626 lines). A generic generator is F0017's M2b: gated on the owner's review of M2a, "about 3 months".
- **Corpus [measured, `788249a`, `spock/specs/`, regex counts; L0 replaces them].** 134 files, 223 models, 53 files with `leads_to` or `eventually`. Of the 53: 41 declare an unbound constant [r1]; 12 or 13 have constraints; 45 hold a `Set` or `Map`, 16 a `Seq`, 7 neither; 4 use `strongly_fair`. Fairness conditions: `weakly_fair(next)` 18 times in 14 files, a named action 34 times in 22 files, a closure (most over a binder) 50 times in 23 files. A closure cannot be a helper (F0017 §7), so those 23 files are out of reach of liveness inference before L4c. 30 files have no closure fairness; 8 of those hold no `Set` or `Map`. `inductive` appears in one file of `specs/` (`ewd998.spock`) and in three more model families in the tree (`bench/traits/two_phase_traits`, `examples/stock_ledger`, `examples/natural_stock`).

## 2. Approaches compared

| | (a) liveness-to-safety + Spacer | (b) k-liveness + Spacer | (c) ranking templates alone | (d) **abstraction-guided ranking + an inferred invariant** (L1's candidate source: the learner by default; rev 9 measured it with Spacer) |
|---|---|---|---|---|
| idea | a fair loop on a shadow copy is a safety violation [lit, 1] | bound the fair rounds while pending by k [lit, 2, 3] | template rank by CEGIS or Farkas [lit, 5, 6] | SCCs of a predicate abstraction give helpers and levels; a linear rank only inside an SCC |
| sound as a proof | finite state only; needs well-founded relations otherwise [lit, 4] | yes | yes (VCs checked) | yes (VCs checked) |
| terminates | finite state | only if a k exists | fixed template | each round ends; rounds bounded; then `unknown` |
| counterexample | a lasso, when one exists | by a separate BMC | by a separate BMC | by BMC to a dead pending node, or a lasso |
| certificate | invariant of a product | invariant of a product + k | `rankings` | `rankings` + `inductive` |
| existing Lean theorem applies | no | no (needs "bounded rounds ⟹ `LeadsToFC`") | yes, `ExitRep` | yes, `ExitRep` |
| readable | no | partly | yes | yes after coarsening (L3) |
| build cost [guess] | 4 wk | 3 wk + Lean 3 wk | 3 wk | 13 wk for L2, L3, L4a, L6 on top of L1 |
| measured on the bakery | not run | minimal k is **8**; Spacer gave no answer at k = 8 in 540 s [r1] | part of (d) | 39 s + 10 to 14 s check; the invariant by Spacer 8.0 s, by the learner 103 s (§3 step 6) |

Limits of this comparison:

- A bound exists for the bakery and it is 8 [measured, reviewer: explicit enumeration of the monitor of `klive.py` gives the greatest counter value 5, 7, 8, 8, 8, 8 at `B` = 2, 3, 4, 6, 10, 20]. The bakery result for (b) is Spacer's cost on the product system (no answer in 540 s at k = 8), not the absence of a bound.
- (b) and (d) get counterexamples from the same BMC.
- The comparison is not like for like: (d) was given the type invariant, the finite fields and a measure; (b) got a naive monitor with an integer counter and one query per k. An incremental IC3 (nuXmv) would do better [guess]; not available.
- The bakery proof uses helpers only: its `rank` is the constants 0 to 15, all 23 classes come from helpers, CEGIS is never called. Abstraction combined with a numeric rank is shown only on `drain`, `twophase` and `queue`; the claim that (b) cannot prove waits that depend on an unbound value rests on those three small models.
- (b) stays as a cross-check (L6), not as the prover. It needs a safety prover for a product system; the one measured is Spacer, which gave no answer on the bakery at k = 8. L6 therefore uses L1's candidate source, not measured on a product, and falls to L1-S (`plan.md` §3) only if that proves too weak.

## 3. Liveness inference

Input: a model with `init`, `next`, fairness, constraints and one property `leads_to(p, q)`. Output: a certificate, a behaviour, or `unknown`. Steps 1 to 6 are implemented for weak fairness in the spike (`absrank.py`, `emit.py`, 400 lines of Python on hand-encoded transition systems); the rest is [prop].

1. **Branches** from the encoder. A step into the model is `g_b(s) ∧ C(t_b(s))`; `Enabled a` is the disjunction over `a`'s branches (constrained, `Fair.onC`).
2. **Predicates.** Atoms of guards, of `C(t_b(s))`, of `p`, `q`, closed under one weakest-precondition round; finite-typed fields stay concrete. For each strongly fair `a`, `Enabled a` itself is a predicate, so that every abstract node is uniformly enabled or disabled for it (`LevelOK` needs that). Where `Enabled a` hides an existential (`any x in set`) it stays one opaque predicate; a node the solver cannot decide makes the result `unknown`.
3. **Abstract graph** by All-SAT per branch; the pending region `U` is the closure of `p ∧ ¬q` under steps that avoid `q`. Bakery: 11 predicates, 184 states, 87 pending, 4,499 solver calls, 11 s [measured].
4. **Decomposition.** SCCs of `U`, sinks first. Per SCC: a *weak helper* (a weakly fair action enabled throughout with no step inside), else a *linear rank* by CEGIS for an action enabled throughout, else the *strong-fairness recursion* (remove the nodes where a strongly fair action with no inside step is enabled; recurse with one more level; not spiked), else a *dead node* (step 7), else refine (one more precondition round, the atoms of the inferred invariant, `hints = [..]`) up to `--infer-rounds`, then `unknown` with the abstract cycle. Rank coefficients are limited to {-1, 0, 1} on a field bounded only by 2^62 and to a larger box only where an invariant bounds the product inside i64.
5. **Certificate.** One `fn rank(self) -> Int` and one case per helper. Not one `when` case per class: 23 cases exhaust memory in `spock prove` (87 MB, 890 MB, 3.8 GB at 4, 8, 12 cases [measured, reviewer]).
6. **Invariant: from L1's candidate source, by default the learner.** The ranking's VCs are obligations of the certificate that `spock prove` produces once the `rankings` are in the model, so they are among "the model's obligations" that L1's Houdini fixpoint must close (`l1-build.md` §2, step 6): no separate query set and no Horn system. The abstraction's predicates join the learner's vocabulary as phase facts [prop; the measurement below did not need them]. **Measured for rev 10 on the bakery** (`spikes/live_tt.spock`: the ranking certificate with `inferred_inv = true`; 141/161 as written, 20 obligations fail): the learner's tier-2 fixpoint, the same 157 candidates it finds for safety alone, closes all of them, **3885/3885, `rankings certify State::starvation_free`, for unbound `B`** [measured twice on the fixpoint file, 16.0 and 16.5 s]. Cost: 102.9 s to the fixpoint and 12,483 round obligations, above L1's default 60 s, because each round re-proves the ranking VCs (10 to 17 s a round, at the rounds' 2 s limit per obligation, `l1-build.md` §2 step 6). **L2's exit therefore runs this row at `--infer-timeout 240`** (§9). The spike then failed to write its certificate (`live_tt.spock` already declares `fn inferred_inv`, and the spike adds a second one), so what proved is the fixpoint file with 157 conjuncts, not a minimised certificate in the plan's form (`evidence.md` §19.6). For comparison, rev 9 with Spacer: the 18 failing VCs plus safety solve in 8.0 s, 31 conjuncts, re-checked 1305/1305 in 10.9 s [measured]. So L2 does not depend on Spacer for this model, at five times the time. Fallbacks when the fixpoint is too weak: the abstract reachable set as cubes; `--oracle=spacer` where L1-S exists.
7. **Refutation.** BMC from `init` to a dead pending node, or an abstract fair cycle concretised as a lasso. A behaviour is reported only when concrete. **Limit:** where a violating fair behaviour never repeats a state (a queue that is never closed), no lasso exists and the answer is `unknown`, never `violated`; a recurrence-set certificate is the known remedy and is not planned.
8. **Trigger unreachable.** If the abstraction shows no `p ∧ ¬q` state, emit the ranking `[(0, none)]`, whose VC is `Inv ⇒ ¬(p ∧ ¬q)` (F0017 §7, `none` [impl]). `spock prove` checks it; the verdict says `holds because the trigger is unreachable`. When the witness of §4 option B(ii) exercises the trigger for one value of the constants only, the **summary line** says `trigger exercised at B = 2 only`.
9. **Check** with plain `spock prove`, through L1's re-check (`l1-build.md` §2, step 7), which is the same for every candidate source.

Termination: 2^|predicates| abstract states under a budget; a finite coefficient box; bounded rounds; solver timeouts.

### 3.1 Spike models and results

All [measured], 4 cores, z3 5.5.0, wall clock; ranges are over the runs named in `spikes/results.txt`.

| model | state; fairness; property | synthesis | `spock prove` on the emitted file |
|---|---|---|---|
| `bakery` | 2 enum pcs, 4 `Nat`, 2 `Bool`; constraint `num ≤ B`; WF `p1`, WF `p2`; `leads_to(trying1, cs1 ∨ full)` | proved, 37.5 to 39.2 s; 23 classes, helpers only | **330/330**, 10 to 14 s (6 runs incl. r1); `agree: false` |
| `bakery`, real-encoder invariant | same certificate, `inductive` from `chc_real.py` | Spacer 8.0 s, 31 conjuncts | **1305/1305**, 10.9 s |
| `unfair` | WF `p1` only | violated, 13.5 s: 6 states then stutters, `B = 2` | `spock check`, `B = 3`: violated |
| `drain` | `x` from unbound `N`; WF `work`; `eventually(x == 0)` | proved, 1.0 s; rank `x + 1` | 22/22, 0.16 s |
| `twophase` | grows while `on`, then drains; `x ≤ B` | proved, 1.2 s; 11 classes | 41/41, 0.70 s |
| `queue` | `Seq<Bool>`, `len ≤ B`; WF `close`, WF `consume` | proved, 1.2 s; 11 classes; emitted (`queue_live.spock`) | **31/31**, 0.5 s (3 runs). A first emission was rejected at VC 3 (it fails only at `B = 1`): the printer wrote `len(tail q)` as `len q` |
| `nested` | needs the rank `(x, y)` | unknown, 0.9 s | n/a |

Mutants of the shipped bakery certificate (`mut2_*.spock`): helpers swapped, rejected at VC 2; one rank raised by 3, rejected at VC 3; one invariant conjunct dropped, rejected at consecution and VC 3 [measured]. `queue.spock` `lex`, `flat`, `packed` are hand-written and are the evidence for finding 1 below only.

### 3.2 Findings

1. **`ExitRep` cannot express `ω·k` ranks under weak fairness alone**: a level before the last must carry a strongly fair helper that is not enabled (`LevelOK`, `Fair.lean:57-62` [read; r1 agrees]). `flat` fails at VC 3; `lex` proves only with `strongly_fair(never)` **and** `never` added to `next` (`next_never`), two changes to the model's text. §7.
2. With a parametric bound the rank can be packed below `B`; packing two unbounded components overflows.
3. Case count: step 5.
4. `spock check` evaluates `inductive`, also at successors the constraints exclude (`compile.rs:504`), and partial-order reduction counts every field an `inductive` predicate reads as observable (`por.rs:82-87` [impl, r1]). This is why certificates live outside the spec tree (`l1-build.md` §6).
5. Readability: 21 to 31 invariant conjuncts against 8 by hand; 23 rank classes where a person writes about 6. L3.
6. The CTI printer shows a `Seq` state that is not the solver's (`q = [true]` for a VC whose violation needs a long sequence; seen again on the `queue` rejection, which fails only at `B = 1`). Fixed in L1, since inferred output is read through CTIs.

### 3.3 Spacer on Spock's encoding (rev 9's measurements; evidence for the optional oracle, §14)

L2 does not use Spacer by default (§3 step 6). The table stays because it is what L1-S would start from, and because its `Seq` rows explain why the learner, which never writes a Horn file, is not stopped by `Seq` state.

| encoding | query | result | source |
|---|---|---|---|
| the encoder's own: record datatype over enum datatype, `typeok`, i64 hypotheses, constraint at both ends | bakery safety: mutex + 2 bounds VCs; 1 init rule, 12 branch rules | 3.8, 3.9, 3.9 s; 21 conjuncts | [measured], `chc_real.py` |
| the same | plus the 18 ranking VCs that need an invariant | 8.0 s (1 run); 31 conjuncts | [measured] |
| hand encodings of the same safety query | integers flattened 5.9 s; enum datatype flattened 16.2 s; record 0.2 s | a factor of 80 between encodings, one run each | [measured, reviewer] |
| the encoder's own, `Map` and `Set` state keyed by a bound type | 10 earn-list models in 5 files, `counters_safe` | validated answers, printed and re-checked | [measured], `evidence.md` §2 |
| `Seq` in the state, the encoder's own sort `(Seq T)` | `queue_safe`, `lamport_mutex`, `stale_shrink` | z3 5.5.0 rejects the file under `(set-logic HORN)`: `unknown sort 'Seq'` | [measured] |
| `Seq`, hand encoding of the length only | | 0.1 s | [measured] |
| `Seq`, content of elements | | timeout in both modes | given to the first spike |
| set cardinality; recursive `fn` | | not encoded (`encode.rs`: `len` only against 0, 1, 2; recursion rejected) | [impl] |

## 4. Certificates, trust, machine closure

### 4.1 What is trusted, per milestone

```
spock prove --infer  (untrusted search)                    checked by
  learner (or the oracle) ->  fn inferred_inv   ->  inductive     initiation, consecution, bounds VCs
  abstraction, SCC, CEGIS ->  fn rank, guards   ->  rankings      VC 0-5 of F0017 §7, stay
  BMC                     ->  behaviour         ->  replay        engine semantics
                                   |
            mode S: spock prove, z3 on the lowered VCs        mode L: Lean kernel on elab's model
```

| milestone | who checks the certificate | trusted | not trusted | verdict wording (D6) |
|---|---|---|---|---|
| today, hand-written `inductive`/`rankings` | z3 (mode S) | parser and type checker, lowering (`spock_types`), `spock_smt` encoder, z3 | the author | `proved N/N obligations` |
| L1 to L4, inferred | z3 (mode S), the same run | the same four, plus the new checks themselves: the NV0 obligation, the comparison of `--infer-check` (that the file proved is the writer's output for the live source), and, under option C, the one-step closure VC | the learner (vocabulary, tables, the engine's sample, Houdini, the minimiser), abstraction, CEGIS; under `--oracle=spacer` also Spacer, the Horn system and its term rewrites, the clause validator (a filter: it cannot make a verdict), the answer reader and printer | `proved N/N obligations` + `note: checked by z3 only; not replayed in Lean`; under D6 = W2: `smt-checked N/N obligations; not replayed in Lean` |
| L5, inferred or hand-written | Lean kernel (mode L) | `elab` as the meaning of the file; that the `File` literal is the source's tree; the kernel | all of the above, and the lowering, the encoder and z3 | `proved (Lean)` |
| counterexamples, all milestones | replay by the engine's semantics | the engine's evaluator | BMC | `violated`, with the behaviour |

- The standing decision is that certificates are checked in Lean, not trusted from solvers. **Through L4 this plan does not meet it**: every positive verdict is a z3 verdict on VCs produced by an unverified lowering. The search adds nothing to the trusted base; it does not remove the existing mode-S trust either. The wording says so on every line and in `--json` (`"trust": "smt"`); the wording itself is D6.
- Mode L for an inferred certificate needs S1 to S3, and for any model but `four` it needs F0017's M2b. An inferred certificate is also larger (21 to 35 conjuncts, a 23-way rank, against `four`'s 3 conjuncts and one rank term); M2a measured 0.1 to 0.28 s per VC growing with term size. L3 is therefore also a Lean milestone.

### 4.2 Three ways a `proved` can be about nothing

`LeadsToFC M P Q` is `∀ σ, M.FairBehaviorC σ → ..` (`Constrained.lean:522-524` [read]). It is true of a model with no fair behaviour. `SafeCertC.leadsToFC` has no closure hypothesis; closure is a conjunct only of `ConstrainedRefines`.

- **V1, no initial state in the model.** `c2.spock`: `init` sets `x = N`; the constraint is `x > N`; `inductive = [State::no]` with `no := false`; property `eventually(false)`. PR 63: `proved 12/12 obligations; rankings certify State::drains; sub-actions of next: weakly_fair(State::work) (rule A); agree: true` [measured; r1]. Every VC holds because `Init ∧ C` is empty.
- **V2, fairness does safety's work.** A fairness condition on an action that is not a step of `next`, enabled where the model would otherwise wait forever. `spikes/v2_ghost.spock`: `next` may stay at `A` or go to `B`; `ghost` is enabled at `A` and is not in `next`; under `weakly_fair(ghost)` every behaviour that stays at `A` is unfair, so `eventually(at B)` holds with helper `ghost`, though no step of the model forces it. Every ranking VC proves (7 of 8 obligations); the only failure is VC 5 [measured]. A fair behaviour exists (go to `B`), so "some fair behaviour exists" does not catch this.
- **V3, the trigger never happens**: no reachable `p ∧ ¬q` state.

**NV0 blocks V1 under every option** and is part of L1 (`l1-build.md` §4): for every admitted value of the unbound constants, some initial state satisfies the constraints. In Lean it is the field `init_ne` of S1.

### 4.3 Options for closure (decision D2, needed at L2)

| | A. sub-action restriction | B. a nonvacuity proof per model | C. closure as an obligation the inferred invariant discharges | N. no obligation (report only) |
|---|---|---|---|---|
| what is required | every step of every fairness action, from a state of the invariant, is a step of `next` (Abadi-Lamport [lit, 12]; F0017's standing choice for refinement). Rule A/B syntactically, else VC 5 by the solver | a theorem "the certified property is not vacuous", in the manner of `fourNonvacuous` (note below) | `SubAction M.NextC M.FairnessC Inv` as stated in `Closure.lean:37`: wherever a fairness action is enabled into the model at a state of `Inv`, **one** of its steps into the model is a step of `next`. The VC joins the Horn system, so Spacer strengthens `Inv` until it holds | nothing; the report prints whether rule A holds |
| what the theorem then says | `LeadsToFC ∧ MachineClosedC` (every finite behaviour of the constrained system extends to a fair one), by `subActionC_of_steps` and `fair_extends` [read]; with NV0 also `∃ σ, FairBehaviorC σ` | (i) `∃ σ, FairBehaviorC σ`; or (ii) a fair behaviour through a `p ∧ ¬q` state; or (iii) `MachineClosedC` itself | the same as A; the hypothesis is weaker | `LeadsToFC` only |
| blocks V1 (`c2`) | **no** [measured: 12/12, rule A]. Only with NV0 | yes: (i) needs an initial state in the model, which is NV0 | no. Only with NV0 | no |
| blocks V2 | yes | (i) **no** (the example has a fair behaviour); (ii) no; (iii) yes, but then it is A or C | yes | no |
| blocks V3 | no | (ii) yes | no | no |
| cost on an unbounded model | one VC per fairness branch, no witness, no enumeration; [impl] in mode S today | a witness without enumeration: an initial state as a term in the constants, then either A/C to extend it, or an explicit lasso. A lasso exists for one value of the constants and does not exist where fair behaviours never repeat a state (unconstrained `queue`) | A's VC plus, when a fair action is not syntactically inside `next`, a choice of the witnessing branch (try the branch itself first, then each branch of `next`) | none |
| what it rejects | a machine-closed model whose fair action has a step outside `next` at a state of the invariant: F0017's `phantom` `avoids`; r1's `a.spock` (`ghost` requires `x > 5`): "is a sub-action of next is not inductive" [measured] | nothing that has a witness | fewer than A: a fair action never enabled outside `next` on the invariant passes. `mc_ghost_weak.spock` (`ghost` requires `x > N`) fails VC 5 under the invariant inferred for the ranking alone and proves 27/27 once the invariant has `x ≤ N` [measured] | nothing |
| `--infer` when it fails | `unknown: fairness F is not a sub-action of next` (exit 15), never `proved`; the model stays with `spock check` | `unknown: no nonvacuity witness` | as A, after the candidate source has tried to strengthen | prints a warning |

Note on `fourNonvacuous` [read, `Proofs/Ewd998/Live.lean:596-604`, `Constrained.lean:549-556`]: it states that one fair behaviour of the constrained `four` exists whose image is a fair behaviour of the spec, and proves it from the machine closure the sub-action rule already gave plus one initial state taken from the enumerated list of 1,024. It is not a second route to closure, it does not exclude V2 or V3, and its witness comes from an enumeration an unbounded model does not have; the unbounded analogue of that witness is NV0's.

**Recommendation [prop]: NV0 + C, with a B(ii) witness printed in the report.** C is A wherever A holds (rule A and rule B imply it; all four emitted spike certificates pass by rule A), it is the hypothesis the Lean theorem `fair_extends` takes, and inference can aim at it: the closure VC is one more obligation for the fixpoint to close. The B(ii) witness is a BMC behaviour to a `p ∧ ¬q` state, printed as "the property is exercised at `B = 2` by: ..", stated as holding for that one value of the constants. It is a report line, not part of the theorem. If the owner prefers the restriction F0017 already fixed for refinement, A + NV0 costs nothing more and rejects two known models. N leaves V2 proved and is not recommended. Whichever is chosen applies to `spock prove` on hand-written rankings too. Until L2, today's VC 5 keeps running.

## 5. Statements needed in `formal/Pipeline` (none compiled)

Owner of the statements: the `formal/Pipeline` thread (F0017 §10). LS0a and LS0b (§6) are done by this plan's implementer on the owner's Mac, in a separate package that edits no existing file and is not pushed, and reviewed by that thread. Estimates are [guess].

| | statement | change | estimate |
|---|---|---|---|
| S1 | `LeadsCertC M P Q`: `SafeCertC` + `Reg`, `enter`, `stay`, `exit` + **`sub : SubAction M.NextC M.FairnessC Inv`** + **`init_ne : ∃ s, M.InitC s`**; `sound : LeadsToFC M P Q ∧ MachineClosedC M ∧ ∃ σ, M.FairBehaviorC σ`. Safety half: `SafeCertC.sound_ne : SafeCertC M → (∃ s, M.InitC s) → SafeC M ∧ ∃ s, Reachable M.InitC M.NextC s` | new, about 60 lines; composes `leadsToFC` (`ProofCert.lean:74`), `machineClosedC_of_subActionC`, `reach`, `safeC`, `Reachable.init` (`TypedTLA/Inductive.lean:857`); the last three lines of `sound` are `ConstrainedRefines.nonvacuous`'s proof (`Constrained.lean:553-556`). Sketch with both halves: `spikes/LeadsCert.lean.txt` (not compiled) | LS0a: 0.5 to 1 day, on the owner's Mac (§6) |
| S2 | a model family over unbound constants: `∀ c, A c → CertifiedLeadsTo (M c) (P c) (Q c)`, and `∀ c, A c → CertifiedSafe (M c)` | `elab` inlines a bound constant (`Elab.lean:186`, `:893`) and throws on an unbound one; needs elaboration with constants as parameters and a commutation lemma. F0017 §9: "M3, every N: no exit" | 2 to 3 weeks; decided on LS0b's report |
| S3 | `eventually(q)`, `always(eventually(q))` read by `elab` as `leads_to(true, q)` | `Elabd.leads` (`Elab.lean:1784-1788`) | 3 days |
| S4 | `eventually(always(q))` under per-action fairness and constraints | new statement on `fair_exit`; a `goal` arm in `ranking.rs` | 1 week Lean, 3 days Rust; L4e |
| S5 | refutation: `refuteLeadsC M P Q l = true → ¬ LeadsToFC M P Q` | an extension, not a new checker. `Lasso.fairBehavior_iff` (`Lasso.lean:148`) is generic in the initial predicate, the step relation and the fairness list, so it applies at `M.InitC`, `M.NextC`, `M.FairnessC` as it stands; `LiveRefute.lean` has `fairB`, `fairLassoB`, `refuteLeads`, `refuteLeads_sound : ¬ LeadsTo M P Q` for the unconstrained model. New: `fairBC` (enabledness decided on `succsC`, `Constrained.lean:297`), `fairLassoBC_iff`, and `refuteLeadsC` without the `WF(next)` leg that `LeadsTo` assumes and `LeadsToFC` does not. A lasso is for one value of the constants, so S5 does not need S2. A stuttering end is the one-state cycle `head = s, tail = []` | 3 to 4 days |
| S6 | lexicographic ranks under weak fairness | §7: the lemma and the variants of the two consumers that fix `fair := M.FairnessC` | 4 to 5 days, or `Tag.pass` 1 to 1.5 weeks; D5 |
| M2b | a generator from the certificate in the source to the `SafeCertC`/`LeadsCertC` term | F0017's, gated on the owner's review of M2a, "about 3 months" | F0017's |

L5 (Lean replay of inferred certificates) is M2b plus S1 to S3, plus about 4 weeks for terms `four` does not have (`if` chains in ranks, enum-keyed splits, `Seq` length, the quantified conjuncts `all p: T { .. }` that L1 prints for atoms) [guess]. It cannot start before M2b's gate.

What the theorems cover: S1 to S6 are statements about `elab`'s model of the emitted file, the file `spock prove` checked. That the emitted file is the source's model with the certificate added is established outside Lean by `--infer-check`'s byte comparison (`l1-build.md` §6); in mode L the same comparison makes the `File` literal the source's tree.

## 6. The Lean spike runs on the owner's Mac (LS0a, LS0b)

Owner direction (rev 8): the spike is built with a local Lean toolchain on the owner's Mac, which the implementer's session drives remotely. It is not built in vrai's GitHub CI. Rev 7's arrangement (a branch `spike/leadscert`, a workflow `leadscert.yml`, decision D12 for the push) is withdrawn: the plan adds no workflow, pushes no branch, and asks for no permission.

**Arrangement [prop; nothing here was run].**

- *Toolchain.* `elan` on the Mac, with the version `formal/Pipeline/lean-toolchain` pins (`leanprover/lean4:v4.36.0` [impl]); `lake` selects it from that file. If the version is not installed yet, elan fetches it at the first `lake build`; that is the only download, it happens on the Mac, and it is the owner's to allow.
- *Files.* In a working copy of vrai on the Mac **at `main`, commit `dc4667b` or later** (PR 63 is merged, so `formal/Pipeline/Pipeline/ProofCert.lean` is on `main` [impl at `dc4667b`]; rev 9 needed PR 63's branch), a Lake package `formal/LeadsCertSpike/` (`lakefile.toml` with `[[require]] name = "Pipeline"`, `path = "../Pipeline"`; the same `lean-toolchain`) holding `LeadsCertSpike/LeadsCert.lean` (S1; the sketch is `spikes/LeadsCert.lean.txt`) and later `LeadsCertSpike/Drain.lean`. It is an untracked directory: no existing file is edited, nothing is committed and nothing is pushed. A package beside `formal/Pipeline` keeps the spike out of that package's module list; Lake builds only the modules `Pipeline.ProofCert` imports [read].
- *A round.* `lake build` in the package, then the check of `spikes/rev10/leadscert_local.sh.txt N`, `N` being the number of exit theorems (4 for LS0a, 5 with LS0b's). It elaborates each spike file again with `lake env lean`, so that the `#print axioms` output is produced in that run and not taken from a build that replays nothing, and it fails on `sorry`, on any axiom outside `propext`, `Classical.choice`, `Quot.sound`, **and when the number of `#print axioms` results is not `N`**: a log with no such line is a failure, not a pass. Lean wraps a long message, so the rev 10 script joins continuation lines before it matches; rev 9's failed, in the safe direction, on a wrapped `depends on axioms: [..]` (review 9, N-10). The script's logic was run here on stand-in logs, the wrapped one included (`evidence.md` §2.10, §20); no Lean was run.
- *Cost per round [guess].* The first build compiles the import closure of `ProofCert` on the Mac: 10 to 25 minutes, not measured; neither is its memory (the comment in `pipeline.yml` gives about 6 GB at the peak of the full `formal/Pipeline` build [impl]). Later rounds recompile the spike's own files: seconds to about 2 minutes, against 3 to 6 minutes for a CI round trip. Feedback is the compiler's diagnostics with goal states (`lake env lean FILE`), not a build log read after the fact, so proofs can be developed tactic by tactic. The estimates below are shorter than rev 7's for these two reasons.

**Conditions, stated because the result depends on them.**

- *The Mac must be awake and reachable* for every working session: a machine that sleeps or goes offline stops the spike until it is back. Nothing is lost (the files are on its disk), and nothing in L1 waits for it.
- *The result is single-machine until it lands.* A green local build is evidence from one machine, one OS and one toolchain installation; no CI run reproduces it and no commit carries it. Each exit therefore records the vrai commit, `lean --version`, the build log, the `#print axioms` output and the wall time, and copies the `.lean` files into this plan's `spikes/lean/`, so the evidence does not live only on the Mac.
- *`precompileModules` on macOS.* `formal/Pipeline/lakefile.toml` sets `precompileModules = true` [impl], so the first build on the Mac also compiles and links a shared library per module of the import closure, a path the Linux CI never takes on Darwin. It needs a working C toolchain on the Mac (the Xcode command line tools); whether it links there, and what it adds to the first build's time, is not measured. If it does not link, LS0a reports that as its first finding; the spike's own package does not set the option.
- *CI checks the proof only when it lands in `formal/Pipeline`.* That is S1's landing (D3, the `formal/Pipeline` thread's work), by a PR: the existing `pipeline.yml` runs on every push that touches `formal/Pipeline/**` [impl], so it runs on the PR's branch with no change to any workflow. Until then every statement of this plan about LS0a or LS0b says "checked on one machine".

| | what | exit | estimate [guess] | relation to the Rust work |
|---|---|---|---|---|
| **LS0a** | `LeadsCert.lean` compiles: S1 with both halves, `sound`, `sound_ne`, and the family statements `ParamLeadsToFC.of_certs`, `ParamSafe.of_certs` | a local `lake build` with no `sorry` and the three axioms only; the record above; the list of repairs to the sketch | 0.5 to 1 day (rev 7: 1 to 2 days at 5 to 10 CI rounds) | beside L1; gates nothing in L1 |
| **LS0b** | `drain`'s inferred certificate (`drain_live.spock`: rank `x + 1`, helper `work`, 2 conjuncts) as a kernel-checked `∀ N, N ≤ 2^62 → ..`: first on a hand-written transition system through `fair_exit` (an `ExitRep` with `level` and `step` proved by hand, arithmetic on `Nat`), then through `Model`/`Val` if S2's shape allows | the theorem checks locally with the three axioms and the build time is reported; or a written list of what blocked it | 3 to 5 days (rev 7: 1 to 1.5 weeks at log-only turnaround); the proof work, not the round trip, is what remains | **gate for L2**: L2's Rust work beyond design does not start until LS0b reports. If blocked, the certificate format is revisited first |

If the Mac is not available, LS0a and LS0b do not start, L1 is unaffected, and L2 has no Lean evidence behind its certificate format; the spike is not moved to CI without a new owner decision. LS0b's first theorem is about a hand-written transition system, not about `elab`'s model of an emitted file, so it is evidence for the certificate format and does not meet "theorems cover what Spock produces"; that needs S2, M2b and L5 (§1.1).

## 7. Lexicographic ranks under weak fairness (decision D5, needed at L4a)

`queue` without a bound and `nested` need a rank above every natural number; `ExitRep` gives weak fairness one level (§3.2 finding 1). Two ways, both [read, not compiled]:

- **Lemma route.** An `ExitRep` over `fair ++ [⟨true, fun _ _ => False⟩]` yields `fair_exit`'s conclusion for `fair`, because strong fairness of an action that is never enabled holds of every behaviour. No change to `Tag`, `LevelOK`, `Refine.lean` or any existing proof; the lowering maps the surface form `(rank, pass)` to a level tagged with the appended condition. The two consumers fix the list: `SafeCertC.leadsToFC` takes an `ExitRep M.NextC M.FairnessC ..` (`ProofCert.lean:78-80`) and `LiveCertC.exit` likewise (`:123-124`), so the route also needs `leadsToFC'` and a `LiveCertC'` over `M.FairnessC ++ [never]`, each a copy of the existing proof with the padded `fair_exit` (or both generalised over the exit hypothesis). 4 to 5 days in all.
- **`Tag.pass`.** A third constructor with `LevelOK: | .pass => d + 1 < r.length`. It reaches `Refine.lean`, which matches on `Tag` in `tagOf` and in the enumerating checkers and their proofs (`:134-136`, `:198`, `:208`, `:217`, `:293` [read, r1]). 1 to 1.5 weeks.

Recommended: the lemma route. Either removes the need for `strongly_fair(never)` and `next_never` in the model's text.

Design note of L2, no Lean change [prop]: a ranking whose every case is guarded takes `Reg :=` the disjunction of its guards, with `enter` (`p ∧ ¬q ⇒` some guard) in place of today's `Reg := p`. `leadsToFC` already takes any `Reg`. Without it only a `p` that is stable until `q` can be ranked.

## 8. `spock prove` against `spock check` under constraints (decision D7, needed at L2)

The two commands read enabledness under constraints differently (F0017 §3): the theorem counts a step that leaves the model as not enabled; the engine counts it as enabled. `agree` reports whether that matters, and it is `false` on the bakery. On the bakery without the escape, `leads_to(trying, pc1 == Cs)`: `spock check` at `B = 3` answers `ok, 201 distinct states`; the constrained reading is `VIOLATED`, a 6-state behaviour at `B = 1` that ends with `p2` at `Write` and its step excluded [measured, reviewer]. Both are right for their reading.

- **`spock check` is an oracle for liveness inference only on models where `agree` proves.** Where `agree` is `false` the oracle is a test-only enumerator of the constrained reading (a 200-line Rust test helper over the engine's successor function); F0017 §9 says no enumerating checker concludes `LeadsToFC`, so this is new and is costed in L2 (3 days).
- **Reporting a disagreement.** When `--infer` finds a liveness violation on a model with `agree: false`, the report says `violated under constrained enabledness; spock check reads enabledness without the constraints and may report ok`, names the state and the action whose only step is excluded, prints the behaviour in `spock check`'s trace format with the last line `then stutters: no fair action has a step into the model`, and exits 13. `--json` carries `"enabledness": "constrained", "agree": false`. Default: exit 13 with the note; a distinct exit code is the alternative (D7).

Constraints and checked integers in the ranking VCs: steps are steps into the model, enabledness is constrained, `Inv := C ∧ I`; the encoder's consecution VC carries `C` at both ends [measured]. Bounds VCs are obligations the invariant must close, so the candidate source must find the bound (`tmp1 ≤ B` on the bakery: found by Spacer in rev 9 and by the learner's hull in rev 10 [measured]).

## 9. Milestones after L1

Estimates are [guess]. Each decision is attached to the milestone that needs it.

**Verdicts from L2 on follow L1's rule** (`l1-build.md` §2.3): an inferred certificate is counted when the ordinary prover returns `ProveOutcome::Proved`, and the run is then graded by today's `proof_verdict`. A liveness certificate changes the `unchecked` list and nothing else: `prove_unchecked` (`spock_report/src/smt.rs:50` [impl]) drops a temporal property that the model's rankings certify, which they do only when every obligation is proved. So at L2 `coffee_can`'s `eventually_terminates` can leave the list, where L1 leaves it unchecked [measured: exit 15 today]. `deadlock` stays unchecked by `spock prove` at every milestone: a model that checks deadlock freedom exits 15 with the warning line however much is certified. Exits of L2 and later count by outcome and list `unchecked`, as L1's do. The converse holds for a liveness proof that does not go through: rankings certify nothing unless every obligation is proved, so the ranked properties are in `unchecked` and a failed or vacuous run is graded 15, not 1 [measured on `c2` with contradictory assumptions: raw 10, graded 15, `evidence.md` §2.8]. Outcomes are read from `inferred.outcome` and `inferred.reason.kind` in `--json` (`l1-build.md` §5); L2 adds reasons to that enum and no carrier. L2's search runs inside L1's budget for a model's worker share `w` (`l1-build.md` §2.1: the lane's share, 1 for every model of a directory run on 4 cores); the liveness timings in this file were taken one model at a time and say nothing about `w = 1`.

| milestone | content | exit | needs |
|---|---|---|---|
| **LS0a** (0.5 to 1 day, beside L1) | S1 compiles on the owner's Mac | §6 | the Mac awake, elan with Lean v4.36.0 |
| **LS0b** (3 to 5 days) | `drain` kernel-checked for every `N`, on that machine | §6; gate for L2 | the same |
| **L2** liveness inference, weak fairness, one level (4.5 weeks; after L1 and LS0b) | `infer/{predicates,graph,rank,cegis,emit}.rs`, the function-form emitter, the `always(eventually)` arm of `goal`, guarded-region rankings (§7), closure per D2, the constrained-reading enumerator (§8) | the six models of §3.1 give the listed verdicts, bakery: ranking synthesis at most 20 s, **the invariant within `--infer-timeout 240`** (the learner spike: 102.9 s to the fixpoint, margin 2.3; L1's default of 60 s is too short for this row and the exit says so rather than assume Spacer), and the certificate's check at most 40 s (the spike's unminimised fixpoint file: 16.0 to 16.5 s; no minimised certificate exists for it yet); three mutants per proved model rejected; on models of V where `agree` proves, zero disagreements with `spock check` on instances small enough to enumerate, and where `agree` is false, zero disagreements with the constrained enumerator; `c2` exits 10. **Corpus: at least a quarter of V, and no fewer than 3 models, proved or refuted with a replayed behaviour; every other model of V `unknown` with a named reason.** `ewd998` `four` with its ranking removed is reported, not gated | **D2 closure half** (A, B, C or N; recommended NV0 + C); **D7** (default: exit 13 with the note); **D3** (S1, S3, S5 accepted as `formal/Pipeline` work; S2 decided on LS0b's report) |
| **L3** readable certificates (2 weeks) | class merging, predicate pruning, names from the helper and the control state in place of `g0..g22` | bakery at most 8 rank cases and 12 invariant conjuncts; `twophase` and `queue` at most 2 cases; no conjunct implied by a field's type | |
| **L4a** lexicographic ranks (2 weeks) | §7 | `nested` and unconstrained `queue` proved; their `flat` mutants rejected | **D5** (lemma route or `Tag.pass`; recommended the lemma); S6 |
| **L4b** strong fairness (2 weeks) | the Streett recursion with enabledness predicates | `ci/rank/sfr`, `sfc`, `gap` re-derived with their hand rankings removed; their mutants still refuted | |
| **L4c** binders (2 weeks) | rankings per element | at least 5 of the 23 closure-fairness files gain a model in V, and 2 are proved | F0017's "helper with binders" |
| **L4d** a spec's fairness under `refines` (1.5 weeks) | | `ewd998` `four`'s refinement fairness inferred, or `unknown` with the missing predicate named | |
| **L4e** `eventually(always(q))` (1.5 weeks) | a `goal` arm and S4 | r1's `ea.spock` proved and one mutant rejected | S4 |
| **L5** Lean replay (after M2b; about 4 weeks on top; not scheduled) | | `CertifiedLeadsTo` for the bakery family from the emitted file with no hand-written proof line, standard axioms, build time reported | M2b, S1 to S3 |
| **L6** cross-check (1 week, after L2) | k-liveness as `--infer-crosscheck`, off by default | | |

**V** is defined by L0 (`plan.md` §3.3): every model with a temporal property that is encodable, whose every fairness condition is `next` or a named action that passes VC 5, and whose goal lowers to `Temporal::State` (`ranking.rs:266-269`), with `agree` recorded. If V has fewer than 6 models, L2's corpus exit is re-planned before L2 starts.

Order and totals: L2 after L1 and LS0b; L3, L4a to L4e, L6 independent after L2. L2 + L3 + L4a + L6 = 9.5 weeks after L1. L4b to L4e add 7. Lean: LS0a + LS0b about 1 week (rev 7: about 2, in CI); S1 to S6 6 to 8 weeks of `formal/Pipeline` work; M2b is F0017's.

## 10. Risks (L2 onward)

| risk | evidence | mitigation |
|---|---|---|
| the owner's Mac is asleep, offline or lacks the toolchain | the spike has one machine | LS0 pauses and nothing in L1 waits; L2's start moves with LS0b; moving the spike to CI is a new owner decision, not a fallback of this plan |
| the Lean route is blocked for inferred certificates | not one Lean line compiled here; S2 is undecided; M2b is gated | LS0a beside L1, LS0b before L2, both on the owner's Mac (§6) and single-machine until S1 lands in `formal/Pipeline` and `pipeline.yml` checks it; the z3-only note on every line until L5 |
| a `proved` about nothing | `c2.spock` proves today | NV0 in L1; closure per D2 |
| predicate explosion | bakery: 184 states from 11 predicates, 11 s | budget → `unknown`; lazy refinement |
| certificates too large to read or to replay | 21 to 35 conjuncts, 23 classes | L3 before L5 |
| scope creep into parametric N and closures | 23 of 53 files have closure fairness | L4c is separate; L2's corpus exit is on L0's list V |
| the single real protocol over-generalises | one protocol, five toys; no strong fairness, no collection content | L2's corpus exit |
| `Seq` states | the learner reads a `Seq` through `len()` only (`queue_safe` inferred [measured]); element contents are outside its grammar. z3 rejects the encoder's `Seq` sort in a Horn file [measured], which matters only under `--oracle=spacer` | `unknown` with the open obligations named; a content vocabulary for `Seq` is not planned before L2's corpus exit asks for it |

## 11. Not verified (L2 onward)

- **Lean: nothing compiled.** S1's sketch (both halves), S5's and S6's routes, and every statement about `fair_exit`, `leadsToFC`, `LevelOK`, `SubAction`, `Lasso`, `refuteLeads`, `elab`, `Reachable` are from reading `788249a`. LS0a and LS0b have not run: no command was run on the owner's Mac for this plan, the local check script is a text file, and the first-build time, its memory and the round times are guesses. Whether elan and Lean v4.36.0 are already installed there is not known.
- **Liveness inference** beyond the spike of §3.1: strong fairness, `eventually(always)`, refinement fairness, binders, lexicographic CEGIS are designed, not run. Option C's one-step form is read from `Closure.lean:37`.
- **POR** under an in-place invariant: read from `por.rs`, not measured.
- **Scale**: one protocol with 144 control states; three processes or Paxos are not measured.
- **Reference 12** is cited from memory.

## 12. Standing constraints, and where each is met

| constraint | where |
|---|---|
| certificates checked in Lean, not trusted from solvers | not met before L5; every z3-only verdict says so (`l1-build.md` §5; §4.1) |
| theorems cover what Spock produces | §5: statements are about `elab`'s model of the emitted file; `--infer-check` ties that file to the source |
| nothing slows explicit-state `spock check` | certificates outside the spec tree and the three-leg gate (`l1-build.md` §6, §7); L1's one read-only engine entry point is a stated deviation bounded by that gate (§3.2 there) |
| checked 64-bit integers | §1.3; bounds VCs are obligations the fixpoint closes; every printed bound is in a form that cannot overflow (`l1-build.md` §2 step 4) |
| liveness and refinement under constraints with constrained enabledness | §1.3, §3 step 1, §8 |

## 13. References [lit]

1. Biere, Artho, Schuppan. Liveness checking as safety checking. FMICS 2002.
2. Claessen, Sörensson. A liveness checking algorithm that counts. FMCAD 2012.
3. Cimatti, Griggio, Mover, Tonetta. Verifying LTL properties of hybrid systems with K-liveness. CAV 2014.
4. Daniel, Cimatti, Griggio, Tonetta, Mover. Infinite-state liveness-to-safety via implicit abstraction and well-founded relations. CAV 2016.
5. Podelski, Rybalchenko. A complete method for the synthesis of linear ranking functions. VMCAI 2004.
6. Bradley, Manna, Sipma. Linear ranking with reachability. CAV 2005.
7. Cook, Gotsman, Podelski, Rybalchenko, Vardi. Proving that programs eventually do something good. POPL 2007.
8. Komuravelli, Gurfinkel, Chaki. SMT-based model checking for recursive programs. CAV 2014 (Spacer).
9. Yao, Tao, Gu, Nieh. Mostly automated verification of liveness properties for distributed protocols with ranking functions. POPL 2024.
10. Lotan, Shoham. Implicit rankings for verifying liveness properties in first-order logic. 2024 (arXiv 2412.13996).
11. Manna, Pnueli. Completing the temporal picture. Theoretical Computer Science 83(1), 1991.
12. Abadi, Lamport. The existence of refinement mappings. Theoretical Computer Science 82(2), 1991 (machine closure). Cited from memory.

Titles and venues of 1 to 11 were confirmed by web search on 2026-12-11.

## 14. The optional oracle: `--oracle=spacer` (milestone L1-S, after L1, only on a measured need)

Moved here from `l1-build.md` §9 in rev 12. Not part of L1. Z3 Spacer is a second `CandidateSource`, off by default, untrusted like the first. It is built only if a list that the owner cares about has rows the learner leaves `unknown` and Spacer is measured to answer. **Today no row of H, E, U-A, U-B, DI or PC is such a row** with four workers (the learner infers each of the 25 certificates Spacer inferred and 9 more). With one worker the spike loses seven E rows at 60 s; one of them, `two_phase` `three_rms`, the Spacer prototype's one-worker schedule answers in 34.6 s (`evidence.md` §2.9): the row to re-measure in Rust before L1-S is considered. Estimate 2.5 to 3 weeks [guess].

- **Design:** rev 9's steps 3 to 7, unchanged, in `l1-build-rev9.md` §2 and §3.1: the term layer over the encoder's text, the Horn system for `[D.., Inv]` with its four rewrites and refusals, the validated portfolio, the clause validator and minimiser, the typed answer reader, the printer with its rules for partial operations, atoms and the well-definedness retry. Evidence: `evidence.md` §1 to §3, §17.
- **What it returns to the shell:** conjuncts as source predicates, nothing else. Step 7 of `l1-build.md` §2 re-checks them like the learner's; `"source": "spacer"` in `--json`. `unsat` is never a verdict.
- **What comes back with it, and only under the flag:** the outcomes `HornUnsat`, `NoSourceForm`, `AnswerInvalid`, `SolverCrashed`; the reasons `process_count`, `not_horn`, `horn_unsat`, `no_certificate`; the `attempts[]` array; `--solver cvc5` as a usage error with `--oracle=spacer`; the differential oracle of the term layer (rev 9 exit 13); the invalid-answer fixtures (rev 9 exit 2).
- **Schedule:** the oracle runs after the learner has ended without a certificate, in what is left of `T`, sequentially, so it needs no one-worker slicing against the refuter. Rev 9's one-worker schedule with `Stop::suspend` is needed only if the oracle is later run *beside* the symbolic refuter; that is a second decision, and review 9's notes for it are in `evidence.md` §20.
- **Dependency direction:** the owner's direction is to remove SMT solvers from vrai and spock eventually. L1-S adds a second use of z3 that the in-house track (§15) cannot replace (Spacer has no in-house counterpart planned), so the default stays off and the flag is documented as optional.

## 15. The checker: z3 now, and the in-house track L1 does not wait for

Moved here from `l1-build.md` §10 in rev 12.

**Now.** Every entailment of L1 (step 1, the Houdini rounds, minimisation, step 7) is `spock prove`: `spock_smt`'s encoder and z3. Every verdict line keeps `checked by z3 only`.

**The track, named and separate** ("IC", owner: the smt session; `plan.md` §3; nothing in `l1-build.md` §8 depends on it). The shell and the learner see only `prove(conjuncts) -> Recheck`, so L1 does not change when a stage lands.

| stage | what | why this order [the census of `solver-free.md` §4: 8,402 solver queries of the last Houdini round on 33 inferred models] |
|---|---|---|
| IC1 | **per-obligation verdicts from `epr.rs`**, and grounding of bound atom sorts and literal ranges for models with integers | `epr.rs` answers for a whole model, returns `Fallback` on integers, constraints and any `Sat`, and so never says which conjunct failed (`epr.rs:39-58` [impl]); Houdini needs a verdict per obligation, and the CTI rule needs the model. 4.5 % of the queries are ground-and-propositional after grounding |
| IC2 | **simplex with branch-and-bound and Farkas certificates, under `cdcl.rs` as CDCL(T)** (`cdcl.rs`: 642 lines, RUP-checked, no theory interface yet [impl]) | 28.3 % of the queries are quantifier-free over datatypes and linear `Int`, and 64.1 % become so after IC1's grounding: 97 % with IC1. The simplex core is being spiked elsewhere |
| IC3 | the array property fragment over unbound ranges, or z3 kept for it | 2.8 % (`history_ghost_map`), and 67 % of the queries of the 15 models not inferred |

**What the learner's load asks of IC2.** 79 % of the queries have a non-octagonal linear atom and 66 % an `ite` inside arithmetic, so octagon closure alone decides almost nothing. With a slower checker than z3 the round obligations, minimisation's and the full last rounds (`l1-build.md` §8 exit 16) are the numbers that matter. IC2's acceptance therefore includes the lists of `l1-build.md` §8 at L1's thresholds with IC2 as the checker, and a certificate format (RUP plus Farkas) that L5's Lean replay can consume. None of that is designed here.
