# Solver-free learners as the candidate source of `spock prove --infer`: a spike and a reconciliation

- Status: spike report, 2026-12-11. It measures one question and proposes how `plan.md` rev 9 and `l1-build.md` absorb the answer. It rewrites neither.
- Question: can learners that use no solver replace Z3 Spacer as the default candidate source of L1, with Spacer kept as an optional, untrusted `--oracle=spacer`?
- Answer: **yes on every list the plan uses.** The learner infers every certificate Spacer inferred (25 of 25) and 9 more, one of them the first for a process-count parameter, infers nothing on the 35 known-false models, and every result is a certificate that plain `spock prove` accepts. It costs more checker queries and, on the two phase-product models, more time.
- Commits and tools: `spock` built from PR 63 (`788249a`, the binary the plan measured; `main` was not refetched), vrai `main` `5a659dd` for the sources read, z3 5.5.0. One container, 4 cores, one model at a time. Nothing in a repository was edited; nothing was pushed.
- z3's role here: **stand-in checker only.** The learner never calls a solver. Every entailment query of the Houdini loop, and the final verdict, is `spock prove` on a `.spock` file, that is spock_smt's own encoder and z3. Trust is unchanged from the plan: a positive verdict is z3's on VCs from an unverified lowering.
- Scripts, lists, result files, certificates: `spikes/sf/` (index in §8).

## 1. What was built

One Python script, `spikes/sf/sf.py` (about 800 lines). It reads the model text and JSON from the `spock` binary; it does not read the encoder's SMT text and has no Horn system.

| step | what it does | solver |
|---|---|---|
| (a) mining | From the `.spock` text: the leaves of the state type (struct fields, map reads under a quantified key, `len()` of `Set`, `Map`, `Seq`), **phase facts** (enum constructor tests, Bool fields, `Option` tests, `Map` key presence, `Set` membership, each with its negation where the type needs it), **integer terms**, the unbound constants, the model's declared invariants, and the integer literals of the text (used as widening thresholds only). | none |
| (b) reach filter | Candidates are checked on the reachable states of a bound instance by the explicit engine. **`spock check` has no state dump** (`--certificate` needs a `refines` and no constraints; `spock walk` refuses constraints; `--cover` writes test cases). The smallest workable route: write the candidates as `invariants` of a derived model and run `spock check`; each violation's trace joins the sample, kills every candidate it falsifies, and the loop repeats until `spock check` passes on the whole set. The filter is then exact for that instance. `spock walk` seeds the sample where it accepts the model. For an unbound constant the instances bind it to 2, 3 and 4 (first values the assumptions admit). | none (explicit engine) |
| (d) domain | The candidate set is α(sample) in a **phase-partitioned octagon domain**: for every set of at most two phase facts, the hull of ±t, t₁ − t₂, t₁ + t₂, and of the same against an unbound constant K (t − K, t₁ + t₂ − K); plus every minimal set of at most three phase facts that no sample point satisfies, as a clause of negated facts. Quantified keys: one or two variables per key type, `all q0: T, q1: T { q0 == q1 \|\| .. }`. A bound that keeps moving is widened to the least literal of the text above it, else dropped. With several instances a bound is kept only if all instances agree on it. Every bound is printed in a form that cannot overflow (`x <= K && y <= K - x`, not `x + y <= K`). | none |
| (c) Houdini | Every candidate is one conjunct of the model's `inductive` list. One `spock prove` per round; the conjuncts that fail `init`, consecution or their own well-definedness are dropped, weaker candidates they subsumed return, until a round drops none. Tiers: 0 (facts and bounds with no guard), 1 (one phase fact as guard, pairs of facts), 2 (two guards, triples). A tier is entered only if the previous fixpoint does not close the model's obligations. | **stand-in: `spock prove` + z3** |
| minimise | Grows a subset from the CTIs of `spock prove` (the pool is inductive, so each CTI's pre-state falsifies a pool member), then drops singles; 30 s cap. | stand-in |
| verdict | Certificate in the plan's form (`fn inferred_inv`, `inductive = [D.., State::inferred_inv]`), then plain `spock prove FILE --model M`, graded and with `--ignore-expect`. | as today |

Not built: an abstract interpreter over the IR (the post-fixpoint is found by Houdini from α(sample) rather than by iteration with widening); integer facts as guards; ∀∃ shapes; payload fields beyond one key or Bool; nested `Option` payloads.

## 2. Results

Budget 60 s per model (the Spacer prototype's), then at most 30 s of minimisation. "s" is seconds to the first certificate plain `spock prove` accepts, with the whole run in brackets; the learner's time includes the first `spock prove` and the instance checks. Spacer's columns are `rev6/certs6.tsv` (four workers; the Horn generation of 0.2 to 4.6 s is not in its figure) with the one-worker time of `rev8/` in brackets.

| list | models | learner inferred, re-checked | Spacer inferred (rev 6 to 9) | note |
|---|---|---|---|---|
| H, hand-written unbounded | 5 | **5** | 4 | gains `queue_safe` (`Seq` state, read through `len()`) |
| DI, declared `inductive` | 5 | 1 | 1 | the same row; the two false ones are refuted by explicit check at B = 2; the two depth-25 ones stay `unknown` for both |
| U-A, data-parametric corpus | 29 | 6 | 6 | the same six (4 distinct models); the other 23 are `unknown` for both |
| E, bounded corpus | 34 | **21** | 14 | all 14, plus `history_ghost_map`, `increment_locked`, `two_phase_btm`, `voucher_transaction` ×4 |
| R + U-R + DI's four, known false | 35 | **0** | 0 | 28 refuted by explicit check (Spacer prototype's symbolic refuter: 23), 7 `unknown` |
| U-B, process-count | 29 | **1** | 0 | `ewd840` `ring_of_3` for every ring size N; the other 28 are `unknown` for both |

All 34 learner certificates: `ProveOutcome::Proved`; graded exit 0 on 15 and 15 on 19 (unchecked deadlock, temporal properties or refinement fairness), the same grading rule and the same per-model codes as the 25 of `certs6.tsv`.

Rows where either source has a certificate (`spikes/sf/table.md` has every model of every list):

| list | model | learner: tier, conjuncts raw → minimised, s | Houdini rounds / obligations | `spock check` runs | plain `spock prove` | Spacer: conjuncts, s (one worker) |
|---|---|---|---|---|---|---|
| H | `bare` `live` | t2, 157 → 70 conj., 25.4 s (65.3 s) | 6 / 11920 | 517 | proved 1716/1716, exit 0 | 29 conj., 8.2 s (27.2 s) |
| H | `drain_safe` `live` | t0, 5 → 1 conj., 0.9 s (1.8 s) | 1 / 31 | 9 | proved 17/17, exit 0 | 1 conj., 0.2 s (1.1 s) |
| H | `twophase_safe` `live` | t0, 4 → 1 conj., 0.8 s (1.7 s) | 1 / 43 | 33 | proved 24/24, exit 0 | 1 conj., 0.3 s (1.4 s) |
| H | `counters_safe` `live` | t0, 9 → 2 conj., 3.3 s (4.0 s) | 2 / 110 | 12 | proved 16/16, exit 0 | 3 conj., 0.5 s (2.5 s) |
| H | `queue_safe` `live` | t0, 4 → 1 conj., 1.0 s (1.9 s) | 1 / 38 | 33 | proved 19/19, exit 0 | — (unknown) |
| DI | `hint_keep` `live` | t0, 7 → 2 conj., 1.1 s (2.1 s) | 1 / 46 | 12 | proved 26/26, exit 0 | 2 conj., 0.5 s (2.8 s) |
| U-A | `coffee_can / hundred_beans / MAX_BEAN_COUNT` `hundred_beans` | t0, 4 → 1 conj., 1.3 s (3.0 s) | 1 / 92 | 11 | proved 73/73, exit 15 | 1 conj., 0.5 s (1.3 s) |
| U-A | `coffee_can / thousand_beans / MAX_BEAN_COUNT` `thousand_beans` | t0, 4 → 1 conj., 1.3 s (3.0 s) | 1 / 92 | 11 | proved 73/73, exit 15 | 1 conj., 0.5 s (1.3 s) |
| U-A | `coffee_can / three_thousand_beans / MAX_BEAN_COUNT` `three_thousand_beans` | t0, 4 → 1 conj., 1.3 s (3.1 s) | 1 / 92 | 11 | proved 73/73, exit 15 | 1 conj., 0.5 s (1.3 s) |
| U-A | `real_time_hour_clock / mc / MAX_REAL` `mc` | t0, 6 → 1 conj., 1.2 s (1.5 s) | 1 / 39 | 16 | proved 13/13, exit 15 | 1 conj., 0.2 s (1.1 s) |
| U-A | `real_time_hour_clock / mc / RHO` `mc` | t0, 5 → 1 conj., 1.2 s (1.6 s) | 1 / 25 | 23 | proved 13/13, exit 15 | 1 conj., 0.3 s (1.1 s) |
| U-A | `real_time_hour_clock / mc / SECONDS_PER_HOUR` `mc` | t0, 6 → 1 conj., 1.5 s (1.9 s) | 1 / 31 | 27 | proved 13/13, exit 15 | 1 conj., 0.4 s (1.3 s) |
| E | `acp_nb` `all_commit` | t0, 21 → 4 conj., 2.8 s (11.3 s) | 1 / 583 | 8 | proved 134/134, exit 15 | 6 conj., 4.4 s (9.4 s) |
| E | `acp_nb` `all_abort` | t0, 21 → 4 conj., 2.5 s (10.7 s) | 1 / 583 | 8 | proved 134/134, exit 15 | 6 conj., 4.1 s (9.3 s) |
| E | `acp_nb` `decision_reached_no_fault` | t0, 21 → 4 conj., 2.3 s (10.4 s) | 1 / 583 | 8 | proved 134/134, exit 15 | 6 conj., 3.5 s (9.4 s) |
| E | `acp_sb` `three_participants` | t0, 12 → 3 conj., 2.0 s (4.5 s) | 1 / 188 | 9 | proved 71/71, exit 0 | 4 conj., 1.9 s (3.7 s) |
| E | `acp_sb` `decision_reached_no_fault` | t0, 12 → 3 conj., 2.4 s (5.2 s) | 1 / 188 | 9 | proved 71/71, exit 15 | 4 conj., 1.9 s (3.8 s) |
| E | `acp_sb` `ac5` | t0, 12 → 3 conj., 2.2 s (4.9 s) | 1 / 188 | 9 | proved 71/71, exit 15 | 4 conj., 1.9 s (3.8 s) |
| E | `coffee_can` `hundred_beans` | t0, 4 → 1 conj., 1.4 s (2.6 s) | 1 / 84 | 14 | proved 65/65, exit 15 | 1 conj., 0.5 s (2.5 s) |
| E | `coffee_can` `thousand_beans` | t0, 4 → 1 conj., 6.2 s (7.3 s) | 1 / 84 | 17 | proved 65/65, exit 15 | 1 conj., 0.5 s (2.4 s) |
| E | `coffee_can` `three_thousand_beans` | t0, 4 → 1 conj., 20.6 s (21.8 s) | 1 / 84 | 18 | proved 65/65, exit 15 | 1 conj., 0.4 s (2.4 s) |
| E | `history_ghost_map` `clean` | t1, 27 → 2 conj., 1.4 s (3.7 s) | 2 / 323 | 5 | proved 61/61, exit 0 | — (unknown) |
| E | `history_idioms` `clean` | t1, 26 → 10 conj., 2.1 s (7.2 s) | 3 / 382 | 11 | proved 114/114, exit 0 | 10 conj., 1.4 s (3.3 s) |
| E | `increment_locked` `two_threads` | t2, 195 → 191 conj., 35.1 s (91.9 s) | 16 / 10162 | 24 | proved 1873/1873, exit 0 | — (unknown) |
| E | `lost_update` `one_proc` | t1, 21 → 6 conj., 1.6 s (3.4 s) | 6 / 385 | 6 | proved 47/47, exit 0 | 8 conj., 0.6 s (1.3 s) |
| E | `prisoner` `solo` | t0, 7 → 2 conj., 0.7 s (1.9 s) | 1 / 31 | 3 | proved 16/16, exit 15 | 2 conj., 0.4 s (1.8 s) |
| E | `prisoner` `solo_light_unknown` | t1, 23 → 2 conj., 1.5 s (2.6 s) | 4 / 175 | 6 | proved 16/16, exit 15 | 2 conj., 0.4 s (1.8 s) |
| E | `two_phase` `three_rms` | t2, 347 → 10 conj., 37.3 s (49.6 s) | 7 / 8041 | 40 | proved 117/117, exit 15 | 35 conj., 15.3 s (34.6 s) |
| E | `two_phase_btm` `three_rms` | t1, 85 → 24 conj., 6.6 s (32.9 s) | 3 / 2057 | 27 | proved 433/433, exit 15 | — (unknown) |
| E | `voucher_transaction` `issue` | t1, 240 → 35 conj., 53.1 s (87.8 s) | 4 / 5260 | 124 | proved 838/838, exit 0 | — (unknown) |
| E | `voucher_transaction` `transfer` | t1, 240 → 50 conj., 48.9 s (84.7 s) | 4 / 5212 | 124 | proved 1142/1142, exit 0 | — (unknown) |
| E | `voucher_transaction` `redeem` | t1, 240 → 34 conj., 48.5 s (82.3 s) | 4 / 5212 | 124 | proved 793/793, exit 0 | — (unknown) |
| E | `voucher_transaction` `cancel` | t1, 240 → 36 conj., 48.6 s (83.0 s) | 4 / 5212 | 124 | proved 799/799, exit 0 | — (unknown) |
| U-B | `ewd840` `ring_of_3`, N unbound | t1, 17 → 1 conj. beside the declared `State::inv`, 20.4 s (35.8 s) | 6 / 304 | 125 | proved 72/72, exit 15 | — (not Horn) |

Over the 25 models both sources solve: time to certificate sums to 125 s for the learner, 49 s for Spacer with four workers and 132 s with one. Median 1.6 s against 0.5 s. The learner's certificate is smaller or equal on 24 of 25 (`two_phase`: 10 conjuncts against 35) and larger on the bakery (70 against 29).

## 3. Where the learner matches, wins and loses

**Matches.** 21 of the 33 certificates need tier 0 only: global facts and bounds (map key presence, range tightening, `x + y <= N`, `q.len() <= pushed`). This is the interval and mined-qualifier tier of the sibling document, and it covers every U-A answer and four of five H families.

**The bakery needs relational facts, and the domain has them.** `bare` `live` (mutual exclusion for every B ≤ 2^62) closes only at tier 2: difference bounds under a pair of program counters, such as `pc1 == Wait2 && pc2 == Cs ⇒ num2 < num1`, with `tmp1 <= B` and `num1 <= tmp1 + 1`. The hull of three bound instances (B = 2, 3, 4) proposes 157 candidates; Houdini drops 5 over 6 rounds; the rest is inductive for unbound B. Cost: 25 s and 11,920 obligations against Spacer's 8 s (27 s with one worker). So the sibling document's estimate that bakery-class invariants are where solver-free learners are weakest holds for cost, not for reach.

**Wins, and why.**
- *No Horn fragment.* Candidates are source text checked by the encoder that `spock prove` already has, so `Seq`, `Set::len`, range-keyed maps and refinement obligations are not refusals (`queue_safe`, `history_ghost_map`, `voucher_transaction`). The plan's `Seq` length abstraction (first item to cut) is not needed for `queue_safe`.
- *First process-count row.* `ewd840` `ring_of_3` with the ring size unbound: plain `spock prove` leaves one refinement obligation `unknown` after 15 s, and so does declaring the model's own `State::inv` inductive (two `unknown`). The learner adds one mined fact, that `active` and `color` have the same keys, written `all q0: Node, q1: Node { q0 == q1 || !active.contains_key(q0) || color.contains_key(q1) }`, and the model proves 72/72 in 0.7 s. The hard invariant is the author's; the learner supplied the lemma the solver needed and promoted the declared invariant. The Horn route refuses this model (`not Horn`). The other 28 U-B variants stay `unknown`: their invariants need ∀∃ or counting shapes, or their smallest instances are too large.
- *No answer to read back.* There is no `NoSourceForm`, no overflow-order retry, and no invalid `sat`; the term layer's differential oracle has nothing to compare.
- *Explicit refutation.* On bound models one explicit check refutes 19 of R's 20 in at most 14 s; the symbolic refuter of rev 8 found 16 and left 4 `unknown` after 18 to 50 s.
- *Determinism.* No seeds, no portfolio, no one-worker schedule, no timing-limited rows.

**Losses, and why.**
- *Checker load.* The learner sent 57,880 obligations for 34 certificates (median 188, maximum 11,920); Spacer's validator needs one query per Horn clause. With z3 this is seconds. With a slower in-house checker it is the number that matters, and it argues for counterexample-guided Houdini (one CTI kills many candidates) in the build.
- *Phase products.* Tier 2 is quadratic in the phase facts: `two_phase` 37 s against 15 s, `increment_locked` 35 s with 191 conjuncts left after the minimiser's cap.
- *Large bound instances.* `coffee_can` `three_thousand_beans` has 4.5 million states; each filter pass is one explicit check (21 s in all, Spacer 0.4 s). The six-line fix is to filter on a smaller instance of the same model, as the unbound variant does (1.3 s).
- *Budget on wide map states.* 13 E models end `unknown` (`german_*`, `acp_sb` `valid`, `lamport_mutex`, `prisoner` `three`, `simplified_paxos`, ..): the candidate set exceeds what `spock prove` checks in 60 s. Spacer has no answer on these either.
- *No gain on the other 23 U-A variants.* They fail for other reasons than the Horn fragment: state spaces too large at the smallest instance (`slush`, `aba_asyn_byz`), products of unbound constants (`pcr_*`: overflow obligations no linear bound closes), invariants outside the grammar (`span_tree`, `alternating_bit`).
- *Deep violations.* `hint_deep`, `inv_deep`: the small instances do not reach depth 25, the fixpoint is too weak, the answer is `unknown`, as with Spacer.

**Artifacts of the spike, not of the method.** The reach filter starts a `spock check` process per violation (517 for the bakery, median 12); in the engine it is one scan of the stored states. The Python evaluator disagreed with the engine on 279 candidates in 15 models (dropped, never accepted); the build evaluates candidates with the engine. `spock prove --dump-smt` holds its dump in memory, so the census of §4 uses the certificate instead of the last round on 7 large models.

## 4. Census of the entailment queries

Method (`spikes/sf/census.py`): the last Houdini round of each model (or its certificate when the round has over 1,500 obligations) is proved with the stand-in solver of `rev3/fake_z3.py`, so `--dump-smt` prints every script that reaches the solver; each script is parsed with z3's Python API, nothing solved, and its operators counted. 48 models of H, DI, E, U-A and the false lists reached a round; 33 were inferred. U-B (`ewd840`) finished after the census and is not in it; the certificate of `increment_locked` returned no script and is not counted.

| fragment of a query | queries, inferred models | share | models | in-house procedure |
|---|---|---|---|---|
| quantifier-free: enum and record datatypes + linear `Int` | 2,378 | 28.3 % | 15 | flatten records, case-split enums, CDCL(T) over simplex + branch-and-bound |
| arrays over model-bound atom sorts, `∀` over finite sorts, + linear `Int` | 5,386 | 64.1 % | 17 | ground the finite sorts (as `epr.rs` does for abstract sorts), then the row above |
| the same without arithmetic atoms | 380 | 4.5 % | 13 | ground, then `cdcl.rs` alone |
| `∀` over an `Int` range key, array reads (`history_ghost_map`) | 235 | 2.8 % | 1 | ground when the range bounds are literals; otherwise the array property fragment, not covered |
| propositional over datatypes | 23 | 0.3 % | 1 | `cdcl.rs` |
| nonlinear, recursive functions, uninterpreted functions or sorts | **0** | 0 % | 0 | none needed |

8,402 solver queries in all; a further 1,475 obligations (15 %) never reached the solver. No bit-vectors: the encoder states checked 64-bit arithmetic as range constraints on unbounded `Int`. `div` or `mod` by a literal occurs in 18 queries (`coffee_can`). Shape of the linear atoms per query: bounds only 5 %, at most octagonal 16 %, general linear 79 %, the last mostly cardinalities (`len()` as a sum of 0/1 terms) and three-term sums; 66 % have `ite` inside arithmetic.

On the 15 models not inferred, 67 % of 3,186 queries quantify over `Int` (range-keyed maps of the unbound variants) and 32 % are quantifier-free linear.

What this says about the checker plan:
- **An in-house simplex + branch-and-bound core with CDCL(T), plus grounding of finite sorts, covers 97 % of the queries on the models the learner solves**, and all of them when literal ranges are expanded. No EUF beyond datatypes is needed.
- **Octagon closure alone decides almost nothing here.** A consecution query carries the transition (disjunctions, records, updates), and four in five have a non-octagonal atom. The domain's own entailment is a learner-side filter, not the checker.
- **`epr.rs` cannot serve Houdini as it is.** It answers for a whole model, returns `Fallback` on integers, constraints and any `Sat`, and so never says which conjunct failed. Houdini needs a verdict per obligation; CTI-guided Houdini needs the model too.
- `cdcl.rs` (642 lines, RUP-checked) is the propositional core for all rows; it has no theory interface yet.

## 5. Recommended reconciliation for L1

1. **Keep the oracle-independent shell exactly as `l1-build.md` specifies it:** NV0 (step 0), the already-inductive gate (step 1), refutation, the candidate record and the re-check closure (steps 8 to 10), the writer `spock_proofs` and `proofs/` with `--infer-check`, the verdict table and exit codes of §2.3, the `--json` `inferred` object, the lists and their exits. None of it depends on where a candidate comes from. One interface: a candidate source returns conjuncts as source predicates; the shell prints, re-checks and writes.
2. **Default candidate source: the learner of §1,** in `spock_smt::infer` over the IR's types and the engine's states: vocabulary (facts, terms, source text), sample tables (hull, co-occurrence, widening), tiers, Houdini over the obligations `prove` already produces per conjunct, CTI-guided minimisation. Unbound constants: bound instances at the smallest admitted values, bounds kept only when instances agree.
3. **Refutation:** for a bound model, the explicit check the filter runs anyway is the refuter (19 of 20 on R). `check_symbolic` stays for models with an unbound constant, run before the learner rather than beside it; the one-worker schedule, `Stop::suspend`, the process group, exits 16 and 17 and run (ii)'s timing rule leave L1, because no solver process competes with the refuter.
4. **Spacer behind `--oracle=spacer`,** off by default, as a second candidate source: steps 3 to 7 of `l1-build.md` (term layer, `chc.rs`, portfolio, validator, reader, printer) unchanged in design, built after L1's exit and only if a measured list needs it. Today no row of H, E, U-A, U-B or DI does. Its answer enters the same shell and is re-checked like any candidate.
5. **Checker:** now, z3 through `spock prove`, per conjunct, as measured here; every verdict line keeps `checked by z3 only`. Later, in this order: (i) per-obligation verdicts from `epr.rs`, and grounding of bound atom sorts and literal ranges for models with integers; (ii) the simplex + branch-and-bound core with Farkas certificates being spiked elsewhere, under `cdcl.rs` as CDCL(T), for the 28 % that are quantifier-free and the 64 % that become so; (iii) z3 remains for the array property fragment over unbound ranges until measured. The learner's query volume makes CTI-guided Houdini part of (ii)'s acceptance: without it the bakery is 12,000 queries.
6. **What changes in the plan's promises:** `queue_safe` moves from stretch to exit; the `Seq` length abstraction, `NoSourceForm`, `HornUnsat` and its diagnostic, `AnswerInvalid`, `SolverCrashed` and the timing-limited rows exist only under `--oracle=spacer`. A new outcome replaces them: `Unknown { FixpointTooWeak { tier, obligations } }`, which names the obligations the fixpoint leaves open (more useful than `HornUnsat`, which blames nothing). `spock_engine` gains a read-only visitor over the stored states; `l1-build.md` §3 says nothing there changes, so this is a stated deviation for the owner of that crate (the same session as `spock_smt`).

## 6. Effect on the estimate [guess]

| | rev 9 | with the learner as default |
|---|---|---|
| L0 | 3.5 days | **4 days**: the corpus table gains the tier that closes each model, the bound-instance check time, and the fact and term counts |
| L1 code | 5,570 lines: 2,910 `spock_smt`, 470 `spock_proofs`, 690 front end, 1,500 tests | **about 4,700**: the Spacer path leaves (term layer 920 with tests, `chc.rs` 500, portfolio 250, validator and minimiser 220, reader 350, printer 400, suspension about 50, their share of tests about 300: 2,990); the learner enters (vocabulary and source text 350, tables 450, engine visitor and instances 370, Houdini with tiers and minimisation 350, tests 600: 2,120) |
| L1 time | 7.5 weeks | **6.5 weeks** (6 to 7). The week-1 gate (term-layer round trip) is replaced by: the tables reproduce `spikes/sf/res/` on H and E through the engine visitor. Weeks 4 to 7 (writer, CLI, report, lists) are unchanged |
| first deliverable | 8.2 weeks | **7.3 weeks** |
| `--oracle=spacer` | inside L1 | **2.5 to 3 weeks, after L1, optional**; taken only on a list that needs it |
| in-house checker | not in the plan | separate track (the simplex spike); L1 does not wait for it and does not change when it lands, because the shell sees only `spock prove` |

Risks that leave: PR-63 edits to `solver.rs` and `symbolic.rs` for suspension, Spacer's invalid answers and crash, the hosted-runner margin of `two_phase` and `die_harder`. Risks that enter: the learner's grammar is the limit of what L1 infers (13 E models and 23 U-A variants are open, as they are for Spacer); Houdini's query volume under a slow checker; the engine visitor.

## 7. Not verified

- One run per model, one container; no repetition, no slower-machine simulation. Times of the two sources were taken on different days of the same container class.
- No Rust. The tier boundaries, the caps (160 facts, 160 expressions, 900 candidates a round) and the instance values 2, 3, 4 are the spike's choices, not tuned.
- The census classifies what the encoder emits today for these candidates; a different printing of the same candidate (for example cardinalities as quantifiers) changes the shares.
- `increment_racy` (R) ends `unknown`, not `violated`: its fault is a refinement violation and the filter model drops `refines`.
- A z3 5.5.0 segfault occurred once (`dining_philosophers_pcal`, U-B) on a Houdini round; it was reported as `unknown`.
- `main` after PR 63's merge was not built; the binary is PR 63's `788249a`.

## 8. Files (`spikes/sf/`)

| file | content |
|---|---|
| `sf.py` | the learner: `SPOCK=.. python3 sf.py SPEC MODEL OUTDIR [--root DIR] [--budget S]`, one JSON line |
| `runlist.py`, `runall.sh`, `lists/` | the list runs (H as `U_hand`, DI, E, R, `UR5` = U-R, `UA`, `UB`); needs `SPOCK`, `SPOCK_SPECS`, `SPIKE_TMP` with `rev5/lift5.py`'s files, `SPIKES` |
| `res/*.jsonl` | one row per model: outcome, tier, rounds with obligations, check runs, times, re-check, exit codes |
| `table.py`, `table.md`, `show.py` | every model of every list beside Spacer's result |
| `census.py`, `census_all.py`, `census_sum.py`, `res/census.jsonl` | the fragment census of §4 |
| `certs/` | the 34 certificates as written (`*.cert.spock`) |
