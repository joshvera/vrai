# F0015 - Certificates for symmetry and view reductions

- Status: Draft rev 4.1 (Dec 9 2026; rev 4.1 adds the symmetric walk diff, §3). Built: the generic Lean part (`formal/Cert/Cert/Sym.lean`),
  the Spock instance `certifyQ` (`formal/Cert/Cert/SpockSym.lean`), the engine's version 4
  emitter and `spockcert` loading, for symmetric models without fairness; and in Lean the
  fast mode with fairness, `certifyQS` (`formal/Cert/Cert/SpockSymFair.lean`): a check of the
  orbit representatives alone that yields fair refinement, WF and SF included. Not built:
  the engine's annotated ranking and `spockcert`'s loading of it (so no engine-emitted fair
  symmetric certificate yet), views.
- Retired (F0018 M12): `Cert/Sym.lean`, `Cert/SpockSym.lean`, `Cert/SpockSymFair.lean`, the
  version 4 emitter and `spockcert` are deleted. Verdicts under a symmetry are theorems of
  `formal/Pipeline` (`verifyIRSym`, `ElabRefinesSym`;
  `docs/F0018-verified-pipeline-plan.md`, "M4 status", "M7 status", "M12 status"). This
  text is kept as the record; the symmetric walk diff (§3, `spockir.yml`) is still current.
- Reviews (Fable): rev 1 3/5, rev 2 4/5; rev 2's findings applied in rev 3.
- Depends on: F0014 (certificate format v3, `LiveOracle`/`LCert`, `spockcert`).
- Thread: "Certify symmetry and view reductions".

## Purpose and scope

F0014 refuses a certificate for a model with `symmetry` or `view` (`ci/certs_refused.txt`:
`braf`, `german_data`, `german_control`, `paxos/one_acceptor`, `voting`). This note says how
a certificate over a reduced graph still proves fair refinement, including WF/SF, and what
Spock emits. Sections 2 to 4 are built, except the engine's side of the annotated ranking in
§4; views (§5) are a proposal.

## 1. What the literature says

- The quotient graph is sound for safety, not for liveness under fairness. A cycle through
  orbit representatives may rename the processes on every lap, so "process `p` is treated
  fairly" cannot be read off it. The TLC manual: "Do not tell TLC both to assume symmetry and
  to check liveness"; Lamport (tlaplus group, 2015): TLC may miss liveness errors then.
- Emerson and Sistla, "Utilizing symmetry when model-checking under fairness assumptions"
  (TOPLAS 1997), Gyuris and Sistla (CAV 1997) and their SMC checker (TOSEM 2000) keep
  fairness by recording, per quotient edge, the permutation of process indices.
- We found no machine-checked symmetry reduction for liveness, in a short search. RFD0007 cites the same papers
  and refuses liveness under symmetry.

## 2. The rule (built)

A `QCert` is an `LCert` over representatives plus `ig k` (renaming from node `ini k` to the
`k`-th initial state) and `pi n j` (renaming that maps the `j`-th successor `u` of node `n`
to `st (tgt n j)`). The segment of edge `(n, j)` runs from `rep n` to `π⁻¹ • rep (tgt n j)`.

`qcheck` is `LiveOracle.check` with one change: along edge `(n, j)`, instance `i` at `n` is
compared with instance `π • i` at the target, whose levels are renamed back by `π⁻¹`
(`edgeOKQ`, `segFairQ`). `strong` must be constant on orbits (`strongInv`).

The naive rule (each instance read as itself) is unsound: `nl_naive_accepts` is a
two-process model whose only behavior starves process `true`; the naive rule accepts its
quotient certificate and `qcheck` rejects it. It is also incomplete (`r3_naive_rejects`).

## 3. Soundness (built)

`Ren.expand` is the orbit unfolding: node `(n, g)` has state `g • st n`, encoded
`n * |G| + index g`; edge `j` of `(n, g)` is the representative's edge for `g⁻¹ • s'` and
leads to `(tgt, g π⁻¹)`; instance `I` at `(n, g)` is instance `g⁻¹ • I` at `n`.

| Mode | Check | Trusts | Cost |
|---|---|---|---|
| checked | `ucheck := LiveOracle.check (expand c)`, computed node by node | nothing new | `\|Q\|·\|G\|` unfolded nodes, at least the unreduced state count (stabilisers duplicate); quotient file size; quotient memory in the generic check, unreduced in `certifyQ` today (it stores the unfolded states for totality) |
| fast | `qcheck` | nothing new for Spock: `LiveSymOn` is proved for the `World` from checks (`certifyQS`); for another oracle, its `LiveSymOn` or `LiveSym` | quotient time and memory |

The checked mode is not faster than checking an unreduced v2 certificate. Against the
zero-change baseline (engine unfolds the quotient and emits v2), it gains: the engine
explores and ranks only the quotient; the file and checker memory shrink by up to `|G|`;
and the checker validates the symmetry itself, so RFD0007's constant check and the `choose`
warning leave the trusted base. As written, `enc` and `dg` scan the group list, quadratic in
`|G|` (fine at 12, not near RFD0007's 9! cap); an executable `ucheck` with indexed group
elements, proved equal to this one, is owed before large groups.

- `Ren.refines_unfolded`, `Ren.refines_spec_unfolded`: `ucheck` ⇒ fair refinement. No
  hypothesis on the renamings; they need not even be a group action.
- `LiveSymOn.expand_check`: `qcheck` ∧ `LiveSymOn` ∧ the certificate in its domain
  (`LiveSymOn.On`) ⇒ `ucheck`. Then `LiveSymOn.refines`, `LiveSymOn.refines_spec`.
  `LiveSym` (equivariance on all states) is the case of the whole type: `LiveSym.toOn`, and
  `LiveSym.expand_check`, `LiveSym.refines_spec` follow from the relative theorems. One proof.
- Examples by `decide`: two-process ring (one node, self-loop through the swap),
  three-process ring under `Z/3` with renamed helpers and a strongly fair variant, negative
  certificates (wrong π, missing or flat ranking), the naive-rule counterexample.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.

`LiveSym` quantifies over all states. Spock's `Val` keeps sets and maps as sorted lists, so
a renaming that re-sorts is a group action only on well-formed values, and the evaluator
commutes with it only where the evaluator under a symmetry answers. `LiveSymOn` is `LiveSym`
relative to a domain:

- `Wc`: states on which the renamings are a group action (`S_mul`, `S_inv_l`, `S_inv_r`).
- `Pc ⊆ Wc`, `Pa`: model and spec states on which the oracle is equivariant (`succ_mem`,
  `nextB`, `AB`, `enB`, `HB`, `HenB`); both closed under the renamings; the successors of a
  `Pc` state are in `Wc`.
- Observations are compared without a renaming of observations: `obs`
  (`obs_c s = obs_a a → obs_c (g • s) = obs_a (g • a)`) and `obs_a` (equality of observations
  of two spec states is kept by `g`).
- The renamings of instances and helpers are group actions outright (`hI`, `hK`): finite
  index sets, so a checker decides the laws.
- `LiveSymOn.On c`: the certificate's states are in `Pc`, its representatives and segment
  states in `Pa`. The states of the unfolding are then in `Pc` (`On.expand_st`).

#### The fast mode for Spock (built, Lean only)

`formal/Cert/Cert/SpockSymFair.lean`. Renaming is the structural `Val.rename` of the
table's `Renaming.ofTable`; the group is the certificate's list of tables (element `0` the
identity), with product and inverse found among the elements by comparing images of atoms.

`certifyQS w F := !refused && grpOK && instsOK spec && instsOK helpers && totalS && qcheck && nonvacuousU`.
Every conjunct is a Boolean the checker computes on the representatives:

| Check | What it decides |
|---|---|
| `QFile.grpOK` | each table passes `Ctx.renamingOk` (so `Renaming.Ok`); the list is closed under inverse and composition, as functions on atoms |
| `QFile.instsOK` (spec instances, helpers) | the instance found for instance `i` renamed by `g` (same condition, renamed binders) has `i`'s action, `changes`, strength and `i`'s arguments renamed by `g`; arguments well-formed; renaming instances is a group action (`mul`, `inv_l`, `inv_r` by enumeration) |
| `World.totalS` | at each node: the representative is well-formed and `evalS` answers for its successors, `f` and each helper's steps and `changes` views (`PcB`); its image and each segment state likewise for the spec's `next` and instances (`PaB`); and for the initial states of both |
| `Ren.qcheck` | the annotated rule of §2 |

- `QFile.symS`: the `LiveSymOn` instance of a `World`, with `Wc := Val.WF`, `Pc := PcB`,
  `Pa := PaB`. Enabledness and `<a>` of a renamed instance at renamed states are those of the
  instance (`InstRen.enabled`, `InstRen.angle`, from `runActionS_rename` and agreement);
  `changes` views commute with the renaming (`view_rename`).
- The mapping: `f (g • s) = g • f s` on `PcB` (`f_ren`). No check of its own: `f` is an
  expression of the model, so it commutes where `evalS` answers for it. The spec's states are
  renamed by the same group; an `f` that forgets the permuted atoms is the special case
  where `g • f s = f s`.
- `certifyQS_ucheck`: a pass is a pass of `ucheck` on the unfolding, which is never computed.
- `certifyQS_fair_extension`, `certifyQS_nonvacuous` (and `certifyQ_*`): as `certify`, a pass
  is not vacuous: the model's fairness is machine closed. The test (`QFile.nonvacuousU`) runs
  on the orbit unfolding, so it costs `|Q|·|G|` nodes; without it a model whose fairness no
  behavior satisfies passed (`Kernel/SymRing.lean` `nlV_other_checks`, `nlV_vacuous_rejects`,
  found by the review of PR 30).
- `certifyQS_sound`: the statement of `certify_sound` and `certifyQ_sound`: every fair
  behavior of the model has a behavior of the spec, equal under `f` up to stuttering, with
  each of the spec's conditions weakly fair, and strongly where the spec says so.
- `certifyQS_total`: the statement of `certifyQ_total`, at every reachable state, though
  only the representatives are evaluated: the evaluator commutes with the renamings, errors
  included.
- Kernel-checked (`Cert/Kernel/SymRing.lean`, `decide +kernel`): `ring_check` and
  `ring_refines`, two interchangeable processes passing a token with `WF(get p)` for both,
  one node and one edge through the exchange; `nl_side_checks`, `nl_naive_accepts`,
  `nl_rejects`, `nl_ucheck_rejects`, the Spock form of `nlQ`: every side check passes, the
  naive rule accepts and the annotated rule rejects (that the refinement is false there is by
  inspection, not a theorem); `ring_wrong_pi`, `ring_no_rank`, `ring_bad_group`.
- Limits. The conclusion is over the `World`'s lists, as `certify_sound`; the `Act.Run` forms
  (`certify_sound_act`) are not restated for `certifyQS`. `evalS` refuses more than the
  engine (below), and such a model fails `totalS`: inconclusive, not unsound. Product and
  inverse are searched per use, cubic in the group; indexed tables are owed before large
  groups. No corpus model has both a symmetry and fairness, so the two examples are the only
  runs.

The evaluator theorem under it (`formal/SpockIR/SpockIR/`):

- `SymEval.lean`: `evalS`, a restriction of the evaluator the engine runs under a symmetry:
  it refuses (`unsupported`, inconclusive) where the engine may answer. Loops run to
  their end, `choose` refuses several matches over a domain whose order depends on atom
  names, and every read of the order checks that its operands have one type (`Val.compat`).
  `Val.cmp` ignores type ids, so on ill-typed operands `==` is not equivariant (the `example`
  at the end of `Equivariant.lean`); the checks are dynamic, no typing theorem is assumed.
- `SymAgree.lean`: a value of `evalS` is the plain evaluator's value (`evalS_ok`,
  `successorsS_ok`, `initStatesS_ok`, `predicateS_ok`).
- `Rename.lean`: a structural `Val.rename` over `Renaming` (index functions with inverses),
  with `rename_inv` on well-formed values (`Val.WF`: canonical and homogeneous).
- `SymDiag.lean`: a loop under a symmetry fails with one error whatever its element's
  (`symErr`); `Ctx.whySuccessorsS`, `whyPredicateS`, `whyInitStatesS` report the first inner
  error and the path to it. Diagnostics only, no theorem reads them.
- `Equivariant.lean`: for `Renaming.Ok g c` (`g` moves atoms of the `symmetry` types only,
  within each atoms type, and fixes the constants),
  `evalS n c fuel (env.map (rename g)) e = (evalS n c fuel env e).map (rename g)`
  (`evalS_rename`), and for the plain evaluator, where `successorsS s` answers `l`:
  `successors (g • s)` is a permutation of `g • l` (`successors_rename`), and
  `t ∈ successors (g • s) → g⁻¹ • t ∈ successors s` (`successors_rename_inv`, the relativized
  `succ_mem`). Predicates and initial states likewise.
- `Group.lean`: the group laws on well-formed values, `rename_id` and `rename_comp`
  (`(v.rename h).rename g = v.rename (g.comp h)`); `Renaming.Ok` is closed under `id`, `comp`
  and `inv`. `Renaming.ofTable` is the renaming of a table in the certificate's format (per
  type, the images of its atoms) and `Ctx.renamingOk c tbl` a check with
  `Renaming.Ok.of_table`: the constants may hold permuted atoms (quorums) if the renaming
  fixes them. `Ctx.Reps.reach`: if the initial states and the `successorsS` of every
  representative are renamings of representatives, every state the plain evaluator reaches is
  a renaming of a representative; `Ctx.Reps.invariant` carries a predicate over.
- `SymExample.lean`: a three-process model on which `evalS` answers, by kernel evaluation,
  and one with a quorum constant whose generators pass `Ctx.renamingOk` by `decide`.

On 300 states by BFS of each of `voting`, `paxos`, `simplified_paxos`, `fast_paxos`,
`multi_paxos`, `german_control`, `german_data`, `german_cmp_with_mutex`, `braf`,
`flash_with_mutex`, `key_value_store` and `checkpoint_coordination`, `successorsS` and
`predicateS` answer on every state with the plain evaluator's answer, and the transposition
and the rotation of each permuted type pass `Ctx.renamingOk`. (Then, type domains over a type
whose values hold permuted atoms were still refused; rev 4.1 admits those without sets.)

### The symmetric walk diff (rev 4.1)

RFD0007's "The symmetric evaluator" (spock PR 115) makes the engine refuse, under a symmetry,
the code whose answer depends on atom names; the claim is that the engine refuses at least
what `evalS` refuses and answers as it does elsewhere. `spockir.yml`'s `symwalks` job tests
the engine's half on random walks, with spock pinned at `SPOCK_SYM_REV` (test-generation
6dbf680):

- Engine: `tools/spock/sym_walk_dump.rs`, 20 walks of 40 steps of each model with a symmetry,
  run by the code compiled for it. The engine refuses such walks (and walks of a model with
  constraints); `ci/sym_prepare.py` deletes the two refusals in CI's copy only, so each step
  is a concrete step of the symmetric evaluator, without renaming.
- Lean: `spockir symwalks` (`SpockIR/Walks.lean`, `symWalks`): at every walk state,
  `successorsS` and `predicateS`, the plain evaluator's error beside them, and whether the two
  agree where both answer; on the first line, `initStatesS` and its invariants.
- `ci/symdiff.py`: gating where the engine answered (stepped on, evaluated invariants, produced
  an initial state): Lean under the symmetry refuses and the plain evaluator does not
  (`sym_refuses`), Lean errs (`undefined`), the step or initial state is not Lean's, an
  invariant differs, or `evalS` differs from the plain evaluator. An engine error where Lean
  answers is allowed (`stricter`). A walk that errs mid-step keeps no states in the walk API,
  so its model is `engine_errs` and not compared.

Results (Dec 9, spock 6dbf680; corpus models with a symmetry, spock's `symmetry_corpus/`,
symmetry-fuzz seeds 0..299): 107 models agree and none disagrees; 97 end in an engine error
(30 on the initial states, where Lean errs too on 18 and the other 12 err in a state
constraint, which `symWalks` does not evaluate; 67 mid-walk, not placed); 26 are refused at
compile time (sequence comprehensions over permuted atoms). Operator swaps in the IR Lean
reads: 101 of 321 caught.

The first run found one disagreement, multi_paxos `small` (`symmetry = [Replica, Write,
Read]`): `evalS` refused `maps(1..=NUM_COMMANDS, commands())` (a built-in on values with atoms
of Write and Read) and the type domain `c: Command`, where the engine answered, and the
engine's steps there were the plain evaluator's. Both are order-free, so `evalS` was widened
(rev 4.1), with the proofs:

- `unionAll` and `maps` on arguments with permuted atoms (`builtinS`; `rel_unionAll`,
  `rel_maps` in `OpsEquiv.lean`, through `rel_mkSet_of_mem`: a set built from the renamed
  members of another is the renamed set).
- Type domains of finite types without sets (variants, structs, tuples of `Bool`, ranges and
  atoms; `typeValsW`): `typeVals`'s list, when it equals the structural `enumVals` list and is
  a set. `enumVals_closed`: the list is closed under every renaming the context allows, so a
  renaming permutes it (`RD.closed`; `Renaming.Ok.inv` moved here from `Group.lean`).

Still refused, because the answer depends on the order of atom names: sequence comprehensions
over unordered domains, `choose` with several matches over them, `min`/`max` and the other
order-reading built-ins on permuted atoms, sums that overflow in some order, atom literals and
patterns. Also still refused, without being order-dependent: `subsets` on sets with permuted
atoms, and type domains of types with a set in them (no proof that `subsetsOf` lists in
sorted order).

Checking equivariance at generators only is not enough pointwise:
`succ (g h • s)` relates to `succ s` only through `succ (h • s)`, a non-representative; the
theorem above holds at every well-formed state on which `successorsS` answers, and
`LiveSymOn` carries that such states are closed under the renamings (`Pc_S`, `Pa_A`).
A per-model equivariance VC is the other route; it would need SMT trust or proof replay.

## 4. What Spock emits (built, without fairness; the Lean check with fairness is built)

Version 4 is version 3 plus three fields; `nodes` are orbit representatives and `edges[n]`
names the node holding each successor's orbit:

```json
"group": [ [ [t, [i0, i1, ...]], ... ], ... ],
"inits": [ [n, g], ... ],
"pis":   [ [g, ...], ... ]
```

A renaming lists, per permuted type id `t`, the image of each atom in declaration order.
Renaming `g` of the file is `group[g - 1]`; `0` is the identity. `inits` lists each initial
node with each renaming of it, and `pis[n][j]` is the `g` with `g • u = st (edges[n][j])`
for the `j`-th successor `u` of node `n`. No `rep`, `seg` or `wit`: `spockcert` computes
`rep n = f (st n)` and each segment `[rep n, f u]` from its own IR evaluator.

- Engine (`search.rs` `quotient`): after the search, for each representative it takes the
  successors, finds the target by key and tries each renaming until one maps the successor
  to the target's stored state. That costs `|G|` renamings per edge; it avoids tracking
  the permutation during the search, where the kept state for a key can change within a
  level. Self-loops are skipped (stuttering).
- Lean (`SpockSym.lean`): `QFile` = `File` + `grp`, `ig`, `pi`; `Val.rename` renames atoms
  and re-canonicalises sets and maps. `World.ofProgramQ` stops refusing symmetry (constraints
  and views stay refused). `certifyQ := !refused && total (unfolded) && ucheck`, where
  `total` is checked at every `g • st n`, so an evaluator error off the representatives is
  not read as "no successors". `Val.rename` is a `partial def`: the kernel sees an opaque
  function, so `certifyQ_sound` holds for any renaming (`Ren` has no laws), and the
  compiled code is trusted to be that function. It also rules out `decide` examples of
  `certifyQ`. `certifyQ_sound` gives refinement of the spec from the
  unfolded graph with no equivariance hypothesis.
- `spockcert` (`Main.lean` `loadQ`) matches each Lean initial state and successor against
  the file's `inits` and `pis`, then runs `certifyQ`.
- Results (`ci/certs_sym.txt`, run by `ci/certs.sh`):

  | model | representatives | renamings | unfolded nodes | check |
  |---|---|---|---|---|
  | voting three_acceptors | 77 | 12 | 924 | 1.0 s |
  | paxos one_acceptor | 25 | 1 | 25 | 3 ms |
  | german_control two_nodes | 735 | 2 | 1,470 | 0.4 s |
  | german_data two_nodes | 852 | 4 | 3,408 | 1.3 s |
  | braf (not in CI) | 3,316 | 2 | 6,632 | 644 s |

  `ci/cert_sym_mutants.py` checks eight wrong voting certificates make `spockcert` say
  `fail` (a crash does not count): identity renamings on a node's edges, a dropped node, a
  dropped renaming, the group removed (read as version 3), a retargeted edge, a dropped
  edge, no `inits`, and a renaming no edge uses dropped (the group is no longer closed, so
  only the unfolding catches it). Dropping an initial node's non-identity renamings is not
  a mutant there, since voting's initial state is fixed by every renaming.
- Lean, fast mode (`SpockSymFair.lean`, §3): `certifyQS` reads the same `QFile`, with the
  fairness fields of `File` (`rep`, `seg`, `wit`, `q`, `levels`) per representative, and
  `certifyQSIR` checks a program given as a term. `spockcert` does not call it yet: `loadQ`
  builds no fairness fields for version 4.
- Fairness: the engine refuses a certificate for a symmetric model with fairness ("needs
  the annotated ranking"). None of the five models has `fair` declarations.
- Ranking (proposal): today's SCC ranker runs per instance. Under a symmetry it must run on the
  annotated graph, nodes `(n, i)` and edges `(n, i) → (m, π • i)`. We expect a component
  that cannot be ranked to be a fair cycle up to renaming, which unrolled by the order of the
  composite renaming along the cycle gives a concrete lasso; that is completeness of the
  annotated rule, not proved (`LiveComplete` covers the unreduced rule only).

## 5. Views (proposal, not built)

A view keeps the first state per view value. Nothing visible on the reduced graph shows the
hidden fields are harmless, because they are never explored, so no per-certificate check
exists.

Proposal: `ghost` fields. A field declared `ghost` is write-only by a type rule: it may be
read only in writes to ghost fields, never by guards, invariants, `via`, fairness, `changes`
views, effects, or the view. The view is derived (all non-ghost fields), not written. The
certificate's claim is about the erased model, the model with ghost fields removed, and one
generic erasure theorem, proved later over the IR, relates the two. Conditions the erasure
must respect (Fable rev 2):

- Fairness: a step of a fair action that changes only ghost fields is an `<a>` step in the
  full model and a self-loop in the erased one, so WF(a) differs. Either every fair action's
  `changes` view excludes ghost fields, or no step of a fair action changes only ghost
  fields.
- Errors: an error raised while computing a ghost write disappears in the erased model; such
  writes must be total (checked, or refused).
- Closure: the ghost set must be closed under "written from".
- A model with both a symmetry and a view (key = view of the least renaming) stays refused.

Views written as arbitrary functions stay refused.

## 6. Verification condition generator: not now

Fixed-size certificates need no VCs, and the checked mode with its Spock instance needs
neither a VC generator nor a total evaluator, so it comes first. The fast mode needs one
parametricity theorem over the IR, not a VC per model. A VC generator pays off for proofs
about every instance size; for symmetric protocols, cutoff theorems (Leslie has some for
threshold protocols) are a possible cheaper route, not yet evaluated. The prerequisite
shared by the fast mode, ghost erasure and a future VC generator is a total Lean meaning of
Spock IR.

## Open items

1. Annotated ranking in the engine, and a fair symmetric target (RFD0007 names MCKVsnap).
   The Lean check that would accept it is built (`certifyQS`); owed: version 4 with `q`,
   `levels`, `wit` per representative, `loadQ` for them and a `spockcert` mode that runs
   `certifyQS`.
2. A negative where totality fails only off the representatives.
3. Review rev 3 (Fable 4/5, no forged certificate found): `total` without storing the
   unfolded states; structural `Val.rename`; refuse fairness before evaluating instances,
   and only with spec fairness; drop `inits` (the loader can try each renaming); Rust unit
   tests for `quotient`/`rename`; tests for the symmetry-with-fairness and view refusals;
   named `Renaming` types; one copy of the `loadQ` header and verdict print; `ncheck` as
   `qcheck` with identity index maps; examples out of `Sym.lean`.
4. Executable `ucheck` with indexed group elements; `--chunk` for version 4. braf's 644 s for
   6,632 unfolded nodes shows the cost of the unindexed unfolding; ungated it stays out of CI.
5. Completeness of the annotated rule.
6. Done: the relativized `LiveSym` (`LiveSymOn`) and its Spock instance (`QFile.symS`,
   `certifyQS`, §3), with `Renaming.Ok` and closure checked for the certificate's group.
   Left: `SpockSym.lean`'s `partial def Val.rename` replaced by the structural one in the
   checked mode too (then `certifyQ` and `certifyQS` share `Ren` and `certifyQS ⇒ certifyQ`
   is `certifyQS_ucheck`); a typing theorem that well-typed IR passes `evalS`'s checks; the
   `Act.Run` statements for `certifyQS`; product and inverse of group elements by table
   instead of by search; a proof that `nl`'s refinement is false; the machine-closure test
   on the quotient (helpers read through the instance renaming) instead of the unfolding.
7. Ghost fields (§5).
