# F0015 - Certificates for symmetry and view reductions

- Status: Draft rev 2 (Dec 8 2026). Generic Lean part built: `formal/Cert/Cert/Sym.lean`.
  Not built: the Spock instance (`certifyQ`), the emitter, views.
- Reviews (Fable): rev 1 3/5, rev 2 4/5; rev 2's findings applied here.
- Depends on: F0014 (certificate format v2, `LiveOracle`/`LCert`, `spockcert`).
- Thread: "Certify symmetry and view reductions".

## Purpose and scope

F0014 refuses a certificate for a model with `symmetry` or `view` (`ci/certs_refused.txt`:
`braf`, `german_data`, `german_control`, `paxos/one_acceptor`, `voting`). This note says how
a certificate over a reduced graph still proves fair refinement, including WF/SF, and what
Spock must emit. The generic symmetry theorems are built in Lean; the Spock instance, the
emitter and views are proposals (§4, §5).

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
| checked | `ucheck := LiveOracle.check (expand c)`, computed node by node | nothing new | `\|Q\|·\|G\|` unfolded nodes, at least the unreduced state count (stabilisers duplicate); quotient memory and file size |
| fast | `qcheck` | `LiveSym`: renamings are actions, oracle equivariant | quotient time and memory |

The checked mode is not faster than checking an unreduced v2 certificate. Against the
zero-change baseline (engine unfolds the quotient and emits v2), it gains: the engine
explores and ranks only the quotient; the file and checker memory shrink by up to `|G|`;
and the checker validates the symmetry itself, so RFD0007's constant check and the `choose`
warning leave the trusted base. As written, `enc` and `dg` scan the group list, quadratic in
`|G|` (fine at 12, not near RFD0007's 9! cap); an executable `ucheck` with indexed group
elements, proved equal to this one, is owed before large groups.

- `Ren.refines_unfolded`, `Ren.refines_spec_unfolded`: `ucheck` ⇒ fair refinement. No
  hypothesis on the renamings; they need not even be a group action.
- `LiveSym.expand_check`: `qcheck` ∧ `LiveSym` ⇒ `ucheck`. Then `LiveSym.refines_spec`.
- Examples by `decide`: two-process ring (one node, self-loop through the swap),
  three-process ring under `Z/3` with renamed helpers and a strongly fair variant, negative
  certificates (wrong π, missing or flat ranking), the naive-rule counterexample.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.

`LiveSym` quantifies over all states. Spock's `Val` keeps sets and maps as sorted lists, so
a renaming that re-sorts is a group action only on canonical values; the fast mode needs a
relativized `LiveSym` and a theorem that the IR evaluator commutes with atom renaming on
canonical values for programs without `choose` ties. That needs a non-`partial` evaluator
and is not started. Checking equivariance at generators only is not enough pointwise:
`succ (g h • s)` relates to `succ s` only through `succ (h • s)`, a non-representative.
A per-model equivariance VC is the other route; it would need SMT trust or proof replay.

## 4. What Spock must emit (proposal; format owned by F0014)

Format v3, additive:

```json
"symmetry": { "types": ["Acceptor", "Value"] },
"init": [ { "node": n, "g": R } ],
"edges": [ [ { "to": n, "pi": R, "seg": [V, V], "wit": [w] } ] ]
```

`R` is a renaming: per permuted type, the image of each atom in declaration order.

- Engine: RFD0007 keeps the first state found per key, with key = least renaming. For a
  successor `u` of node `n` and target `m`, `π = canon(st m)⁻¹ ∘ canon(u)`, where `canon(x)`
  is a permutation taking `x` to its least renaming (any minimiser works). The kept state
  for a key can change within a level, so compute `π` after the level settles. The seen set
  stores state, key and mark, not the permutation: store it or recompute it.
- Convention, pinned in the format with a round-trip test: `R` lists each atom's image;
  `(g h) • x = g • (h • x)`; `pi` maps the successor to the target's state.
- Coverage: `init` and `edges` cover every element of the Lean `inits` and successor lists,
  in Lean's order, including successors the engine merged.
- Ranking: today's SCC ranker runs per instance. Under a symmetry it must run on the
  annotated graph, nodes `(n, i)` and edges `(n, i) → (m, π • i)`. We expect a component
  that cannot be ranked to be a fair cycle up to renaming, which unrolled by the order of the
  composite renaming along the cycle gives a concrete lasso; that is completeness of the
  annotated rule, not proved (`LiveComplete` covers the unreduced rule only).
- Lean (`certifyQ`, needs no evaluator theorem since `Ren` has no laws): `QFile` = `File`
  + `ig`, `pi`; `World.grp`, the product of permutations of the symmetry types; `World.ren`,
  rename atoms then re-canonicalise, and for instances and helpers rename binders and look up
  the index; `totalU`, which at every `x = g • st n` for `n < size`, `g ∈ G` covers
  `successors x`, `f x`, the spec's successors at `f x`, every spec instance at `f x` and
  helper at `x` with their `changes` views, plus both init calls (otherwise an evaluator error
  read as "no successors" hides steps); `certifyQ := !refusedOther && totalU && ucheck`, with
  `certifyQ_sound` and `certifyQ_total`. `refused` splits: constraints, any view, and
  symmetry without a `QFile` stay refused.
- Corpus targets: the five refused models above have no `fair` declarations, so they test
  only the safety half; on them `qcheck` equals the naive rule. A fair symmetric target is
  needed (RFD0007 names MCKVsnap; a symmetric mutex or token ring port would do).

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

1. Lean Spock instance `certifyQ` (§4), with a negative where totality fails only off the
   representatives.
2. Spock emission and `spockcert` loading; five corpus models plus a fair symmetric target.
3. Executable `ucheck` with indexed group elements.
4. Completeness of the annotated rule.
5. Relativized `LiveSym` on canonical values; evaluator theorem.
6. Ghost fields (§5).
