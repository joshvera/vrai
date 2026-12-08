# F0015 - Certificates for symmetry and view reductions

- Status: Draft rev 1 (Dec 8 2026). Lean part built: `formal/Cert/Cert/Sym.lean`.
- Depends on: F0014 (certificate format v2, `LiveOracle`/`LCert`, `spockcert`).
- Thread: "Certify symmetry and view reductions".

## Purpose and scope

F0014 refuses a certificate for a model with `symmetry` or `view` (`ci/certs_refused.txt`:
`braf`, `german_data`, `german_control`, `paxos/one_acceptor`, `voting`). This note says how
a certificate over a reduced graph still proves fair refinement, including WF/SF, and what
Spock must emit. Symmetry is built in Lean; views are a proposal (§5).

## 1. What the literature says

- The quotient graph is sound for safety, not for liveness under fairness. A cycle through
  orbit representatives may rename the processes on every lap, so "process `p` is treated
  fairly" cannot be read off it. The TLC manual: "Do not tell TLC both to assume symmetry and
  to check liveness"; Lamport (tlaplus group, 2015): TLC may miss liveness errors then.
- Emerson and Sistla, "Utilizing symmetry when model-checking under fairness assumptions"
  (TOPLAS 1997), Gyuris and Sistla (CAV 1997) and their SMC checker (TOSEM 2000) keep
  fairness by recording, per quotient edge, the permutation of process indices.
- We found no machine-checked symmetry reduction for liveness. RFD0007 cites the same papers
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
| checked | `ucheck := LiveOracle.check (expand c)`, computed node by node | nothing new | quotient memory, unreduced time (\|G\| successor calls per representative) |
| fast | `qcheck` | `LiveSym`: renamings are actions, oracle equivariant | quotient time and memory |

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
and is not started. Checking equivariance at generators only is not enough pointwise.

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
  is the permutation the engine found for `x`'s least renaming.
- Ranking: today's SCC ranker runs per instance. Under a symmetry it must run on the
  annotated graph, nodes `(n, i)` and edges `(n, i) → (m, π • i)`. A component that cannot
  be ranked is a fair cycle up to renaming; unrolling it `ord(π)` laps gives a concrete
  lasso, so the engine can report liveness under symmetry, which RFD0007 refuses today.
- `spockcert`: in checked mode, `World.total` must hold at every unfolded node `g • st n`,
  not only at representatives, or an evaluator error read as "no successors" would hide
  steps. `World.refused` stops refusing symmetry when a `QCert` is given.
- Corpus targets: the five refused models above.

## 5. Views (proposal, not built)

A view keeps the first state per view value. Nothing visible on the reduced graph shows the
hidden fields are harmless, because they are never explored, so no per-certificate check
exists. Proposal: certify only views that drop write-only fields (history variables, trace
counters): fields read only in writes to dropped fields, and not by guards, invariants,
`via`, fairness or the view. Then the model with the fields removed (a sliced program) is
certified as usual, and the full model refines it through the projection. The slicing is a
front-end transform, trusted like RFD0005's lowering until an IR evaluator theorem proves
it. Views that drop fields Next reads stay refused.

## 6. Verification condition generator: not now

Fixed-size certificates need no VCs. The fast mode needs one parametricity theorem over the
IR, not a VC per model. A VC generator pays off for proofs about every instance size; for
symmetric protocols, cutoff results (Leslie) may get there more cheaply. The prerequisite
shared by the fast mode, views and a future VC generator is a total Lean meaning of Spock IR.

## Open items

1. Spock emission and `spockcert` loading in checked mode (§4), five corpus models.
2. Relativized `LiveSym` on canonical values; evaluator theorem.
3. Views (§5).
