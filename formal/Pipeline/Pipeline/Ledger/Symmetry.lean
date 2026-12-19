/-!
# F0023 · Symmetry requests at d8c90c3047b03e6fe24544a18af82e616c9a197b

Inventory only. The keys are the 16 entries with `symmetry` in `ignored` in
`research/translation-gaps/inventory.jsonl`. Each row gives the effective declaration
in source order, pairing each atom type with its cardinality. Line numbers are
relative to `spock/`. The group is the product of the full permutation groups.
`open_door` inherits the declaration at line 38 through `..ticketed_entry` at 43.

## What Spock 0.18 checks

All rows use the same rules. These references are under `spock/crates/`.

* `spock_types/src/lower.rs:7800-7814` resolves the list to atom type IDs.
  Lines 448-488 reject ordered atom comprehensions and warn about ambiguous choices.
* `spock_engine/src/search.rs:1761-1781` checks assumptions before constructing
  the symmetry. `spock_engine/src/symmetry.rs:66-130,405-460` omits singleton
  factors from key comparison, bounds the group size and tests constant values
  against generating swaps and rotations. Even when the group is trivial, the
  evaluator still sees the declared types (lines 223-241).
* `spock_engine/src/compile.rs:3001-3032,3087-3094,5137-5169` enforces evaluation
  rules for order-sensitive loops, multiple matches, sequences and sums. The
  design argues equivariance by construction, relying also on the type system
  to prevent naming individual atoms in expressions and patterns
  (`spock/docs/rfds/RFD0007-symmetry-and-views.md:85-87,175-213`).
  The search keys by the least renaming
  (`spock_engine/src/search.rs:141-155`). It does not compare the initial set,
  transition relation and each predicate with their images under every generator.
* `spock/src/main.rs:637-657` returns the IR before search. It gives the proposed
  action via the type domains and `model.symmetry`, without a preservation witness.
  `spock_engine/src/search.rs:2579-2583` refuses certificate construction on the
  quotient. The old version 4 exporter was retired (`spock_engine/src/cert.rs:9-14`).
  Search also refuses liveness under symmetry (`spock_engine/src/search.rs:1781-1796`).

Thus for an independent consumer the 15 nontrivial actions require an assumption
about the evaluator until checked separately. For `paxos.one_acceptor` both
factors act by identity. Neither observation discharges an inventory entry here.
This snapshot is never evidence that a particular search ran or succeeded.

## Proposed discharge

Bind the selected graph, model, atom domains and all requested predicates to
the same IR. Reconstruct generators and verify that they act bijectively, fix
constants and preserve initial membership, admitted steps (including constraints)
and each state and step predicate. A finite check restricted to a domain also
needs checked initial coverage and closure under steps and both renaming directions.
Reject missing cases, evaluation errors and a swap that changes an invariant.

Reuse `TypedTLA.symmetry_quotient_sound_and_complete` for the conjunction of
state predicates with a canonical orbit selector. Step predicates need their own
edge argument. Keep refinement and temporal obligations separate. For the fragment
supported by `Pipeline.IR.verifyIRSym_sound`, investigate replay on the exact
translated model first. That theorem concerns Lean's checked reduction. It does
not turn a Rust search result into a certificate. Leave unsupported reductions
explicitly assumed and retain the original ignored keys until the ledger can
account for each request.
-/

namespace Pipeline.Ledger.Symmetry

/-- Audit notes, with no conversion to a safety verdict. -/
inductive Evidence where
  | assumed
  | identityOnly
  deriving DecidableEq

structure Declaration where
  key : String
  line : Nat
  factors : List (String × Nat)
  evidence : Evidence

def inventory : List Declaration := [
  ⟨"examples/museum_capacity.spock open_door", 38, [("Visitor", 3)], .assumed⟩,
  ⟨"examples/museum_capacity.spock ticketed_entry", 38, [("Visitor", 3)], .assumed⟩,
  ⟨"specs/braf.spock braf", 313, [("Symbol", 2)], .assumed⟩,
  ⟨"specs/checkpoint_coordination.spock failure", 357, [("Node", 3)], .assumed⟩,
  ⟨"specs/checkpoint_coordination.spock three", 345, [("Node", 3)], .assumed⟩,
  ⟨"specs/fast_paxos.spock four_replicas", 222, [("Replica", 4), ("Value", 3)], .assumed⟩,
  ⟨"specs/flash_with_mutex.spock mc", 1170, [("Node", 2), ("Data", 2)], .assumed⟩,
  ⟨"specs/german_cmp_with_mutex.spock two_nodes", 210, [("Node", 2)], .assumed⟩,
  ⟨"specs/german_control.spock two_nodes", 173, [("Node", 2)], .assumed⟩,
  ⟨"specs/german_data.spock two_nodes", 278, [("Node", 2), ("Data", 2)], .assumed⟩,
  ⟨"specs/key_value_store.spock medium", 151, [("TxId", 2)], .assumed⟩,
  ⟨"specs/multi_paxos.spock mc", 531, [("Replica", 3)], .assumed⟩,
  ⟨"specs/multi_paxos.spock small", 516, [("Replica", 3), ("Write", 1), ("Read", 1)], .assumed⟩,
  ⟨"specs/paxos.spock one_acceptor", 215, [("Acceptor", 1), ("Value", 1)], .identityOnly⟩,
  ⟨"specs/simplified_paxos.spock four_replicas", 165, [("Replica", 4), ("Value", 3)], .assumed⟩,
  ⟨"specs/voting.spock three_acceptors", 136, [("Acceptor", 3), ("Value", 2)], .assumed⟩
]

#guard (inventory.map (·.key)).eraseDups.length == 16 && inventory.length == 16
#guard inventory.all fun d =>
  !d.factors.isEmpty && (decide (d.evidence = .identityOnly) == d.factors.all (·.2 == 1))

end Pipeline.Ledger.Symmetry
