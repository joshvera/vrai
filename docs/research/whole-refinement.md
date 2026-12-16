# A named model with one imported refinement (#248)

Start with `increment_racy.two_threads`, then instantiate the same rule for
`peterson.two_procs`. Both import the exact spec source of an existing
witness. The increment has two guarded actions and no user invariant.
Peterson adds six match arms and a quantified invariant.

## Candidates at a059da7d

I matched 153 exported graphs against all 264 unique file and model keys in
the [inventory](../../research/translation-gaps/inventory.jsonl). The export
predates this base. The corpus sources and inventory are unchanged. Set aside
160 inline action lists and 50 inherited models. Of 47 named selections,
29 declare atoms only, 10 constants only and 4 both. This leaves the two
witnesses from #422 and #434 and the two candidates below. Of seven
assumption-only models, six declare atoms or constants.

| Rank | Shared proof obligation | Remaining models |
| --- | --- | --- |
| 1 | One imported spec and a receiver mapping | 2, `increment_racy` and `peterson` |
| 2 | Stateless recursive relation and sequence helpers | 1, `transitive_closure.up_to_three` |

The larger named sibling groups (`replicated_log` 8, `acp_nb` 6, `acp_sb` 5,
`ewd998` 4) all require atoms or constants. Leave those inputs and
`FromInline` to fragment-preservation. Keep this rule in a separate module.

## Proposed statement and count

Require unique source selection, a successful recording check, and independent
layout, body and resolution evidence for both units. Tie the sole source
refinement to `st.refined[0]?`, including the imported spec, action keys and
mapping signature. Parameterize the earlier layout proofs by unit and type
IDs. The imported spec supplies its own actions and generated checks.
It must not inherit the sibling model's deadlock override or user invariant.

Derive exact typed `accept` output with [`ignored = ["refines"]`](../../formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L138)
**and** [`trRefine st 0`](../../formal/Pipeline/Pipeline/Surface/Tr/Refine.lean#L67)
success with that same concrete model, the independently specified abstract
model and the exact typed mapping. Neither success is a premise. Test missing
resolution, a changed mapping and a dropped refinement on the original graphs.

Count only paired successes in a separate census. Projected delta is +1,
then +2 cumulative. [Whole.Records](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean#L45)
still requires an empty ignored list and stays at 2/264 including queued #434.
The claim concerns translation only. The racy increment can lose an update.
If review requires zero ignored entries even with a separate refinement proof,
the sole independent candidate is `transitive_closure.up_to_three`.
