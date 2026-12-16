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

## Statement and count

The [selection](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Paired/Frame.lean)
requires the recording checker to connect a single source refinement to
the imported spec, both pairs of action keys and the receiver mapping.
The [proof tactic](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Paired/Replay.lean)
replays individual table reads using the translator’s equation lemmas.
This shares layout and body proofs across units without changing the
translator. Each target is written separately from the input tables.

[Admitted](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Paired/Model.lean)
requires exact typed acceptance with `ignored = ["refines"]` and
`trRefine st 0` success with the same concrete model, the expected
abstract spec and the exact typed mapping. The imported increment keeps
the default deadlock check. Lock contributes no sibling model invariant.
The racy increment can still lose an update.

The paired census adds one witness for `increment_racy.two_threads` and
one for `peterson.two_procs`, totaling 2/264. The separate
[Whole.Records](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean)
count stays at 2/264 with #434. The [controls](../../formal/Pipeline/scripts/WholeRefinementTest.lean)
run in `whole-model-refusals` on both original graphs. Changing only the
mapping or removing the refinement leaves the concrete model unchanged.
The first mutation changes the translated mapping and the second removes
the refinement. Missing action and mapping resolutions also fail their
respective translations.
