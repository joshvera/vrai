# Draft activation of the #440 statement audit

[The patch](activate.patch) targets [#491 at `16b1a234`](https://github.com/vrai-lang/vrai/pull/491).
It is unapplied. At [the #440 milestone](https://github.com/vrai-lang/vrai/blob/51d272505d64de2ef70ae3cb135c53241954601d/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyFamilySound.lean#L247-L257)
all three public theorems are still missing. `BodySound.familySound` proves
`Sound (checkedBodies layout)` given mode, layout, expression and remaining
statement proofs. The draft uses this conditional theorem as a rejection
control. Its proof can contribute to a public theorem.

## Before activation

Confirm the three names in [TrustedStatement.lean](../../formal/Pipeline/Pipeline/TrustedStatement.lean#L9-L12).
They share the prefix `Pipeline.Surface.Tr.Fragment.Whole.Records`.

| Name | What needs review |
|---|---|
| `checkedCases` | The [proposed split](https://github.com/vrai-lang/vrai/blob/51d272505d64de2ef70ae3cb135c53241954601d/docs/research/whole-bodies.md#L16-L26) mentions `BodyLimits.roots`, `InputFor` and `Covered`. These dependencies would fail the audit. |
| `checkedSound` | The proposed conclusion itself mentions [`Records.Sound`](https://github.com/vrai-lang/vrai/blob/51d272505d64de2ef70ae3cb135c53241954601d/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean#L11-L38). Discharging every premise of `familySound` still leaves this proof-side dependency. |
| `checkedComplete` | This admission name is provisional. The existing `complete` and `atomsComplete` require grammar evidence and remain negative controls. |

The public statements must express the promised selection, limits and
translation guarantees using reviewed checker, translator and semantics
definitions. Moving a forbidden dependency behind a definition still fails.
Keep the nine entry points and 34 project modules unchanged.

## Switch

The draft imports `Pipeline.Surface.Tr.Whole.Records.BodyFamilySound` in
[`Pipeline.StatementAudit`](../../formal/Pipeline/Pipeline/StatementAudit.lean).
That is the shared import for the control. Add the actual headline modules
there if they are separate. The full and standalone scripts get the import
through `Pipeline`. The fragment script imports the audit directly.

Both gates call `StatementAudit.run` and the fragment recipe requires its
success line. The standalone check already calls `run`. The patch removes
`reviewGate` and the all-missing exception.

At activation, run `just experimental-statement-audit` and
`just experimental-statement-controls` in `formal/Pipeline`. Verify that
losing one or all three declarations fails, then check the hosted
`experimental-fragment` and `lean-full` runs on the same head.
