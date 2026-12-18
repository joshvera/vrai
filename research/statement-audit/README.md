# Statement audit for #440

The public theorem is
`Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.selectedCases`.
The [policy](../../formal/Pipeline/Pipeline/TrustedStatement.lean) applies
only its five selection entry points to this statement. The original
nine translation and safety entry points remain separate. Both
`checkedSound` and `checkedComplete` await their own statement reviews.

At whole-bodies `1a2a541ed`, the signature and the five entry points
each reach the same 6,120 declarations including the Lean libraries.
The table lists exact project module owners. A module's presence does
not grant permission to all its declarations.

| Scope | Shared | Exclusive | Total |
| --- | ---: | ---: | ---: |
| Selection | 16 | 39 | 55 |
| Translation and safety | 16 | 21 | 37 |

There are 76 distinct project modules. The 42 additions to the original
34 are the 39 selection-only modules and three split translator modules.
`Tr.Expr.Scalar` is shared. `Tr.Expr.Actions` and `Tr.Expr.Bindings` occur
only on the translation side.

For review, run `just experimental-statement-audit` and
`just experimental-statement-controls` in `formal/Pipeline`. Each of the
92 withholding checks must name the withheld owner. The controls also
reject `OpenVisit.missingRecord` from the module that defines `Named`,
the internal `requestNamedCases` and `requestCoverage` corollaries,
and the conditional `BodySound.familySound` theorem.

## Shared owners

- `Pipeline.Surface.Front`
- `Pipeline.Surface.Limits`
- `Pipeline.Surface.Tr.Base`
- `Pipeline.Surface.Tr.Cx`
- `Pipeline.Surface.Tr.Expr.Scalar`
- `Pipeline.Surface.Tr.Model`
- `Surface.Check.Base`
- `Surface.Check.BoundSyntax`
- `Surface.Check.Expr`
- `Surface.Check.Model`
- `Surface.Effects`
- `Surface.Pure`
- `Surface.Syntax`
- `TypedTLA.Eval`
- `TypedTLA.Mode`
- `TypedTLA.Syntax`

## Selection only

- `Pipeline.Surface.Tr.Whole.Records.BodyActionChild`
- `Pipeline.Surface.Tr.Whole.Records.BodyActionControl`
- `Pipeline.Surface.Tr.Whole.Records.BodyActionFailure`
- `Pipeline.Surface.Tr.Whole.Records.BodyArmPlan`
- `Pipeline.Surface.Tr.Whole.Records.BodyBinderRequirements`
- `Pipeline.Surface.Tr.Whole.Records.BodyCalls`
- `Pipeline.Surface.Tr.Whole.Records.BodyChoiceInput`
- `Pipeline.Surface.Tr.Whole.Records.BodyCollection`
- `Pipeline.Surface.Tr.Whole.Records.BodyCompound`
- `Pipeline.Surface.Tr.Whole.Records.BodyDomainSize`
- `Pipeline.Surface.Tr.Whole.Records.BodyDomains`
- `Pipeline.Surface.Tr.Whole.Records.BodyHistory`
- `Pipeline.Surface.Tr.Whole.Records.BodyInvoke`
- `Pipeline.Surface.Tr.Whole.Records.BodyKeys`
- `Pipeline.Surface.Tr.Whole.Records.BodyLayoutDepth`
- `Pipeline.Surface.Tr.Whole.Records.BodyLayoutDiagnosis`
- `Pipeline.Surface.Tr.Whole.Records.BodyLayoutPath`
- `Pipeline.Surface.Tr.Whole.Records.BodyLimits`
- `Pipeline.Surface.Tr.Whole.Records.BodyMembership`
- `Pipeline.Surface.Tr.Whole.Records.BodyPathVisit`
- `Pipeline.Surface.Tr.Whole.Records.BodyPatternFailure`
- `Pipeline.Surface.Tr.Whole.Records.BodyRecordRow`
- `Pipeline.Surface.Tr.Whole.Records.BodyRecordVisit`
- `Pipeline.Surface.Tr.Whole.Records.BodyRecursive`
- `Pipeline.Surface.Tr.Whole.Records.BodyRemaining`
- `Pipeline.Surface.Tr.Whole.Records.BodyRequirements`
- `Pipeline.Surface.Tr.Whole.Records.BodySetInput`
- `Pipeline.Surface.Tr.Whole.Records.BodySiteFailure`
- `Pipeline.Surface.Tr.Whole.Records.BodySites`
- `Pipeline.Surface.Tr.Whole.Records.BodySpans`
- `Pipeline.Surface.Tr.Whole.Records.BodyStatementVisit`
- `Pipeline.Surface.Tr.Whole.Records.BodyValueBranch`
- `Pipeline.Surface.Tr.Whole.Records.BodyValueOperands`
- `Pipeline.Surface.Tr.Whole.Records.BodyValues`
- `Pipeline.Surface.Tr.Whole.Records.BodyVisitCore`
- `Pipeline.Surface.Tr.Whole.Records.BodyVisitFailure`
- `Pipeline.Surface.Tr.Whole.Records.BodyVisits`
- `Pipeline.Surface.Tr.Whole.Records.CacheCoherence`
- `Pipeline.Surface.Tr.Whole.Records.CacheEquality`

## Translation and safety only

- `Pipeline.Fx`
- `Pipeline.Model`
- `Pipeline.Surface.Ast`
- `Pipeline.Surface.Entries`
- `Pipeline.Surface.Erase`
- `Pipeline.Surface.Handles`
- `Pipeline.Surface.Meaning`
- `Pipeline.Surface.Tr.Accept`
- `Pipeline.Surface.Tr.Expr`
- `Pipeline.Surface.Tr.Expr.Actions`
- `Pipeline.Surface.Tr.Expr.Bindings`
- `Pipeline.Surface.Tr.Full`
- `Pipeline.Surface.Tr.Fx`
- `Pipeline.Surface.Tr.Pattern`
- `Pipeline.Surface.Tr.Props`
- `Pipeline.Temp`
- `Pipeline.Typing`
- `TypedTLA.Actions`
- `TypedTLA.Inductive`
- `TypedTLA.Order`
- `TypedTLA.TypingM`
