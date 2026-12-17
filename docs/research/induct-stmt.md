# F0019, #440. Statement induction, checkpoint 1

[BodyStmt](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmt.lean)
uses the actual checker runs underneath [the proposed statement](whole-bodies.md).
The `experimental-whole-batch` recipe builds it. The two local examples
show the translation goals. They export no claim of soundness.

## Enumeration

[Syntax](../../formal/Surface/Surface/Syntax.lean#L102) has one block
constructor, `mk stmts tail span`, and three statement constructors.
Both inductions eliminate `Stmt` without a default case. The following
rows split them by the [checker](../../formal/Surface/Surface/Check/Expr.lean#L2088).
Each open row has one explicit `sorry` in the examples.

| Checker branch | Translation step or rejection |
| --- | --- |
| `blockAt`, empty list | `valueNil` passes the checked tail term through unchanged. |
| `blockAt`, `let_`, single name without annotation | `valueName` consumes the expression child before extending the environment. |
| `blockAt`, `let_`, annotated name | Open. Replay the annotation in the final unit, including the bare `Self` exception. |
| `blockAt`, `let_`, wildcard or tuple | Open. Bind `_` as a name, descend through nested tuples and use `trBlockAt` for the suffix. |
| `blockAt`, `require` | Impossible by `valuesInduction`. |
| `blockAt`, `requireLet` | Impossible by `valuesInduction`. |
| [stepBlockAt](../../formal/Surface/Surface/Check/Expr.lean#L2680), empty list | `actionNil` preserves the tail at the same continuation. |
| `stepStmtAt`, `let_`, `one_of(maps(d,r))` | Open. Closed picks or symbolic fallback. |
| `stepStmtAt`, `let_`, other `one_of` | Open. Set draw with a name. |
| `stepStmtAt`, `let_`, bound action with a path | Open. Resume under the result binding. |
| `stepStmtAt`, `let_`, bound action without a path | Open. Bind the step tuple before destructuring. |
| `stepStmtAt`, `let_`, ordinary value with a simple name | Open. Translate the RHS and bind the name. |
| `stepStmtAt`, `let_`, other ordinary pattern | Open. Wrap bindings in pattern order. |
| `stepStmtAt`, `require` | `guardRun` recovers the Boolean check and its post-state. `guardCons` guards the translated suffix. |
| `stepStmtAt`, `requireLet` | Open. The checker rejects an exhaustive pattern. Only the matching suffix receives the bindings. |

`blockRun` retains the loss of literal status for nonempty value blocks.
`stepBlockRun` keeps the action scope around the whole loop. `stepsCons`
and `valuesCons` recover each intermediate checker state. The folds keep
checker depth constant and quantify over independent translation fuel.

## Tail and branch boundaries

* [stepBranchAt and stepAt](../../formal/Surface/Surface/Check/Expr.lean#L2799)
  dispatch a block or another step. `actionBlock` and `valueBlock` lift block
  results. `actionIf` preserves both guards in order. `valueIf` uses the
  recorded join type. The checker flattens else-if chains and rejects a
  missing else in both modes. Extracting the children from that loop remains open.
* There is no assignment or early-return statement. Each branch returns
  its tail. A field update uses `ExprKind.struct` with a base. For init
  and next, `returnStruct` passes the result to the continuation and
  `stateResult` discharges the top return. The record child must still
  derive the row for construction, variable spread or computed spread.
  `returnSelf` proves the receiver leaf directly.
* The step child also covers `random` with a value block, `any` with
  binders and either arms or a block, exhaustive `match_`, tail action
  calls and the fallback value at the state type. Boolean `all` and
  `exists_` are rejected as steps. These are dependencies of the tail
  hypothesis. No statement case claims a proof for those families.

## Open lookup laws, round 8

These are obligations on reached sites. The names below describe the
needed equations and make no claim that a corresponding lemma exists.

* **Annotation replay.** Compare `Check.tyAt` at the original site with
  `Cx.letAnnotation` for ordinary lets and `Cx.annTy` for bound actions
  and choices. A bare `Self` in an ordinary let needs the recorded RHS
  struct owner. Otherwise establish agreement or `AnnotationScope`.
  A cache hit in `aliasTys` or `constTys` must agree with fresh resolution
  under the applicable substitution in the declaration unit. Reusing a
  name alone does not establish this.
* **Constant bound owner and range equality.** For each constant endpoint
  recover its defining unit and declaration through imports. Equality of
  range types must preserve both effective bounds, including the exclusive
  upper adjustment. This matters for annotation replay, state layouts
  and the closed-key strategy of `one_of(maps(...))`.
* **Action resolution and signature.** Relate the checker probe after the
  annotation to `calledAction` and `actionOf` in the effective instance.
  Preserve negative results for ordinary values and the return layout for
  bound names and tuples.
* **Expression and pattern lookup.** Recover effective type, resolution,
  pattern and coercion writes independently, including fallback reads.
  The set element, scrutinee, pattern bindings, tail type and branch join
  each need their own site. The `plain` premises on `returnSelf`,
  `valueBlock` and `valueIf` still need local absence of a coercion or
  the separate conversion case. Record children need field owner and
  layout agreement for explicit and inherited fields.

## Proof boundary

The inductions use `BodyLimits.roots st = .ok rs` to recover occurrence
uniqueness. The examples use `StmtReached`, a local projection of the
[proposed shared judgment](whole-cache-coherence.md#shared-reachability-judgment).
`Entry` identifies init, next or an indexed test and witnesses block entry.
`StmtPath` starts with the root allowance and follows the two structural
edges proved here. A guard preserves the target context. A simple value
let checks the RHS before the pattern and extends the context at the
RHS layout. The child hypotheses supply the expression translation and
post-check frame. The induction constructs the suffix premise from the
intermediate checker state, the remaining run and the inherited result.

The old premise could hold only at the full block in
`let _ = true; true`. Neither the empty suffix nor the name case had
to apply. Three Lean regressions check the replacement.

* `noBoolAsInt` uses the effective result of `values` at **every** suffix,
  including the whole nonempty block.
* `noBoolToIntReturn` rules out `Out.top .int` for a Boolean step.
  `Handles` identifies the top handler by layout. `handlesTerm` proves
  that it accepts every term of that type in any target environment.
* `receiverPresent` recovers the receiver and its checked layout even
  after a fresh extension. A missing or unbound receiver is impossible.

The local path covers request blocks and their guard and simple value
let prefixes. The shared derivation must still identify the committed
visit inside `checkModel`, extend paths through the open cases and nested
bodies, and handle saved callers and Boolean observations. The examples
assume a successful scan. The list length gives a lower bound on fuel
usage. The full cost proof and the derivation of the frame and child
hypotheses from the trace remain open.

Follow the [rule inventory](whole-body-rules.md#patterns-domains-and-steps)
for `AnnotationScope`, `ChoiceName`, `NatChoice`, `RefutableBinding` and
the applicable pattern, call, record and fuel limits. No new refusal is
introduced here. Deriving the hypotheses from model checking, proving
the limit split and recovering the admitted models from the general
result remain outside this checkpoint.
