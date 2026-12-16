# Vrai reviewer checklist

Read [Verify and hand off](../../AGENTS.md#verify-and-hand-off), the linked issue, the affected F-numbered designs, and the author's evidence. Apply Evidence to every PR and use every lane that the diff touches.

## Evidence (all lanes)

- [ ] Confirm the intended target branch and SHA, actual merge base, implementation base, and proposed head.\
  Why it matters. The diff and baseline evidence must describe the revision under review.
- [ ] Inspect the full diff and surrounding source, including tests, generated files, docs, and conflict resolutions. Check scope and ownership overlap.\
  Why it matters. Integration and adjacent code can change guarantees outside the author's summary.
- [ ] State the guarantee, trace the production entry points, and try the smallest plausible counterexample. Check relevant empty inputs, partial evidence, cancellation, unknowns, and limits.\
  Why it matters. A working primary path can coexist with a bypass or a false success.
- [ ] Check that each changed behavior has a semantic failure on the exact base in a separate checkout and a corresponding pass on the head. For a new check, a seeded fault may instead demonstrate failure if it breaks the path the recipe runs.\
  Why it matters. The failing assertion must expose the intended defect. Build and environment failures establish only that the run failed.
- [ ] Check positive, negative, and boundary controls against production entry points. Require checks to fail on zero cases and compare typed fields. For Python checks, verify failure still works under `PYTHONOPTIMIZE=2`.\
  Why it matters. Controls catch false passes from empty inputs, loose comparisons, or assertions removed by optimization.
- [ ] Require a coverage gate that proves a clean control observed the target behavior. Verify that a matching run completes required sealing and publication.\
  Why it matters. A run can look clean after missing the behavior or skipping the step that records the result.
- [ ] Verify that scripts and repeatable tool invocations live in repository or subproject `justfile` recipes, and that docs and PR text name the recipes. Check real end-to-end runs of new recipes, including applicable fresh builds.\
  Why it matters. Reviewers and CI need a repeatable path that has actually run.
- [ ] Verify that new verification features and checks ship behind an experimental flag, with experimental wording in help and docs. Require linked evidence of failure on a model that breaks the check and a clean full-corpus CI run before public exposure.\
  Why it matters. A public check needs both a non-vacuity demonstration and evidence that it works across the corpus.
- [ ] Check exact commands, tool versions, output, exit codes, and counts. For executed binaries, check recorded SHA-256 digests, label other digest algorithms explicitly, and read Git inputs with replacement refs disabled.\
  Why it matters. Reproducible evidence ties observed results to specific inputs and binaries.
- [ ] Check that changed inputs invalidate cached evidence and that comparisons account for every model and result by identity and disposition.\
  Why it matters. Stale results and silently dropped cases can produce a false pass.
- [ ] Check the applicable gates in the [build instructions](../../README.md#build), record skips and inconclusive runs, and verify that deliberate deferrals have linked `shortcut` issues in the affected design.\
  Why it matters. Readers need to see what evidence exists and what would close each deliberate gap.

## Lean / proofs

- [ ] Read the theorem statements and actual hypotheses against the affected design. Check assumptions, constraints, fairness, and non-vacuity where applicable.\
  Why it matters. A successful proof establishes the stated theorem under its hypotheses.
- [ ] Check for new `sorry`, weakened assertions, broadened exceptions, and new trust in compiled evaluation, external translations, or axioms. Verify generated artifacts against pinned inputs.\
  Why it matters. A changed trust boundary or stale generated module can change the guarantee.
- [ ] Separate theorem evidence, trusted assumptions, differential results, and observed binary behavior. Check which full proof, axiom audit, and differential jobs ran.\
  Why it matters. Each type of evidence supports a different claim.

## Rust engine

- [ ] Compare the Rust behavior with the typed source meaning and relevant Lean semantics. Check checked `i64` arithmetic, evaluation order, and error behavior.\
  Why it matters. Low-level evaluation changes can alter a model's observable result.
- [ ] Check hot paths for added search work, solver calls, and changed defaults. Compare performance runs with equivalent inputs and settings.\
  Why it matters. Extra work in a hot path can multiply across a search, and different workloads can hide that cost.

## Trace / replay / capture

- [ ] Check that replay and report validation reject absent as well as incorrect observations, and that the report schema carries every field the claim relies on.\
  Why it matters. Comparing only present fields can let incomplete evidence pass.
- [ ] Follow capture, sealing, publication, and replay through the relevant success and failure paths. Check ordering, truncation, and errors at those boundaries.\
  Why it matters. Partial output can look complete to the next stage.

## Research fixtures

- [ ] Count distinct witnesses and misses by cause. Keep multiple differing fields on one witness in the same count when they reflect the same cause.\
  Why it matters. Counting field differences as separate misses inflates the result.
- [ ] Check that fixtures exercise the real path, identify their inputs and controls, and limit conclusions to the cases observed.\
  Why it matters. A fixture demonstrates what happened in its exercised cases.

## Docs / design

- [ ] Compare status and inventory entries with the current state of every open PR they cover, and recount totals after adding entries.\
  Why it matters. Stale dispositions and counts distort the status readers use to make decisions.
- [ ] Resolve every decision the design or matrix depends on before treating it as settled. Name the decision, its owner, and what changes for each answer.\
  Why it matters. Reviewers need to know which commitments depend on the outcome.
- [ ] Check public wording against the evidence and explain any Rust and Lean disagreement in the affected design. Follow [REVIEW.md](../../REVIEW.md) for changes to reviewed statements.\
  Why it matters. Public claims must stay within the established guarantee, and only a human reviewer signs a claim.

## Fix rounds

- The independent reviewer classifies each finding as blocking or
  non-blocking and records the reason in the review. Name the affected
  requirement or guarantee, the concrete consequence and what would
  resolve it.
- A finding blocks when it identifies a material defect against the
  original brief, an affected guarantee or an applicable repository
  rule. This includes unsound or vacuous checks, regressions, false
  passes and materially misleading evidence, even when the reported
  conclusion happens to be correct. Use BLOCKED ON EVIDENCE when the
  available evidence cannot establish the required result.
- Record additional hardening and improvements outside those conditions
  as non-blocking. They do not trigger a fix round.
- The author answers each blocker with a fix and regression evidence or
  with counterevidence. The reviewer records its disposition. The
  coordinator records unresolved disagreements in the PR or linked
  issue and escalates disputed scope or guarantee changes to Josh.
- When findings share a cause, address that cause together. Check the
  other paths that rely on the same assumption.
- After two fix rounds, pause before authorizing a third. The advisor
  reviews the original brief, findings, changes and remaining evidence
  gaps. Record whether to continue, narrow the scope or restart, and
  state the acceptance conditions for the next review. An advisory
  scope check does not waive a blocker or replace independent review.
- On recheck, verify the outstanding findings and inspect the changes
  for regressions. Report new material defects. Do not require unrelated
  improvements as a condition of acceptance.

## Verdict

- **READY** when you inspected the proposed head and found no material issue or evidence gap.
- **CHANGES REQUIRED** when you can identify a material defect or a violated repository rule.
- **BLOCKED ON EVIDENCE** when missing or inconclusive inputs prevent a verdict. Name the missing evidence and how to obtain it.

Record the target SHA, merge base, reviewed head SHA, and evidence inspected. Distinguish what you observed from what the author reported. Each finding names the reviewed SHA, `file:line`, concrete consequence, and smallest reproducer with the expected observation. State what would resolve the finding. Recheck changed heads and escalate unresolved scope or guarantee changes to Josh.
