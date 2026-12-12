# Decision index

Record durable choices here. Link the design or PR that contains the reasoning. Include the date, scope and what would justify revisiting the decision.

## 2026-12-11 — Typed translation

[Cutover 7f04ab1](https://github.com/joshvera/vrai/commit/7f04ab1) removed the old elaborator. Use the typed translator as the reference meaning to avoid maintaining two definitions. Shipping a Lean front end in the Rust binary remains a [separate proposal](https://github.com/joshvera/vrai/issues/40).

## Lowering validation

[PR #67](https://github.com/joshvera/vrai/pull/67) uses a per-model check to connect exported IR to the typed model. See [F0020](F0020-lowering-validation.md) before extending the claim to new verdicts or changing the trusted boundary.
