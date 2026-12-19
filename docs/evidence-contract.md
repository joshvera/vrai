# Verification evidence contract

Status: experimental, behind the `spock_report/experimental-evidence` feature. It implements roadmap §5.2 to §5.5. It uses the [F0023](F0023-property-ledger.md) aggregation function and exit conventions, with one departure, described under "Departure from F0023 §4". The CLI's report schema is `vrai.evidence-report/1`. The CLI does not consume it yet.

The contract lives in `spock/crates/spock_report/src/evidence.rs` and `evidence/wire.rs`, outside the search loop. It reads results and never runs a search. Its purpose is to keep a Rust-only success from reading as a certified success.

## What the #558 driver produces

The driver prints one `wire::CertificationRecord` (schema `vrai.certification/1`) for the selected model. The record carries:

- `identity`: the `RunIdentity` the invocation gave the driver, unchanged. It binds the entry, model and bindings, the source graph digest, the settings digest, the execution profile, tool revisions, the certification toolchain, strategy and assumptions, and a fresh invocation id.
- `scope`: `typed_model` or `source_model`.
- `outcome`: exactly one of the following.
  - `safe`: carries `covered`, the `RequestKey` of every resolved invariant and step property, each exactly once; `obligations`, the number discharged (more than zero); and `receipt`, the artifact digest the checker saw.
  - `violation`: carries the violated `key`, its `origin` (the model and bindings captured with the raw witness, not reconstructed from the request), the `trace` digest and the `receipt`.
  - `unsupported`: the first specific reason, and the requests it names.
  - `inconclusive`: the exhausted resource or open obligation.

Collector and transport failures are not one of these four outcomes. The driver exits abnormally or prints nothing, and the CLI reports `EvidenceError`, never `unsupported`.

The record is untrusted. `wire::decode_certification` rejects unknown fields, other schemas (including `vrai.property-ledger/1` and the legacy collector output) and invalid identity components as `Malformed`. A successful decode gives a `CertificationCandidate` and nothing more.

## What the CLI consumes

The CLI builds the expected `RunIdentity` and the independent `RequestInventory` itself, before it reads anything the driver printed. It records the independent checker process's result as a `CheckerVerdict`: accepted with a receipt, refused, failed, timed out, or not run. Then it calls:

```rust
evidence::accept(candidate, checker, &Expected { identity, inventory, scope })
    -> Result<Certification, EvidenceError>
```

This is the only constructor of `AcceptedSafety` and `AcceptedReplay`. Neither type implements `Deserialize` or `Default`, and doctests pin that they never deserialize. `accept` rejects the candidate in these cases:

- The model, graph or any other identity field differs.
- The scope differs.
- A `safe` or `violation` outcome lacks the checker's acceptance of that same receipt.
- A refusal comes with a checker that accepted something.
- `safe` claims zero obligations, or its coverage is not a bijection with the resolved safety requests. Coverage checks keys, not counts.
- `safe` leaves an unresolved safety request outstanding.
- `violation` names a request that is not a resolved safety claim, or its origin is another model.

`VerificationReport::assemble` then requires one result per inventory request and mandatory obligation. A duplicate, missing or unexpected result is an error. It also requires that any accepted certificate names the same identity and inventory.

The CLI reads three separate dimensions from the report:

- `engine_outcome()` aggregates the Rust observations and renders as `engine_*`. It is never a strict success. A reported engine violation becomes refuted in this tier only through `engine_status()`, when the report's own accepted replay names the same request. The wire record keeps both the promoted status and `engine_reported`.
- `lean_outcome()` applies the same aggregation to the Lean observations of claims and mandatory obligations, and renders as `lean_*`. It is shown beside the comparison and never decides a strict exit.
- `outcome()` aggregates the certified tier. Only an accepted certificate establishes or refutes a claim here. An unsupported dependency, such as fairness that failed to translate, keeps a claim from completing.
- `ClaimResult::comparison()` compares the engine observation with an optional Lean observation. It is computed from those two alone. Agreement certifies nothing, and a certificate does not erase a disagreement.

`strict(report, scope)` gives the exit for a certification-required invocation:

| Result | Exit |
|---|---|
| `outcome` complete, run scope is the model, certificate of the required scope | 0 |
| Accepted violation (certification succeeded, the model fails) | 1 |
| Partial safety, incomplete, unsupported, inconclusive or subset | 15 |
| Any `EvidenceError` (missing, malformed, timed out, rejected, tool failure, coverage), no certification, cached engine result, wrong scope, or an engine result contradicting the certificate | 150 |

A certificate whose `outcome` is complete still exits 15 when the engine run was not complete (a budget stop or an unchecked claim). An engine violation of anything other than the replayed request, including a mandatory obligation such as deadlock, contradicts the certificate and exits 150. Legacy invocations keep their existing exits and never call `strict`.

Run `just evidence-test` for the unit tests, doctests and strict CLI controls. The spock workflow's test step runs the same commands.

## Strict CLI consumption

`spock check --experimental-certified-run --experimental-require-certification FILE --model M [--root DIR]` (feature `experimental-certified-run`) is the strict consumer. Without the second flag the legacy collector runs unchanged and still exits with the search's exit.

1. The CLI computes the expected identity itself before it reads anything the collector prints: the selection and root (the collector's policy), the source graph digest (the collector's `graph`: entry, file contents and how each `use` resolved) from its own lowering and graph read, the settings digest, the SHA-256 of each pinned tool, and a fresh 256-bit invocation id from `/dev/urandom`. It builds the request inventory from its own lowering.
2. The collector runs in `--emit-artifact RUN` mode with that invocation id. It searches and packages the evidence but does not run the checker.
3. The CLI runs `certified-check` itself on the exact artifact bytes, with a 600 s limit, and records the verdict with `CheckerVerdict::from_process` over the digest of those bytes. No verdict is read from a file, a flag or stdin.
4. The candidate (outcome, identity, coverage, receipt) is decoded from the same bytes, and `accept` binds it to the CLI's identity and inventory. `requested` must equal `observed`. Tool pins arrive only as a digest and match only when it equals the digest of the CLI's own pins. The artifact's serialized `program` must equal the CLI's own lowering, since coverage is keyed from it.
5. The CLI re-reads the source graph, its resolution edges and its lowered program, and re-pins the tools, afterwards. A change is a rejection (150), including a new module that shadows an imported item while every file's content stays the same. The checker's verdict counts only when the checker read the whole artifact.
6. A model with a non-default `expect` is unsupported (15), classified from the CLI's own lowering before any collector or checker runs; its `raw.exit` is null.

It prints one JSON object: `verdict`, `exit`, `invocation`, `files` (the source graph, relative to the root), `evidence` (`vrai.evidence-report/1`), `engine` (the search's exit and public report) and `error`.

Not yet bound: binding values (a strict run selects no bindings, and the artifact's `bindings` digest is not checked independently). The spock-cli controls run against process doubles for the checker. `just strict-gate OUT` in `formal/experimental/certified` builds the real tool set and runs the strict path with the compiled Lean checker: an accepted pass exits 0, an accepted violation 1, and a packet the checker refuses (an explicit `expect = ok`) 150 where the legacy path exits 0. Hosted lean-full runs only the legacy `gate`.

## Identity

`RequestKey` is the F0023 key `(entry, model and bindings, kind, qualified name)`, extended with the specialization, the effective occurrence index and the origin. The occurrence is the request's position in the ordered effective inventory.

- Two occurrences of one expression at two sites are two requests, and each needs its own result.
- Two records equal in everything but the index are one occurrence transported twice, and the inventory rejects them.
- An unresolved request stays in the inventory with its location and reason. It is unsupported in the certified tier.

## Decisions for the coordinator

- **Lean observations.** Accepted by the coordinator on 2026-12-19. See the next section.
- **Trust in the caller.** Rust cannot stop a caller from passing a forged `CheckerVerdict` to `accept`. The guarantee assumes the CLI derives the verdict from the checker process it ran itself. Review of the checkpoint 2 CLI must hold that line.
- **Models with no named requests.** A model with no named requests completes on its certified mandatory obligations alone, following the F0023 §4 rule for stateful models, so strict mode exits 0. The inventory always has at least one mandatory obligation.
- **Engine completeness.** Strict success also requires `engine_complete`. Without it, the run exits 15.
- **Scope match.** Scope must match exactly. A source certificate does not yet satisfy a typed requirement.
- **Grading.** Expectation grading stays in `spock/src/suite/assess.rs` and is not part of this report yet.
- **Not yet covered.** Run-level aggregation across several models, the evidence cache and rendering are left for later.

## Departure from F0023 §4

F0023 §4 computes one Lean-backed `outcome` from every Lean observation, executable observations included, with the evaluation route recorded. This contract splits that tier in two:

- `outcome` counts only accepted certificates. Those are checker verdicts that `accept` has bound to this run's identity, scope and complete inventory.
- `lean_outcome` keeps F0023's Lean tier over observations such as `pipeline props`, so nothing F0023 reports today disappears. It is labelled `lean_*` and never makes a strict exit succeed.

The reason is that an executable observation is not bound to the run. It names no invocation, graph digest or inventory, so a stale or crossed observation could turn `outcome` green. The split is stricter and cannot create a false green. Because `outcome` now means something different from `vrai.property-ledger/1`, the report schema is `vrai.evidence-report/1`, not a property-ledger version.
