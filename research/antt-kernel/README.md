# AnTT vs Lean kernel on a Paxos checker

Experiment, not product code. Question: can AnTT's kernel (anthropics/rattle, `antt/`) check
"the checker accepts this model" by evaluation, where Lean's kernel can't, and can a Rust host
such as spock run that check in-process?

Commits: vrai `fe7348d`, rattle `3237c1496bb7`, Lean 4.37.0. No TLC, Apalache, fuzztla or
generic checker is involved.

## What is measured

- vrai's own `verifyK` does not translate: AnTT has no nested inductive types, and
  `TypedTLA.Val` (`set : List Val`) and `TypedTLA.Action` (`any : List Action`) are nested. 263 of
  the 2,838 declarations of its closure are refused, `Model`, `evalM` and `verifyK` among them.
- So `lean/PaxosFlat.lean` is a proxy: Lamport's Paxos as a flat explicit-state checker (BFS,
  unbalanced BST seen set, structural recursion only) over `Nat` and `List`. Its state counts equal
  vrai's `Pipeline/Paxos.lean` model on every configuration below, 185,369 for `threeBallots`
  included. `qBroken` drops the "one 2a per ballot" guard, and the check must refute it.
- Lean: `theorem t : PaxosFlat.qN = true := by decide +kernel`.
- AnTT: the translator's output of `Roots.lean`'s closure (724 items, 0 refused), then
  `t : PaxosFlat-qN ≡ true; t = refl` (`antt/*.antt`), by the main kernel (`antt report`) and the
  proved kernel (`antt-core --kernel proved`, empty cache). `ctrl` (claims `false`) and `genbad`
  (claims 3,922 states) must be refused. `gen` is the form a host would emit: the configuration as
  a term, and the expected count.
- `probe/`: a Rust binary on stable Rust that links `antt-elab` and checks a file in-process.

`run.sh RATTLE WORK` runs it all; `.github/workflows/antt-kernel-bench.yml` runs it on a
GitHub-hosted runner.

## Results (GitHub-hosted ubuntu-24.04 runner, 4 cores, 16 GB; run 50365373446)

| rung | states | Lean `decide +kernel` | AnTT main kernel | AnTT proved kernel (empty cache) |
|---|---:|---|---|---|
| q1 | 25 | 0.32 s, 363 MB | 4.7 ms kernel, 0.16 s process | 0.36 s |
| q2 | 81 | 1.11 s, 524 MB | 32 ms | 0.42 s |
| q3 | 145 | 2.37 s, 748 MB | 48 ms | 0.42 s |
| qBroken (refuted) | 145 | 1.47 s | 36 ms | 0.37 s |
| q3b | 1,501 | 47.4 s, 8.65 GB | 0.69 s, 186 MB | 1.32 s |
| q4 | 3,921 | killed at the 10 GB cap after 44.6 s | 2.92 s, 534 MB | 3.12 s, 459 MB |

`ctrl` and `genbad` are refused; `gen` is accepted in 3.03 s. The translation checks 613 of 613
declarations. Embedding probe: 52 MB binary built on stable Rust in 14 min 48 s; `gen` checked
in-process in 4.64 s cold, 0.14 s from its cache (on trust), `genbad` refused in 4.52 s.
Building AnTT with Cargo: 16 min, 6.3 GB peak.

In the container (same commits): AnTT's main kernel checks 6,561 states in 5.9 s and 14,881 in
16 s (1.7 GB); 68,921 and 185,369 are refused after about 395M steps when the kernel's value
table fills (about 5.2 GB, nothing freed within one declaration). Larger models need the check
split into per-level declarations, or symmetry.
