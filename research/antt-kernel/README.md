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
