# KernelBig: kernel-checked certificates outside the default build

`Ewd840.lean` is what `spockcert --lean` writes for `spock/specs/ewd840.spock`, model
`ring_of_3`, refinement 0 (`sync_termination_detection::main`): 302 nodes, 1,284 edges, one
weak spec fairness instance, one weak helper. The kernel checks it in 38 declarations of 8
nodes (`certifySubPartIR`, `certifyIR_of_subParts`), one at a time (`Elab.async false`).
`Ewd840.refines` is `certifyIR_sound` of it.

It is a Lake library that is not in `defaultTargets`, so `lake build` and the normal CI job
do not check it.

## Reproduce

```sh
cd formal/Cert
lake build KernelBig        # kernel-checks Ewd840.lean; prints the axioms of Ewd840.refines
```

`ci/kernel_certs.sh` re-emits the file from the source and diffs it on every push (seconds).
`.github/workflows/kernel-big.yml` runs the build on `jog-4vcpu` (16 GB): weekly, on
`workflow_dispatch`, and on a push that changes a file in the import closure of
`KernelBig.lean` or the Lake configuration. Its `paths` list names the `Cert` modules of
that closure one by one; `ci/kernel_big_paths.py` (run by `certificates.yml` on every push
to `formal/Cert`) fails when a module of the closure is missing from it, so a new import
must be added there.

Last local passes: tree `51d7ab2` plus this directory (870 s, 5.1 GB, below), and `ceff72c`
(the independent review's run: 906 s, 5.26 GB peak). No file of the import closure has
changed since `ceff72c`. The workflow's runs are the record from then on.

## Measured

Machine: 4 cores, 16 GB, shared with other jobs; Lean 4.36.0. Wall time and resident memory
are of the `lean` process, memory sampled every 2 s. 2026-12-09, tree `51d7ab2` plus the
change that adds this file.

| what | result |
| --- | --- |
| `lake build KernelBig`, the committed file (38 `certifySubPartIR` parts, sequential) | passes: 870 s wall (868 s for the module), 5.1 GB peak; axioms `propext`, `Classical.choice`, `Quot.sound` |
| the earlier emission, parts `1`..`37` of `certifyPartIR`, sequential | pass: 804 s, 5.1 GB peak |
| the earlier emission, part `0` of `certifyPartIR` alone | killed by the kernel's OOM killer at 13.4 GB after 82 s |
| the earlier emission, whole file, parts elaborated in parallel (Lean's default) | killed at 8.0 GB after 47 s, with 5.7 GB in use by another job |
| one part other than `0`, alone (includes 11 s to elaborate the program and the file) | 28 s, 4.4 GB peak |

## Why part 0 was the obstacle

`certify` tests that the model's fairness is machine closed (`LGraph.mcB`, ClosureTest.lean).
The test is rounds of backward reachability over the whole graph, and every read of a
helper's enabledness or steps runs the evaluator. Compiled, it takes milliseconds. In the
kernel it is one declaration that cannot be split by node, and `certifyPartIR` puts it in
part `0`. The parts-of-8 figure in earlier notes (853 s, 5 GB) matches parts `1`..`37` above
and not a check that includes this test.

`Cert/SubAction.lean` replaces the test, in the kernel only, by a condition per node that
implies it: wherever a helper is enabled, some step from that node is a step of it
(`LGraph.machineClosed_of_subaction`, then `LGraph.mcB_iff`). `certify_of_subParts` proves the
same `certify w F = true`, so `certifyIR_sound` and the non-vacuity theorems apply unchanged.
`spockcert --lean` writes this form when the condition holds at every node, and the
`certifyPartIR` form otherwise (a model with a fair action outside `next`).

## Limits

- One process, 5.1 GB: the parts cannot run in parallel on a 16 GB machine, since their
  memory adds up. Splitting the parts over modules would let Lake run them on separate
  cores where memory allows; not done.
- The memory is the kernel's, per part of 8 nodes, and most of it is not the part's own
  work: a part alone takes 4.4 GB. A graph much larger than this one is out of reach of
  this method without a smaller per-part footprint.
