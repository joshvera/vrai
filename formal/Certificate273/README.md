# Experimental #273 · one positive safety result

For the archived `lost_update.spock` / `one_proc` export, the kernel checks a
closed, safe set for `State::no_lost_update`. The Rust report says `ok` with
nothing unchecked, an empty trace, exit zero and no stderr. **Which states
Rust visited, whether it completed the intended exploration, release
authenticity and source-level correspondence remain unknown.**

The [proposal](../../docs/research/proof-fragment.md#273-evidence-for-one-released-invocation)
concerns one invocation. This pilot keeps [F0018](../../docs/F0018-verified-pipeline-plan.md)'s
direct proofs intact. It adds no search hook or public verdict.

## Replay

Use this directory, Lean 4.36.0 from the adjacent packages, Python 3.10+
and just. Give absolute paths, the original independent reference directory
and the capture directory from the evidence archive. Each OUT must be a
new path under a private parent. The recipes opt in with `--experimental`.

* `just test REFERENCE CAPTURE OUT` builds only the required evaluator and
  reachability modules, generates an independent candidate, checks it, times
  the direct route and exercises the controls.
* `just verify REFERENCE CAPTURE CANDIDATE OUT` checks a supplied directory
  like the test's `OUT/candidate` without generating states. Rejection,
  missing data, timeout or any failed proof leaves the answer unknown.
* `just hosted REFERENCE CAPTURE OUT` also builds the dependencies for
  [Verdict.lean](Verdict.lean) and checks `Certificate273.irSafe :
  Pipeline.Lowering.IRSafe ctx` against the actual [F0020 definition](../Pipeline/Pipeline/Lowering/Verdict.lean).
  Reserve this for delivery's hosted runner.

## Binding and evidence

Run 49206884286, attempt 1, #316 collector at
`a078f769a65a3d8e309edda547f5646da7961d73`, build at
`7ec8ff3e15a7bc481f47def366422fc67339653e`. [binding.py](binding.py)
pins all three independent reference files and the exact observed report.
The context pins the request, including Proc = {a}, the sole qualified
claim and body, settings, limits, environment, commands, graph and IR.
The entry is compared to this checkout. The profile selects explicit BFS,
one worker, VM, checked i64, no cache, GPU, symmetry or reduction flags.
Deadlock checking is off. There are no imports, constraints, step properties,
assumptions, terminal exemption or temporal requests.

The verifier reconstructs the fixed inventory and framed v1 manifest and
checks the archived receipt. The 29,371 capture bytes and 991 reference
bytes include these identities.

| Object | SHA-256 |
| --- | --- |
| Manifest | `ae245301a291d678094196269fb79287a1512612bb31fc2d3891071a54939e1f` |
| Executable per build record | `6493323442c2fddb309813c291dabaf75872f338f5427a06ba40d262aafacd29` |
| Exported IR | `014981eecf884815295ea1f0da71bc20067a919fd4be5990a8285ba767e90b93` |
| Independently generated states | `f73f92315f466ede7da890843299262ca7e48d742abcd069d23683d917a47cfa` |

The capture contains no visited set or executable bytes. Lean explores from
`Ctx.initStates` with `Ctx.successors` and a 100-pop cap. It finds Read with
x = 0, Write with x = 0 and Done with x = 1, all with reg[a] = 0.
Counts play no role. The additional evidence is 329 bytes of full IR values
plus 65 bytes for a separate, reproducible SHA-256 seal over the version
domain and the two fixed-width manifest and state digests. Anyone can
reseal. The collector never attested to this list.

## Proof and falsifiers

[Export.lean](Export.lean) prints the decoded IR as `OUT/Pin.lean`. Re-encoding
the compiled term must match the pinned JSON modulo files and spans.
[Evidence.lean](Evidence.lean) requires canonical state JSON and prints
`OUT/Supplied.lean`. The interpreter selects a proof goal. The kernel must
prove either `check ctx supplied = true` or `check ctx supplied = false`.

[IRClosure.lean](IRClosure.lean) instantiates `LeslieSim.LiveOracle.safeOK` on the
admitted IR starts and steps. Node positions come from structural equality.
Cert checks the bounds and values at those positions. Its `run_node` theorem
covers every finite prefix extended with stuttering. The abstract state is
Unit and both fairness index types are empty.

[Bridge.lean](Bridge.lean) imports no pilot inputs. For any IR context and
candidate list, `cover_sound` proves that every `IRReach` state belongs to
the list and that `IRSafe` holds. It requires Cert closure, true assumptions,
successful initialization with an admitted start and checks on excluded
starts, and successful expansion with `IRLocal` for each listed state.
[Verdict.lean](Verdict.lean) supplies those premises for the pinned export.

[Check.lean](Check.lean) keeps raw checks separate. `Checked.start` requires
a successful raw initialization and an admitted start. `Checked.expand`
checks each member's admission, full state shape,
integer bounds, predicate, error-free raw expansion and deadlock before
filtering. Each raw candidate must have a defined constraint result.
Admitted values must be members, excluded values must still be well shaped
and safe. A closed superset suffices. [Accept.lean](Accept.lean) proves
`certificate : Checked ctx supplied` and for each reachable x, membership
and `ctx.predicate 0 x = .ok true`. [Pilot.lean](Pilot.lean) checks loading
and identifies the only invariant at slot 0.

* Four resealed omissions remove Read, Write or Done, including replacing
  Write with a duplicate to preserve length. Each requires a kernel proof of
  rejection. A failed build cannot satisfy a negative test.
* Ten resealed binding mutations change a worker setting, claim, executable
  digest, source, graph, IR, verdict, unchecked list, exit or run identity.
* [Controls.lean](Controls.lean) has 21 kernel checks including mixed
  success/error branches, no admitted start, bad constraints, unsafe
  excluded starts and successors, a safe filtered successor, deadlock,
  a false invariant and a wrong atom type. Six isolate Cert closure from
  the raw checks. Errors and unsafe exclusions can leave the admitted
  graph closed, so closure alone cannot establish safety.

Before the Cert change, one local arm64 sample with warm dependencies and two Lean threads took
0.1803 s to generate and seal, 0.5757 s to validate including decoding
(0.2201 s for Accept), and 0.2399 s for [Direct.lean](Direct.lean) to
search and check the same exported IR in the kernel. These wall times include
process startup and exclude common setup. Direct verification was cheaper
here. Both paths used the previous checker. The Cert version needs new timings. The existing
F0018 typed and re-lowered models have different inputs.

## Residual trust and checks outstanding

The focused proofs reported only `propext`, `Classical.choice` and
`Quot.sound`. Trust the kernel, imported definitions, byte pins, SHA-256,
filesystem isolation, Python, codecs, term printing, builds and execution
environment. The parser, graph resolution, separate IR export, effective VM
settings, optimizations, capture and reporting remain outside the proof.
A matching digest cannot establish what ran. Connecting this to a release
needs authenticated executable bytes and evidence that the search used
the bound IR and settings. Connecting to source still needs #248 and #249.
Witness replay and fairness need separate evidence.

The local check imported `Pipeline.Lowering.Verdict` using cached dependencies
and archived `Pin` and `Supplied` terms. The hosted recipe regenerates the
terms from the pinned archives and audits the bridge and pilot proofs.
The focused check does not cover the full Pipeline build and axiom audit,
differential or corpus CI, executable rehash or independent review.
