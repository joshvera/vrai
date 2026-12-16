# Experimental scalar certificate (#273)

From this directory in a clean checkout, run `just experimental-scalar OUT` with
a fresh absolute path for OUT. Use the repository Lean toolchain, Rust 1.97
via rustup, Python 3.10+ and just. The recipe builds the debug CLI and parser
from the committed `spock/` tree with the invocation observer patch in a
temporary directory. Git replacement refs are disabled for the archive.
The recipe checks SHA-256 digests of both `spock` and `ast_dump` before and
after execution and records them in each receipt. The checkout stays unchanged.

The request selects `demo` and its invariant `S::safe` (`n < 2`). The second
`let x` in `capture.spock` shadows the first. The two inputs differ only at
byte offset 153, preserving the source spans in `ScalarDemo.request`.
The recipe records the source, parser inventory, observed IR and raw result
(in stderr), JSON report, exit code and receipt for each run in OUT.

* At `q = 1` the CLI must report success. The generated `Trial.lean` proves
  acceptance of the independently proposed cover `[0, 1]` by kernel reduction.
  Its theorem `S_safe : Named 1` proves a valid source exists and every valid
  source for that request selects `S::safe` and satisfies it on every
  source-reachable state.
* At `q = 2` the CLI must exit 12 and report the violation at `0 → 2` via
  `S::step`. Lean rejects `[0, 2]`. The theorem `two_impossible` rules out
  **every** integer list for this scalar checker.
* Lean rejects resealed covers missing the start, the successor, or the
  successor replaced by a duplicate start. The capture checks reject swapping
  both reports and the exit in either direction, and substituting a real
  cached success from a second run of the first input into the second input.

## Proof and trust boundary

[Proof.lean](Proof.lean) checks each row for admission, invariant truth,
successful expansion, non-deadlock and admitted successors. The #273
`cover_sound` theorem supplies coverage and IR safety. Admitted reachability
implies raw reachability in general. The converse here uses the scalar
family's admitted reset and first edge. `Family.named` then transfers the
certified IR predicate to the source.

The gate requires the exact proof term `named_source accepted` for `S_safe`.
It checks that `named_source` returns the transfer using the safety proof from
`ir_sound` and that `ir_sound` returns `cover_sound` with the checked closure.
A negative control proves the same claim independently and discards
`named_source accepted` via `And.left`. The gate must reject that proof shape.
It also audits the bridge and scalar axioms.

The kernel proves claims about the Lean request and IR fixture. The recipe
trusts the build, observer, binary execution, parser and capture driver.
It checks the pinned source and parser inventory hashes and runs
`Export.check` on each captured IR in Lean outside the kernel because decoding
is partial. The decoder omits file and span metadata. The receipts and seals
are reproducible hashes, without authentication. The observed trace and
report counts are binary observations. The proof makes no claim about which
states the binary actually visited.

## Spock 0.18 capture

Both requests and the cache control pass `--local`. In 0.18, `--no-config`
disables project settings but the CLI still looks up a saved cloud target.
Explicit local execution keeps that lookup out of the isolated environment
and binds the target choice into the recorded arguments.

The local observer records the call to `check_in` and pins the memory limit
to absent for both requests. The historical invocation rebuild keeps its
original observer. The source bytes and the one-byte edit at offset 153
are unchanged.

Each 0.18 inventory adds an empty `type_params` array on each of the four
methods. Removing only those four entries and encoding the sorted compact
JSON with its final newline reproduced both `FragmentScalarPins` hashes.
The recipe checks the complete 0.18 bytes, including those arrays, and
rejects the other request's inventory even with the correct source.
