# F0026 step 2 · Experimental pure function checks

Source review of `origin/main` at `e820678ab84490817c1c2cb0f92d60f94db8b0dd`.
All line numbers refer to that tree. F0026 landed in #216 at
`b3c4b0a51376d7985c0e40a1a737b8adb0930c23`. Below, F means
`docs/F0026-contracts.md` and engine paths are relative to
`spock/crates/spock_engine/src/`. No execution or theorem is claimed.
P is admission (room), Q is the return promise (raised), and the subject
is bump in the counter (F:168-190).

**Handoff assumption.** The remote did not advertise `codex/contracts-m0`
at review time. Its SHA and interface are unverified. Reserve typed setting
resolution, rejection of invalid requests and feasibility for M0
(F:193-206, F:240-249, F:503). Consume its effective model, concrete
function and predicate identities, source spans, domain and evidence.
Reconcile these inputs with M0 before implementation. Keep summary proofs
in step 3 (F:370-380, F:505).

## Where a call survives today

* Rust lowers positional arguments against parameter types and emits a
  spanned call by ID (`spock/crates/spock_types/src/lower.rs:3532-3548`,
  `spock/crates/spock_types/src/lower.rs:3805-3809`). The compiler records
  spans per instruction (`compile.rs:737-740`, `compile.rs:2198-2203`).
  `compile.rs:2343` reaches `call` at `compile.rs:2922-2943`. Inline calls
  bind locals, sometimes as state or place references rather than registers
  (`compile.rs:2127-2155`). Recursion or the inline limit selects argument
  registers and `CallFn`. The separately compiled body ends in `RetFn`
  (`compile.rs:1036-1054`).
* Both backends run this code (`vm.rs:461-475`). The interpreter dispatches
  function calls at `vm.rs:1131-1134`, Cranelift at
  `vm/native.rs:1164-1175`. Return restores the frame and writes the caller's
  destination (`vm.rs:746-750`). Both use the same fixed-width evaluator
  (`vm.rs:1116-1119`, `vm/native.rs:1897-1906`, `bitvec.rs:45-55`).
  Checked addition can fail where wrapping truncates
  (`spock/crates/spock_ir/src/bitvec.rs:186-218`).
* Lean has two useful comparison points. In `formal/SpockIR/SpockIR/Eval.lean:559-570`
  `evalF` gets actual values via `evalsF` (lines 643-645), checks fuel and
  arity, then runs the body in `Env.ofArgs`. Lines 205-215 distinguish
  checked and wrapping arithmetic. In `formal/Pipeline/Pipeline/Surface/Tr/Expr.lean:1045-1072`
  `inlineFn` knows the instance key and result conversion. Lines 1090-1135
  and 1156-1169 bind the receiver and ordered parameters with typed lets
  or use packed recursive calls. In `formal/TypedTLA/TypedTLA/Mode.lean:210-213`
  `evalM` evaluates a let once. Lines 364-372 handle calls and recursion.
  A failed bit-vector operation yields bare `.err` (lines 168-175).

## Recommended ownership and order

1. **Engine compiler** — select by model and resolved ID before inlining.
   Factor `call` into binding, a body emitter taking bound values, and a
   wrapper around either emission strategy. Evaluate receiver then actuals
   once, in order, including existing conversions. Preserve stable bindings,
   pinning any transient values through return. An argument error stops
   before admission. Run P once on those bindings. False blames the caller
   and stops before body entry. On true, execute the body once. Bind its
   checked result once, run Q on the original inputs and that result, then
   forward the same result. False Q blames the provider. Never wrap
   `RetFn` again. Apply the wrapper to selected direct roots too.
   `predicate` and `parametric` emit bodies directly (`compile.rs:965-1006`).
   Include predicate reads in dependency tracking.
2. **Compiler optimization** — keep checks inside the selected arm and
   short-circuit jumps (`compile.rs:2222-2236`, `compile.rs:284-288`,
   `compile.rs:2668-2676`). Mark selected calls transitively fallible in
   `hoist.rs:319-353`. Otherwise even an identity body can look safe to
   move or skip during enabledness slicing (`compile.rs:1079-1093`).
   A reached violation survives later guards and constraints (F:217-224).
3. **Engine diagnostics** — extend `code.rs`, `rt.rs`, `vm.rs` and
   `vm/native.rs` together. Static failure messages and a single span
   (`compile.rs:787-791`, `rt.rs:18-47`) cannot reconstruct nested inputs.
   Keep site and phase metadata for selected instructions and caller
   frames. On failure capture model, instance, enclosing caller, call span,
   failing clause or expression span, actuals, available result and cause
   before unwinding. Preserve the innermost failure through
   `search.rs:3646-3649`. Give violations a distinct channel. Only
   undefined errors are caught by `Try` (`vm.rs:794-807`, `vm.rs:966-980`,
   `vm/native.rs:2004-2014`). Preserve ordinary `defined` behavior while
   recording an admitted undefined body separately as a provider failure.
   Predicate errors identify P or Q and retain their own cause. Limits
   remain inconclusive. Never translate failure into false, Stop or a lost yield.
4. **Lean comparison** — instrument a separate experimental evaluator at
   the SpockIR value boundary above. In Pipeline retain the site before
   inlining and generate a checked companion inside the parameter lets,
   with result conversion inside a fresh result let before Q. Carry phase
   and spans separately from `.err`. A hook only on `.call` misses ordinary
   inlining. Preserve mode, fuel and lazy branches
   (`formal/TypedTLA/TypedTLA/Mode.lean:105-133`,
   `formal/SpockIR/SpockIR/Eval.lean:542-555`). Compare against unchanged
   evaluators on successful paths. Report unsupported coverage explicitly.
5. **Engine enumeration** — add `contracts.rs` beside `compile.rs` to
   stream the declared domain independently of search. Use an explicit
   byte list for this fixture (F:320-324).
   Reuse each evaluated P decision in the same traversal, skipping rejected
   tuples and entering the admitted body and Q directly. Never call the
   admission wrapper a second time. A witness alone cannot cover the domain.
   Record bounds, completion and first failure separately from reached sites.
   Replay against the same settings and prefix before marking a finding
   refuted (F:287-311). No added parent states or solver calls.

## Acceptance predictions for the counter

Use F:168-190, F:326-346 and F:504. Compare phase traces and spans on
`Backend::MachineCode`, `Backend::Vm` (`lib.rs:46-60`) and both Lean paths.
Put the Rust integration cases in `spock/crates/spock/tests/contracts.rs`.
Force both inline and subroutine emission by varying nonrecursive nesting
around the inline limit. Compare the same fixtures in the surface and
pipeline differential suites (F:428-438).

| Change | Expected observation |
| --- | --- |
| None | 128 distinct even states, 0 through 254. Each successful step has two ordered P, body, Q sequences. At 254 neither call runs. Separate byte traversal has 256 P, 255 body and 255 Q evaluations. |
| Guard only to `n < 255` | After 127 increments, inner P(254) passes, body returns 255 and Q(254,255) passes. Outer P(255) fails at the second site in `State::next`. Caller failure before addition or Q. Terminal handling follows successor generation (`search.rs:3913-3933`). |
| Original guard, body returns `x` | Inner P(0) passes, result 0 violates `raised(0,0)`. Provider failure at the first return. Outer P never runs. Parity alone would miss it. |
| Original addition, P admits every byte | Enumeration reaches 255 even with the original guard. For runtime replay also weaken the guard as above. Outer P now passes. Checked 255 + 1 overflows in the provider body. No result, no Q, no wrapped zero. |

Add dead-arm and skipped Boolean RHS cases containing `bump(255)` with zero
events, then select each and require caller blame. Test a failing call inside
a guard, an excluded successor, failing P and Q expressions, an argument
error, explicit wrapping and nested calls with repeated parameter uses.
Assert counts per dynamic evaluation, including absence of later phases.

## Experimental release rule

Give runtime and enumeration separate off-by-default experimental flags.
Label help and docs experimental. Reject the setting without its flag. With checks
absent or unused compare IR, instructions, allocations, state keys and
verdicts against baseline (F:442-463). For each check link **both** a
breaking model failing for the intended reason alongside passing and
empty-domain controls, and clean enabled full-corpus CI against baseline
before default enablement or public documentation (`AGENTS.md:23-30`,
F:465-494). Account for every applicable instance across specs, examples,
surface effects and controls with no skips, unknowns or unexplained
differences. The recipes in F:470-474 are proposals.
