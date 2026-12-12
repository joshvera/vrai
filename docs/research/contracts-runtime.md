# F0026 step 2 · Experimental pure function checks

Source review of `origin/main` at `e820678ab84490817c1c2cb0f92d60f94db8b0dd`.
Unless marked M0, line numbers refer to that tree. F0026 landed in #216 at
`b3c4b0a51376d7985c0e40a1a737b8adb0930c23`. Below, F means
`docs/F0026-contracts.md` and engine paths are relative to
`spock/crates/spock_engine/src/`. No execution or theorem is claimed.
P is admission (room), Q is the return promise (raised), and the subject
is bump in the counter (F:168-190).

## M0 handoff

M0 citations use `41f4779`. At both the requested `536e5700` and this
revision, Rust `load_contracts` returns the selected `Loaded` and a vector
of (subject, admission, promise) `FnId` triples scoped to that program
(M0 `spock/crates/spock_types/src/lib.rs:208-215,240-245`, loader at
lines 217-222 on the earlier revision). Lean keeps resolved name triples
in the selected model's checker context (M0
`formal/Surface/Surface/Check/Model.lean:972-1007`). Resolve those keys
against that same instance when mapping to IR IDs or Pipeline functions.

Neither request carries clause-reference spans, a domain or per-input
decisions. Extend resolution to retain the three setting references'
spans alongside each request before discarding the syntax (M0
`spock/crates/spock_types/src/lower/contracts.rs:40-57` and Lean
`Model.lean:989-1003` above). Keep these distinct from the dynamic call
site and failing body expression. Those same checks restrict the subject
to one `u8`, fixing the domain at 0 through 255. Keep M0 selection and
validation, share its admission walk as described below and leave summary
proofs to step 3 (F:193-206, F:370-380, F:503-505).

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
   Include predicate reads in dependency tracking. Install selection
   before `constants` compiles each initializer through `expr` and runs
   temporary code (`compile.rs:819-843`). Preserve phase and site through
   the constant error context. A reached `bump(255u8)` there must report
   caller failure before search, even if no action reads the constant.
2. **Compiler optimization** — keep checks inside the selected arm and
   short-circuit jumps (`compile.rs:2222-2236`, `compile.rs:284-288`,
   `compile.rs:2668-2676`). Mark selected calls transitively fallible in
   `hoist.rs:319-353`. Otherwise even an identity body can look safe to
   move or skip during enabledness slicing (`compile.rs:1079-1093`).
   A reached violation survives later guards and constraints (F:217-224).

   * For a runtime-checked model with selected functions, bypass state
     flattening (SROA) in both check and cover, even with
     `SPOCK_SROA=handlers`. Gate `flattens` independently of `reduces`
     so `checked_inner` receives the original program. With COI and POR
     off, search can still flatten opaque fields or explicitly requested
     handlers (`search.rs:697-710,727-753`). Both paths reach
     `inline_and_reduce` (`spock/crates/spock_ir/src/sroa.rs:107-124,232-238`).
     A flattened result type alone can qualify a nonrecursive function
     for inlining. For a small body, SROA can replace the call with
     argument lets around that body before compilation
     (`spock/crates/spock_ir/src/sroa.rs:1188-1217,1453-1483`).
     M0 fixes the input to `u8` and passes the subject's result type to
     the promise check (M0 `spock/crates/spock_types/src/lower/contracts.rs:47-57`).
     In a model that otherwise flattens `Handler`, select a small
     nonrecursive constructor `make(u8) -> Handler` with `room(x) = x < 255`
     and a matching promise. With `SPOCK_SROA=handlers` and COI and POR
     off, one reached `make(255u8)` must report caller failure at that
     site with one failed P, zero body evaluations and zero Q evaluations.
   * For the same models, disable cone-of-influence projection (COI)
     and partial-order reduction (POR) before `flattened` and carry
     those options into compilation
     (`search.rs:700-710,736-745,1229`, `compile.rs:485-486`). COI can
     erase unused lets using its own `expr_can_fail` before the wrapper
     exists (`spock/crates/spock_ir/src/coi.rs:997-1002,1411-1418`).
     POR uses reads, writes and possible errors to classify invisible
     arms (`por.rs:84-119`). Keep all arms eligible for exploration.
     With a projectable field, identity body, unchanged room and a
     reached `let ignored = bump(255u8)`, require one failed P and no
     body or Q with either reduction requested, both or neither.
   * Independently reject loop caching for expressions that can reach
     a selected call, including through helpers. Check both let and
     guard paths (`compile.rs:1098,1125,1240-1256`). Exclude the same
     expressions from closed comprehension folding (`compile.rs:2255-2261`).
     With the original counter functions, a binder-independent
     `let y = bump(0u8)` reached in both iterations of a two-way choice
     must run P, body, Q twice in order (six events, two of each).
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

   Route SpockIR `Ctx.predicate` through the same checked entry with
   the supplied state in slot zero before converting the result to Bool
   (`formal/SpockIR/SpockIR/Eval.lean:742-744`). Pipeline translates
   bodies directly in `formal/Pipeline/Pipeline/Surface/Tr/Model.lean`.
   Wrap `statePredFn` inside the self binding (lines 259-275) and
   `stepPredFn` inside self and next (294-312). Wrap `assumption` in
   the empty environment (315-323). Use the model reference as root
   site. Reject incompatible selected signatures at resolution, including
   two-input and nullary roots in M0. Test the boundary directly with
   a selected `u8 → Bool` predicate on byte zero, true P, true body and
   always-false Q. Both Lean paths must report provider failure after
   one P, body and Q before returning a Boolean. Use a boundary fixture
   where surface receiver rules preclude that selection.
5. **Combined enumeration** — M0 already uses restricted evaluators
   and reports counts and a first witness (M0
   `spock/crates/spock/src/contracts.rs:69-124` and
   `formal/Surface/Surface/Check/Contracts.lean:195-225`). These summaries
   cannot reconstruct individual decisions. In combined mode replace
   each runner's walk with one shared traversal per request in the same
   model, constants and settings. Keep feasibility-only mode unchanged.
   Use the checked engine evaluator in a new `contracts.rs` beside
   `compile.rs` and the corresponding Lean evaluator for comparison.
   For each byte in ascending order up to the limit, evaluate P once,
   update checked and admitted counts and retain the first witness.
   Skip false inputs. On true pass that binding directly to the body
   and then Q on successful return, bypassing the outer P wrapper.
   Nested selected calls still check normally. Do not run M0 first
   (that would double 256 P evaluations to 512 on the counter).
   Only exhaustion can establish emptiness or complete realization
   over a nonempty domain. Report truncated coverage as unknown and
   preserve evaluation errors and violations with their phase and input.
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
