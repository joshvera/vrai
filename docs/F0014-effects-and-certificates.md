# F0014 - Effects, certificates and effect traces in Spock

- Status: Draft, rev 2.21 (explicit effect opt-in, §1), rev 2.20 (contextual keyword, §1), rev 2.19 (generic and imported traits under the effect checks, §1); rev 2.18 (type parameters renamed apart before the effect checks, §1; rev 2.17 the Lean discipline check translates reads, §1; rev 2.16 several fields of one interface, §1 and §3; rev 2.15 effects are traits, §1; rev 2.14 the Lean discipline check covers several interfaces, §1; rev 2.13 the walk diff covers what a certificate reads, §2; rev 2.12 an exact machine-closure test, §2; rev 2.11 added binary certificates and chunk-local loading, rev 2.10 §4, the raft-rs case study). All three parts are built; this text describes what is built, and
  "Not yet" lists what isn't. Fork RFD; not proposed upstream.
- Retired in part (F0018 M12): the certificate route of §2 is deleted. `spockcert`, `certify`
  and its theorems, the kernel-checked files, binary certificates, `certificates.yml` and
  `ci/certs*` are gone; a refinement is a theorem of `formal/Pipeline`
  (`docs/F0018-verified-pipeline-plan.md`, "M12 status"). §2 is kept as the record. Still
  current: effects (§1), effect traces (§3), the walk diff, and `spock check --certificate`
  (version 3, JSON), which F0016's Spock/TLC differential reads.
- Reviews (Fable, `research/effects-certs/` in the project files, revs 1, 2 and 2.4).
  Rev 2.5 applies rev 2.4's changes 1 to 5: opacity
  and linearity close over every name of the state, §3's rules are enforced, §2 is one text,
  `certify_total`, CI negatives. After the rev 2.5 re-review, rev 2.6
  applies its changes 1 to 4 (below, marked rev 2.6) and re-vendors the leslie-sim checker
  with `segFair` required of strong pairs only. Rev 2.7 closes the three items rev 2.6 left
  open: a typed opacity and linearity check on the IR that fails closed, an effect model's
  certificate in CI, and scale (format version 3, chunked checking with
  `certifyChunk_all`). Rev 2.8 applies the rev 2.7 review’s fixes 1 to 6 (typed check closed over actions, `enabled` and interfaces; mutants ported to v3).
- Author: Josh Vera
- Date: 2026-12-08
- Builds on: [F0013](F0013-composed-semantics.md) (Lean step layer), `docs/user-effects.md`
  rev 9/9.1 (branch `claude/project-thread-f65t4m`, 0208a03 and 362fdee; the effects design
  this RFD implements), the leslie-sim Part 6 checker (`LCert`, `LiveOracle`), the Lean IR
  evaluator (`formal/SpockIR`), Spock RFD0005 (refinement), RFD0006 (liveness), RFD0008
  (trace validation).
- Code: `spock/` (Spock at joshvera/spock `test-generation` ced3c59, plus the changes below),
  `formal/Cert` (Lean 4.36, std only).

## Summary

1. **User-defined effects.** `effect` declarations, handler structs with ordinary actions,
   and a per-model binding `type Net = Bag;`. Operations return `(Self, T)`; a failure is a
   result. The front end checks opacity, linearity and the commit rule on the file as
   written, then substitutes the model's handler. The engine checks the commit rule again at
   run time.
2. **Certificates.** For a model with `refines = [s via f]`, `spock check --certificate FILE`
   writes the reachable graph, each node's image under `f`, a segment per edge, and per spec
   fairness instance the condition `Q` per node and a lexicographic ranking of helpful
   actions, with the model's IR. `spockcert` runs `certify`, whose meaning is
   `certify_sound` and `certify_total` (kernel-checked, Lean's three axioms).
3. **Effect traces.** A log line may list the operations its step did:
   `ops: [{op, args, res}]`. `spock trace` matches them against the operations the model's
   step does.

The goal after this RFD is a raft-rs case study: a `Storage` effect, a driver at the effect
boundary, a validated trace, and a Lean-checked certificate.

## 1. Effects

The surface, rules and Lean semantics are `docs/user-effects.md` rev 9/9.1; this section says
how Spock implements them.

### Syntax

Rev 2.21. The contextual keyword `effect` introduced in rev 2.20 now opts a declaration
into F0014. It remains an ordinary name outside item position. The syntax tree records
the keyword and `spock fmt` preserves it. Explicitly using `spock fmt --effects` can
change acceptance and operation traces by converting non-pure traits to effects.
The keyword belongs to the declaration and survives imports and generic instantiation.
A plain `trait` keeps Spock's opacity, move and commit rules for `any I`. It can exchange
two fields of the same interface if both values move exactly once. Unpinned plain traits
expand across their in-scope implementations. They contribute no handler identity tags,
operation marks or reads to the extra checks. Lean Discipline consumes exported marks
and does not infer effects from the shape of a plain field.

The same name cannot bind both kinds in one scope, including through imports. Distinct
qualified names may coexist. Laws belong to pure `trait` declarations. The `trait-effect`
lint is advisory and disabled unless lint runs with `--experimental-trait-effect`.
The loader checks local, glob and aliased bindings before pure desugaring and lifting.
Both sides of `type I = any I;` must resolve to the same interface and arguments.
Range arguments use closed bounds in expanded model names. For instance, `0..3`
matches `0..=2` and differs from `0..4`. Pins, fields and implementations use the
same keys. Surface uses the selected concrete type for local non-generic plain
traits and keeps callable identities such as `<Bit as Cell>::new` separate from
`Bit::new`. This resolution creates no effect marks.

```rust
effect Net {
    action new() -> Self;
    action send(self, to: Node, m: Msg) -> (Self, Sent);
    action recv(self) -> (Self, (Node, Msg));
    fn pending(&self) -> Int;
    spec fn flight(&self) -> Set<(Node, Msg)>;
}
struct Bag { flight: Set<(Node, Msg)> }
impl Net for Bag { action new() -> Self { .. } action send(self, ..) -> (Self, Sent) { .. } .. }
struct State { has: Map<Node, Bool>, net: any Net }
model bag { type Net = Bag; .. }
model each { ..bag; type Net = any Net; }   // checks `each[Net=Bag]`, `each[Net=Fifo]`, ..
```

- `effect I { .. }` declares the operations, `action op(self, ..) -> R` with `R` `Self` or
  `(Self, T)`. The constructor has no `self` and any name: `action new(..) -> Self;`. Its op
  mark says so (`OpSite::ctor`).
- A read, `fn r(&self, ..) -> T` or a nondeterministic `action r(&self, ..) -> T`, gives a value
  and leaves the handler in hand. It is neither a step nor an operation (no op mark, no
  commit). `spec fn r(&self, ..) -> T` is a read only invariants, properties and refinement
  mappings make.
- `type I = H;` in a model binds `I`. The front end checks that `H` is a struct with an
  action per operation and a function per read, with the declared signatures, `Self` and `I`
  read as `H`, then lowers the file with `I` replaced by `H`. A model that leaves a used
  effect unbound is an error. `type I = any I;` asks for one model per implementation in the
  file, named `m[I=H]` (Leo's expansion, opt-in here: a model binds one handler unless it asks).
- `effects::traits::lift` reads the trait form as the interface form the checks below were
  written for (`any I` as `I`, `impl I for H` as `impl H`). It lifts the explicit effects of the model's
  own file with no type parameters.
- Generic and imported effects lower as traits. After binding, `Lowerer::trait_effects`
  selects only fields of declared effects (`any I<..>` or `Map<K, any I<..>>`). It marks
  the bound implementation's consuming actions and constructors, records its reads and
  tags its fields. The typed checks, cross-action commit check and Lean Discipline use
  these marks. The source walk covers local non-generic effects only.
  `effects::cases::generic_and_imported_twins_decide_as_the_case` exercises all 136
  cases as generic and imported effects. Two differences from the local walk are pinned.
  The walk treats `any k: 0..3` after an operation as potentially empty. Lowering rejects
  even an unreachable `Set<any Net>`.
- Effects allow handler helpers, direct property reads of handler fields and per-key
  instances in `Map<K, any I>`. Plain traits retain Spock's restrictions on all three.
- A model binds one implementation of each trait it uses: pinned (`type I = H;`), named
  (`m[I=H]`, from `type I = any I;`), or, for a trait lowering binds, the only one in scope.
  Lowering with abstract types (`spock prove`, `check --symbolic`) no longer binds the first
  of several (rev 2.19); only checking declarations with no model still does, to type them.
- An action may return `(S, T)`, `S` its own struct; `let (net, r) = self.net.send(..)` takes
  it apart. `next`, `init` and every action a model setting names still return the state.
- Spock has no generic variants, so a result type is a variant the spec declares
  (`type Sent = | Delivered | Lost;`), matched with `match`.

### Opt-in migration evidence

Run `just effect-optin WORK [CANDIDATE]` at the repository root with a new directory
outside the checkout. The candidate defaults to HEAD. The recipe builds fresh isolated
checkouts of `f1b270cfed6e13128662cba4662e0021a3de6836` and the resolved commit,
ignores Git replacement refs and runs the Python checks with optimization level 2.
Both engines read the same RQ1 sources. The reduction comparison requires byte-identical
sources at both commits.

The base already includes 322 declarations in 277 files migrated by #128. The narrowing
opts in six further declarations in five files. Together they cover 328 declarations
in 282 files (238 with one, 42 with
two, two with three). The import-only library is exercised through `imported_ring`.
`WORK/audit/migration.tsv` records counts and SHA-256 per file. The other TSVs give
each model's disposition and mark counts. The comparison checks action names and
full operation records, including constructors. These are static counts. Rows overlap.

| Observation | Before | After |
| --- | ---: | ---: |
| Migration reports, accepted / refused | 150 / 200 | 150 / 200 |
| Marked actions, constructors / consuming | 159 / 324 | 159 / 324 |
| Generic log and imported ring, models / marks | 4 / 12 | 4 / 12 |
| Local walk, cases / refused | 136 / 92 | 136 / 92 |
| Typed check alone, cases / refused | 136 / 91 | 136 / 91 |
| Both checks, cases / refused | 136 / 92 | 136 / 92 |
| Generic twins, cases / refused | 136 / 92 | 136 / 92 |
| Imported twins, cases / refused | 136 / 92 | 136 / 92 |
| Discipline inputs, models / marks | 43 / 148 | 43 / 148 |
| Actions passing both WT and SCommittedR, calls / reads | 304, 446 / 12 | 304, 446 / 12 |
| Plain benchmark exports, models / marks | 12 / 49 | 12 / 0 |

No refused fixture became accepted. Three syntax refusals are included in the 200.
Two additional plain benchmark
reports refuse unbound abstract inputs. Discipline retains the three dual-pipeline
models through a separate explicit-effect copy. All 12 plain exports now have zero
marks and no Discipline layout. The targeted Lean runs evaluate the deciders on
exports. They provide no proof that Rust always exports the right marks.

The reduction comparison checks 151 migrated files and five plain files against
the same paths at the base. All seven runs agree on identities and dispositions
for 213 reports (103 non-error, 106 errors, four budget stops). Four typed fixtures
increment an unbounded integer. For these alone every mode checks a prefix with
a 10,000 distinct-state limit. A timeout fails the recipe. The controls also require
rejection of an empty inventory, a missing export and an exact-mode run missing
`dual_20`. The Surface D0 and D0.5 controls use raw ASTs for plain ordered, swapped,
enumerated and dual-pipeline models. Two more controls check the exact calls recorded
for translation when an inherent method and a trait share a name, and when two traits
on one struct share constructor and receiver names. They follow receivers through
conditionals, matches, tuple components, destructuring and calls returning tuples.
The range tests reload both expanded models for each comparison and nested match
bound and check the concrete type of each state field.
Rust rejects the explicit-effect swap. Surface
type checking alone is wider and does not enforce the field identity rule.

### Checks (front end, `spock_types/src/effects/`)

The source checks run on the file before handler substitution. A **carrier** is a struct with an interface field.

The checks and the substitution match type names by their text, before names are resolved.
So that this respects scope, every type parameter that spells the name of a trait, struct or
type of the file (`struct Cell<Net> { v: Net }` beside `effect Net`) is first renamed apart, to
the name with a prime (`Net'`), which no identifier can spell (`effects/hygiene.rs`; the Lean
mirror is `Surface.Effects.renameBound`). A parameter shadows the item it spells, so the
renaming changes no program; before it, such a parameter was read as the trait, its handler or
a carrier, and a valid model was refused (rev 2.18).

- **The state has one name at a time.** A carrier's value is `self` of its own methods, or a
  local bound to the state an action of it steps to (`let s2 = self.act(..)`, or
  `let (s2, r) = ..`). After such a bind the handler is in `s2`: `self`'s interface field is
  used up, `..self` is refused, and `self` is read for its other fields only. A carrier value
  may only have a field read, a method called (an action only as a bind or as the step), or
  be `..base` of the state the action yields. So `f(self)`, `self == x`, `match self` and a
  state built in a value's place are refused. `let s = self` (and `let b = a` for a handler a
  local holds) moves it to the new name and uses up the old one (rev 2.11, Dec 9: the Lean
  discipline checker accepts these, so refusing them was stricter than the theory). An action of a carrier
  called by path (`State::init()`, `Self::act(..)`) is refused anywhere (rev 2.6): it would
  make a second state with its own handler; the model's `init` setting is the only way in.
- **Types.** No field, parameter, constant, alias, variant payload, function result, local
  annotation or binder domain that a model reaches names a carrier, except an action of the carrier that returns
  it (or it and a value). An interface type is only a struct field's type; several fields may
  hold one interface (rev 2.16, below). Nothing but the binding and the handler's own actions names a handler, so
  a handler literal (`Bag { .. }`) or `Bag::new()` in the model is refused.
- **Opacity.** An interface value (the current state's field, or a local an operation bound)
  is only the receiver of an operation or the value put back into the state. The functions
  actions call, every derived field of a carrier, and the functions derived fields call
  (rev 2.6), are checked the same way. Invariants,
  properties and refinement mappings are checked after substitution and may read handler
  state: each is a property of one model.
- **Linearity.** Along each path, the handler an operation returns is the receiver of the next
  operation on that field, and the last one is put back into the state yielded or kept for
  the next step; no handler is used twice or dropped, and an action bind or a tail call needs
  every handler back in its field.
- **Commit.** After the first operation on a path: no `require`, no refutable `let`, no
  `one_of` or `any` over a set or a range that may be empty. An `any` over a named type is
  left to the run-time check. Failures after it are results.
- **Constructors.** `I::new` (the operation without `self`) only in the action the model's
  `init` names.
- **Reads (rev 2.14).** A read's receiver is the handler in hand: the current state's field
  or the local the last operation bound, not one an operation used up. A handler may hold
  another handler (`Flaky { inner: Mem }`): its fields are its own state.
- **Commit across actions (rev 2.14).** Leo's check runs on the lowered program with the op
  marks as its seeds: after an operation, a step may not call an action, an operation or a
  read included, that can stop (`require`, `one_of` over a set that is not a non-empty
  literal, an empty `any`). It closes what the walk leaves to the run-time check, a second
  operation that may fail.
- **Reach (rev 2.11).** The checks run on the actions a model or spec of the file reaches: its
  entries, then the actions those call (by `(owner, name)`; a method call or bare name matches
  any owner, an interface's path each handler a model binds). An action nothing reaches is in
  no behaviour and is not checked. Since rev 2.12 the typed check skips the same actions on
  the IR (`typed::reached_actions`: the model's and its refinements' actions, those it names,
  those an `enabled(..)` asks about, and what they bind), and the type rules below look only
  at declarations a model reaches by name (`effects/reach.rs`): a carrier or interface type
  named only in an unused function, constant, variant or action is not refused (Josh, Dec 10).

**Typed check (rev 2.7, `effects/typed.rs`).** The rules above are a walk over syntax, and a
walk only refuses the forms it knows. Lowering then runs a second check on the IR, by type,
that accepts only listed forms and refuses everything else. A *tainted* type is a handler or
a carrier (or contains one). A tainted value may appear only as a local, a field of a
non-handler base, a tuple component, a struct literal (not a handler) or update in a held
position, argument 0 of a `Call`, or the value of a `Let`; a `Step::Let` may alias any
local or a component of one (linearity moves the handler to the new name). `enabled(..)` of a value that holds a handler is refused (it
reads handler state into a `Bool`); fairness, invariants and properties no action calls may
still ask it. Every function an action reaches is checked; its result and its parameters
after the first may not hold a handler. A handler's own actions are the operations, the
actions whose receiver is a handler, and every action those bind; a model action may bind
only an operation among them (so a handler action outside the interface, such as a `peek`
or a `dup`, is refused at the call). Linearity is checked on the same IR: each held handler,
a `(local, field path)` tagged with the interface of the carrier field it came from, is used
exactly once on each path to a `Yield`. An update that rewrites a handler's field does not
use the old handler, so that handler must have been used before; a handler may go only
into a field of its own interface, which matters when two interfaces are bound to one
handler type. With the syntactic walk switched off (a test-only flag), the typed check
alone refuses Fable's rev 2.4 and 2.5 counterexamples and the 54 violating rev 2.7 cases
(`spock_types/tests/typed_cases`), and accepts that set's 23 allowed programs. The commit
rule stays the walk's and the engine's.

The commit rule's run-time half (rev 9, "each covering what the other cannot"): the engine
counts the states an operation's continuation yields, per result the operation gives, and
reports "A did I.op and then took no step" for a zero (`Inst::Emitted`, both backends). It
covers what the syntactic rule cannot see, such as a guarded action called after the
operation. Its unit is the operation's result, not every later choice: after
`let (n, r) = self.net.send(..)`, `any b: Bool { .. }` with one branch blocked is accepted,
because the driver resolves the choice from the next log line. A continuation inside
`enabled` stops at its first state, so the check fires only where `next` would fail too.
The count is compiled only where it could fire: a continuation that yields to the search or
to `enabled` and yields a state on every path (no `Stop`, no `one_of` or `random`, every arm
and branch of an `if` or `match`, some branch of an `any`, binds only of actions that do the
same) needs none. The operation record a trace line's `ops` is matched against
(`Inst::OpPush`) is compiled only for `spock trace`. Both cut what an effect costs a search
(paper A, RQ1; `spock/bench/effects/`).

### IR

`Action::op: Option<OpSite{interface, op, res}>` marks a handler's action as the operation it
implements, so every `Step::Bind` of it is a call of that operation; `Step::Bind` and its
consumers are unchanged. GPU checking refuses a program with operations; guard and write
coverage goals skip actions that do operations.

### SMT (`spock prove`, `spock check --symbolic`)

The SMT backends do not search reachable states, so they cannot count what an operation's
continuation yields. They rely instead on the static half of the commit rule and close its
one gap. After an operation the front end refuses every step that may fail (`Stop`, a
choice from a set that is not a nonempty literal, an empty `any`, a bind of an action that
can do any of these), except a choice over a type (`any k: K`, `one_of`, `random`), which
yields nothing exactly when the type is empty. `spock_ir::commit::commit_hazards` finds
every step after an operation (or a bind of an action that does one) that may yield no
state; `Program::inhabited` turns a chosen type into a condition on the constants (a
range `lo..=hi` needs `lo <= hi`; atoms need one; an unbound abstract type is an SMT sort
and nonempty, RFD0009). The encoder adds each condition that is not trivially true as a
constant check, proved under the model's assumptions before any obligation, and fails with
"A chooses from `K`, which is empty, after I.op" otherwise; any other hazard, which no
program from the front end has, is refused. Once no obligation remains, `prove` erases the
operation marks (`Program::without_ops`) and records each handler-carrying state field as a
linear opaque field, as an `any Trait` field is, so SROA, COI and the EPR prover apply
(`two_phase_traits` `prove_setnet`/`prove_audited`: 41/41 obligations by EPR, as before the
trait merge). The engine is unchanged. Tests: `spock_smt/tests/effects.rs`.

### Per-key instances (rev 2.9)

A field `logs: Map<K, Log>` holds one instance of `Log` per key (`examples/effects/
keyed_log.spock`; Lean: `EffectKeyed.lean`, one handler per key with a lens). The model
makes every key's instance from one constructor call, `{ k -> h for k: K }` with
`h = Log::new()`, which is "a fresh instance per key" when `new` is deterministic. An
operation runs on one key's instance, `let h = self.logs[k].append(x)` with `k` a local, and
the action puts the instance back at that key, `logs: self.logs.update(k, h)`. Both checks
allow one key per path: two key locals may be equal at run time, so taking two instances
could duplicate one. The typed check tracks a per-key field as one held value with the key
it is taken at (a `LocalId`); the map may not be passed on, read or updated at another key
while an instance is out, and the update must name the same local. Anything else that
reads the map (`len`, `keys`, an index outside an operation's receiver) is refused. The
engine records the key with each operation (`OpRec::key`) and a trace line may name it with
`on` (§3).

### Several interfaces (rev 2.14)

A model may bind several interfaces, one carrier field each
(`bench/effects/replicated_log.spock`: `net: Net`, `disks: Map<Node, Disk>`). The front-end
and typed checks already tracked held values per field; the Lean discipline check
(`formal/Discipline`, `docs/discipline.md` "Several carrier fields") now accepts such models
instead of refusing them. Its handle is the tuple of the carrier fields; an operation on field
`c` runs at the slot path `[.component c]`, plus `[.index k]` on a per-key field; `init` makes
the fields in one row of constructors; a yield puts back every field an operation took. With
one carrier field the term and the theorems are unchanged. The four replicated_log models
accept every action, and 8 IR mutants on it are refused or accepted as expected
(`ci/discipline.sh`).

### Several fields of one interface (rev 2.16)

Dec 10 (Leo's `bench/traits/dual_pipeline_traits.spock`: `left: any Pipeline, right: any
Pipeline`). Two fields may hold one interface; until rev 2.16 the front end refused the second
because a trace line's op named only the interface. Both checks already tracked held handlers
per field; the typed check now tags a held handler with its carrier field (`Interface
(State.field)`), not the interface, so an instance goes back only into the field it came from
(`typed_cases/f3_same_swap`, `f4_same_cross`, `ok_same_iface`). A trace line names the field as
`left.advance` (§3). The Lean discipline check accepts such models (`docs/discipline.md`,
"Several carrier fields"). Since rev 2.17 it translates `&self` reads (`docs/discipline.md`,
"Reads"): a read is an operation that leaves the handle as it was and is no commit point, so
the dual benches' `left_publish` and `right_publish`, which `require self.left.is_ready()`
before an operation, are accepted, and all 7 actions of `dual_8/20/50` pass. `dual_8/20/50` check with Leo's counts: 972, 5,292 and 31,212
states. `examples/effects/two_counters.spock` has three fields of one interface, one per key.

### Not yet

Several keys on one path, a built-in `Result`, a carrier nested in another struct, and
functions that return a carrier. A generic trait's instance is named in traces by its
argument types as lowering prints them (`Log<0..=2>.append`), not as written (`Log<Val>`).
Models with generic or imported traits lose COI, SROA and POR, as lifted effect models do
(`Program::has_unreduced_hooks`); no corpus model has one. The lift still reads a binding by
the handler's actions, so it accepts `type Net2 = Bag;` without `impl Net2 for Bag`, which
lowering refuses for a lowered trait.

Tests: `spock_types/tests/effects.rs` (14, including each rev 2.4 counterexample),
`spock_engine/tests/effects.rs` (13, both backends, 3 for per-key instances), and `typed.rs`'s unit tests, which run
each counterexample with the syntactic walk off. Example:
`spock/examples/effects/token_ring.spock`, one ring over `Bag`, `Fifo` and `Lossy`.

## 2. Certificates

### What a pass means

`certify w F := !w.refused && w.total F && w.oracle.check (F.lcert w) &&
w.nonvacuousAt F 0` (the last is `w.oracle.nonvacuous (F.lcert w) helpers`)
(`formal/Cert/Cert/Spock.lean`), where `w` is built from the IR alone and `F` is the file.

- `certify_sound`: every behavior of the model (`Init ∧ □[Next]`) in which each of the model's
  fairness conditions holds, weakly or strongly as the model says, maps by `f`, up to
  stuttering, to a behavior of the refined spec in which each spec fairness instance is weakly
  fair, and strongly fair where the spec says `strongly_fair`. Via
  `LiveOracle.refines` (leslie-sim Part 6, copied as `Cert/{Live,NodeCert,LiveComplete}.lean`).
- `certify_total`: every reachable state of the model is a node of the certificate
  (`reach_node`), and at each one the evaluator returned a value for the state's successors,
  `f`, the spec's successors at the image, and every spec instance's and helper's steps; and
  for both initial sets. So the specs `certify_sound` is about are the evaluator's results,
  never the empty list or `default` that an error reads as.
- **Machine closure** (`Cert/{FairPath,FairCore,Marks,ClosureTest,Closure}.lean`; fixes finding H1
  of the adversarial review, and F4 and F6 to F8 of the review of PR 22).
  `certify_sound` is about the behaviors in which the model's fairness conditions hold. If
  none is, it says nothing: a model that never steps and declares fairness of an action
  outside its `next` passed, with a ranking that names the action, and the engine reports the
  refinement as holding (`ci/vacuous/phantom.spock`). `nonvacuous` rules this out. It requires
  an initial state and tests, from the certificate graph alone (no witness in the file), that
  the graph is machine closed: from every node there is a path, stuttering allowed, that is
  fair for every helper (`LGraph.MachineClosed`). The test is exact for weakly and strongly
  fair helpers together.
  - The condition. Helper `k` is *discharged* at a node if a step from the node is a step of
    `k`, or `k` is weakly fair and disabled there. A *fair core* (`LGraph.FairCore`) is a set
    `S` of nodes such that, in the graph restricted to `S` (`LGraph.restrict`), each node of
    `S` reaches a node where `k` is discharged, or `k` is strongly fair and disabled at the
    node; for every helper `k`.
    `LGraph.machineClosed_iff : G.Closed → (∀ k, k ∈ ks) → (G.MachineClosed sf ↔ ∀ n <
    G.size, ∃ S, G.FairCore sf ks S ∧ n reaches S)`. Sufficiency (`FairCore.fairFrom`): the
    path that stays in `S` and discharges the helpers in turn is fair; a strongly fair helper
    it skips is never enabled again in `S`. Necessity (`Path.fairCore`): the nodes a fair
    path visits from some time on are a fair core, the time being late enough that every
    strongly fair helper that is not taken again is no longer enabled.
  - The test. `LGraph.core` computes the largest fair core (`core_fairCore`,
    `core_greatest`): start from all nodes and drop the nodes at which some helper fails the
    condition inside the nodes that are left, until a round drops none; a round is one
    backward reachability per helper. `LGraph.mcB` then asks that every node reaches the
    core. `LGraph.mcB_iff : G.Closed → (∀ k, k ∈ ks) → (G.mcB sf ks = true ↔
    G.MachineClosed sf)`, with no hypothesis on the labels. When every helper has a step of
    the graph wherever it is enabled, the usual sub-action condition, every node is in the
    core and the first round drops nothing (`LGraph.machineClosed_of_subaction`).
  - What a pass adds. `certify_fair_extension` (over `Act.Run`:
    `certify_fair_extension_act`): every finite prefix of every behavior of the model
    extends to a behavior in which each of the model's fairness conditions holds. This is
    machine closure of the model's fairness with respect to `Init ∧ □[Next]` (Abadi and
    Lamport), so the fairness hypothesis excludes no finite run. `certify_nonvacuous`
    (`certify_nonvacuous_act`): some behavior of the model is fair and has the behavior of
    the spec that `certify_sound` gives it. `certifyIR_sound` states all three: the
    refinement, the extension, and a fair behavior.
  - What a failure means. `LiveOracle.fair_extension_iff` (for a World:
    `certify_closure_iff`): on a certificate whose `LiveOracle` check passes and whose nodes
    are all reachable from its initial nodes, the test passes iff every finite prefix of
    every behavior of the model extends to a fair behavior. A certificate with an
    unreachable node that starts no fair path fails the test whatever the model is, so
    reachability is tested too: `LGraph.reachB ini` (`Cert/Marks.lean`) marks the initial
    nodes and passes forward over the edges until a pass marks nothing new, and asks that
    every node is marked; `LiveOracle.reachable` is that test on the certificate's graph. It
    is sound (`LGraph.reachB_sound`: if it passes, every node is reachable from the initial
    nodes); that it passes whenever every node is reachable is not proved. With it the
    equivalence has no reachability hypothesis (`LiveOracle.fair_extension_iff_reachable`,
    `certify_closure_iff_reachable`), and `certify_not_closed`: if the `LiveOracle` check and
    the reachability test pass and `mcB` fails, the model's fairness is not machine closed.
    `certify` does not run the reachability test and still rejects whenever `mcB` fails, so
    the chunk and part theorems are unchanged. `spockcert` runs it only to word a failure:
    when the rest of the `LiveOracle` check passes and `mcB` fails, it prints "the model's
    fairness is not machine closed: a finite run of the model has no fair continuation" if
    the reachability test passes, which is then a theorem about the model, and otherwise "a
    certificate node has no fair continuation, and some certificate node is not reachable
    from the certificate's initial nodes along its edges (certify_unreachable_node): the
    certificate is not the graph the model reaches, so this is no verdict on the model's
    fairness". The second message states what `certify_unreachable_node` proves of a failed
    reachability test. `not_closed_iff` and `certify_not_closed_iff` are corollaries of
    `fair_extension_iff` and `reachable_iff`, and their docstrings say so. The
    reachability test passes on the certificates of `ci/certs.txt`; the second message is
    printed for none of them.
  - Examples (`Cert/ClosureExamples.lean`, by `decide`; `Cert/Kernel/Phantom.lean`, by
    `decide +kernel`): `mcPhantom` and `mcConflict` (two strongly fair helpers that exclude
    each other) are rejected and not machine closed; `mcGap` (a strongly fair helper enabled
    at a node a fair path leaves for good, although the node stays reachable) is machine
    closed and accepted, which the test of PR 22 rejected; `mcLate` (a step of a helper that
    starts where the helper is disabled) is accepted. `reachB_cycle`, `reachB_unreachable` and
    `reachB_two_passes` (a graph whose nodes are not in the order they are discovered) are
    the reachability test. `Phantom.not_closed` is the statement about the model, by
    `certify_not_closed` with `Phantom.reachable`.
  - Cost: per helper and round, its enabledness at every node, its steps (at every node for
    a strongly fair helper, where it is enabled for a weakly fair one) and one backward
    reachability; one round on every corpus model. The test is one computation over the
    graph, so a split check runs it in one part: chunk `0` of `--chunk j/k` and part `0` of
    the kernel form (`World.nonvacuousAt`; `certifyChunk_all` and `certify_of_parts` as
    before). `allocator_implementation` (43 helpers) checks in 26 s in one
    process, as with the test of PR 22; in four chunks, chunk `0` takes 10.9 s and the
    others 4.6 to 5.7 s (4.9 to 7.5 s each when the test was split by helper). A model with no fairness
    is unaffected, and its chunk `0` reads no more rows than the others
    (`World.nonvacuousAt_rowfree`).
- Evaluator errors are errors: a function or action called with the wrong number of
  arguments is an error, not a write past the end of its locals (rev 2.6), so a `changes`
  view of the wrong arity fails `total`. `certify_total` covers every call `total` checks
  except the `changes` views.
- `LGraph.check_iff`: a ranking exists exactly when no fair path of the graph violates the
  instance, so the ranking rule is complete; a model the engine passes and Spock cannot rank
  is a disagreement between the two, reported as an error.

All of these depend on `propext`, `Classical.choice` and `Quot.sound` only (`Cert.lean`
prints them in CI).

### The World (from the IR)

| `LiveOracle` field | Spock |
|---|---|
| `concrete` | the model: `initStates`, and `successors s` without self-loops, by the Lean IR evaluator |
| `abstract` | the refined spec's `init` and `next` actions, same evaluator |
| `obs_c`, `obs_a` | `f` (the `via` function), the identity |
| `ι`, `A i` | each spec fairness condition per binder combination; `<a_i>`: a step of the action that changes its view |
| `enB i` | enabledness of `<a_i>` by full enumeration, not the evaluator's short-circuit |
| `κ`, `H k`, `sf k` | the model's fairness instances as `<b_k>` steps; `sf` from `strongly_fair` |
| `strong i` | the spec condition's `strongly_fair`, from the IR, never from the file |

`World.ofProgram` is pure. A model with constraints, a symmetry or a view is refused
(`refused`): its graph is a quotient or a subgraph of `successors`.

### File format (version 3)

```json
{ "spec": "specs/ewd840.spock", "model": "ring_of_3",
  "program": <spock_ir::Program>,
  "certificate": {
    "version": 3, "refinement": 0, "depth": 2,
    "nodes": [ V ],
    "init": [ n ],
    "edges": [ [ n ] ],
    "fairness": [ { "fairness": j, "binders": [V], "strong": false,
                    "q": [bool], "levels": [ [ [rank, helper-or-null] ] ] } ],
    "helpers": [ { "fairness": j, "binders": [V], "strong": false } ] } }
```

Version 3 (rev 2.7) stores states and successor lists only. The checker derives the rest:
`rep n` is the refinement mapping applied to node `n`'s state by the Lean evaluator, the
segment of an edge `n -> t` is `[rep n, rep t]` (Spock's segments are two states, a step or a
stutter), and witnesses are zero. Nothing derived is trusted from the file, so an emitter
fault in `rep` can no longer pass; a wrong mapping shows up as a failed `check`. `spockcert`
reads only version 3.

`V` is a `spock_ir::Value` in serde form, decoded with sets and maps in canonical order, so
`DecidableEq Val` is value equality. `q` is the instance's action enabled at the node's image.
`levels` are per node, outermost first; a null helper is a level for a component without `Q`,
allowed only for a strong instance. The loader matches the file's instances and helpers to the
World's by condition and binder values, and each successor the evaluator computes to the edge
whose target equals it; `check` re-tests every match.

### The ranking Spock emits

Spock builds the ranking the completeness proof builds (`LGraph.lvD`). Per strongly connected
component of the nodes still to rank, over edges that aren't `C` steps (edges whose segment
shows an `A i` step): a helper enabled throughout and never taken inside gives a weak level;
for a strong instance, a component without `Q` gets a `none` level; otherwise a strongly fair
helper enabled somewhere and never taken inside gives a strong level, and the component is
ranked again where the helper is disabled. Ranks are positions in a reverse topological order
of the components (iterative Tarjan). A state with no `C` step reachable inside `Q` and no
such helper is a fairness violation, which the engine's own liveness check has already
reported.

### What is trusted

- The Lean IR evaluator renders Spock's semantics (`formal/SpockIR`; tested by the walk diff in
  `spockir.yml`, not proved: "The walk diff" below says what it compares). `Eval` is total and structural (`evalF`, on a fuel argument), so the kernel can run it.
- The Spock front end (source to IR, RFD0005's lowering, handler substitution), the JSON
  decoders, and the reading of RFD0005's fairness as `A`, `Q`, `H`, `sf`.
- `spockcert` aligns the file with the World and runs `certify` as compiled code, or one
  chunk of it: `--chunk j/k` runs `certifyChunk w F k j`, and `certifyChunk_all` proves that
  all `k` chunks pass exactly when `certify` does (CI runs the chunks as separate processes
  and requires each to pass). Lean threads (`Task.spawn`) gave no speedup, because objects
  shared across tasks use atomic reference counts; no Lean
  theorem about a given file is produced by a compiled run. The kernel-checked files
  (`spockcert --lean`, "Every declared refinement, and kernel-checked certificates" below)
  are theorems; they exist for nine small certificates.
- Binding: with `--ir IR.json`, the embedded program must equal an IR made from the source on
  its own (`spock check --ir-json`), and the pass is about that program. Without `--ir` the
  verdict says "unbound" and the exit code is non-zero. CI makes the IR with the same binary, so this catches an edited
  file, not an emitter fault. The printed IR fingerprint is Lean's 64-bit `hash`, not a digest.

### The walk diff (rev 2.13)

Translation validation of the Lean evaluator against the engine, on random walks: 20 walks
of at most 40 steps of every corpus model (`spock/specs`, `spock/examples`), and of
`ci/walk_specs/views.spock`. `spockir.yml`, job `walks`, runs it against the engine in
`spock/`, the one that writes certificates. It is a test: agreement on the states the walks
visit, not a proof, and both sides read the same IR from the same front end.

The engine side is `tools/spock/walk_dump.rs`, an example of `spock_engine`. A probing
walk (`walk::Walks::probe`, `walk::Probe`) evaluates at each state of the walk what a
certificate reads there, for every refinement the model declares: every successor `next`
emits, the image under the mapping, and each fairness instance's `enabled` and `taken`
with the predicates `spock check --certificate` compiles (`properties::fair_via`), with the
instance lists (condition, binders, arguments, strong flag) and each `changes` view. The
Lean side is `spockwalk` (`formal/Cert/WalkMain.lean`), which computes the same with the
definitions `certify_sound` is about: `World.ofIR`, `instancesAll`, `callFn` on the
mapping, `absInits`, `absSucc`, `succL`, `enabledB`, `angleB`, `view`. `ci/walkdiff.py`
compares, per dimension:

| Dimension | Engine | Lean |
|---|---|---|
| `init`, `step`, `error`, `invariant`, `moves` | the walk: its states, where it erred or stopped, the moves offered | `initStates`, `successors`, `predicate` |
| `succset`, `succorder` | the successors that are not the state, as a set and in order of first occurrence | `World.succL` (self-loops removed) |
| `map` | the image of each walk state, per refinement | `callFn w.map [s]` |
| `specinit` | a walk exists, so the initial-states property held | the image of the first state is in `absInits` |
| `specstep` | the walk went on, or stopped on the refinement's step property | the images are in `absSucc`, or equal |
| `instances`, `strong` | the instances of each spec's and the model's fairness, in order | `instancesAll` |
| `enabled` | the compiled `enabled`, per instance and state | `enabledB` (full enumeration), with `instOK` |
| `taken` | the compiled `taken`, per instance, state and successor | `angleB` |
| `view` | the `changes` view, per instance and state | `World.view` |
| `canonical` | each state as the engine wrote it | the value Lean decodes it to, written back; and `Val.canonical` of every value Lean wrote |

Values are compared as written. `walkdiff.py` used to sort sets and maps on both sides
before comparing; it now sorts nothing, and a set or map whose elements are in another
order on the two sides is a disagreement of its own kind (`*_order`). The engine writes a
set or map in the order its store holds it, which is sorted in Spock's order
(`spock_engine/src/order.rs`, `report.rs`); the dump sorts nothing. That this is Lean's
canonical order (`Val.cmp`) is what `canonical` tests. The script exits 1 on any disagreement, which it did
not before. Lean `limit` and `unsupported` answers are inconclusive.

A run that compared little is a failure too. A probed walk that Lean leaves unanswered (no
instance lists in its first line, no `refs` at a state, a list shorter than the model's
refinements or instances) is a disagreement (`probe_*`), not a skipped comparison. The
script exits 1 when no model agrees (an empty walk directory, every model timing out), and
below the floors CI gives it: `--min-agree 190` models, and per dimension `--min-models`
190 for the dimensions every model has, 65 for `strong`, `enabled`, `taken`, 20 for `map`,
`specinit`, `specstep`, 2 for `view`. `walk_dump` failing or timing out fails the job; it
used to be reported and ignored.

Result at this revision (257 models: 255 of the corpus and the 2 of `views.spock`):
199 agree, 53 are refused by the engine's walk (28 constraints, 16 symmetry, 9 no initial
state or no walk), 4 do not load in Lean (`BitVec` values), 1 times out in Lean
(`game_of_life/four_by_four`: 65,536 initial states). No disagreement in any dimension:

| Dimension | Comparisons that agree | Models |
|---|---|---|
| `succset`, `succorder`, `canonical` | 77,651 each | 199 |
| `map` | 12,807 | 23 (27 refinements) |
| `specinit` | 540 | 23 |
| `specstep` | 12,267 | 23 |
| `instances` | 4,520 lists | 199 |
| `strong` | 7,520 | 72 |
| `enabled` | 240,438 | 72 |
| `taken` | 984,022 | 72 |
| `view` | 11,808 | 2 |

`error` has no comparison: no walk of the corpus ends in an evaluation error, and Lean errs
at no walk state. The dimension would report a difference; this run is no evidence that the
two sides err at the same states. The other four of the model (`init` 3,980, `invariant`
77,561, `step` and `moves` 73,671 each on 198 models) agree as before.

22,083 of the 77,651 states have a self-loop or a repeated successor, so the removal is
exercised. No corpus fairness has a `changes` and no corpus walk stops on a refinement's
step property; `ci/walk_specs/views.spock` has both, and is the only evidence for `view`
and for a step the engine rejects (20 walks). Not compared: a model with a `view` (the
engine does not check one, `compile.rs`), a model the walk refuses (constraints, symmetry),
the liveness verdicts, and the ranking.

Seeded bugs (`walkdiff.py --seeded`, on the models that agree within 2 s and have a place
for the bug): a wrong mapping in the IR Lean reads (the first Boolean negated, integer
plus one, or set emptied) is caught on 18 of 18 models, a dropped fairness condition on 70
of 70, a flipped strong flag on 70 of 70, a set written in reverse in the engine's file on
20 of 20 and in Lean's answers on 20 of 20. CI fails if a kind is caught on no model.

Those three change data that both sides pass through, so they test the comparison. A
fourth, `wrong_guard`, changes what the Lean evaluator computes: the first fairness
condition's action is replaced, for that condition only, by a copy whose leading `require`
is negated (or, without one, that is never enabled). `next` keeps the original, so the
successors still agree, and only `World.enabledB` and `World.angleB` of that instance can
show it: caught on 70 of 70 models, each in `enabled` and `taken` and in no other dimension.

The operator swaps of rev 2.7 (`--mutants`) still run, on the model's part alone: 474 of
563 are caught (the rest are equivalent or in code the walks do not reach). The step used
to print the count and pass; CI now fails below `--min-caught 440`.

**Values out of canonical form.** `spockwalk` also runs the evaluator from each walk state
with every set and map reversed (`Val.scramble`), and compares with the answer from the
canonical state. The evaluator neither ignores the order nor refuses it: the successors
differ in 42,311 of 58,360 such states and are the same in 14,578 (1,471 in another
order), an invariant's value differs in 4,259, and on the `views` models an instance's
enabledness differs in 730 of 856 (a reversed set makes the view "change"). The cause is
in the value operations, which assume sorted input: `Val.put` on an unsorted map adds a
second entry for a key it has, and `Val.cmp` orders a set by its list. So structural
equality of `Val` is the semantic one only for canonical values. Both decoders make them
(`decodeVal`, `Bin.read`: `Val.mkSet`, `Val.put`), and every value the evaluator returned
from a canonical state in this run is canonical (0 of 77,651 states with a value out of
form among the state, its successors, images and views). That the evaluator keeps
canonical form is tested here, not proved.

### The walk diff on the VM

spock has two backends: machine code (Cranelift) and a bytecode VM (`SPOCK_VM=1`, and always
in wasm). Everything above runs on machine code. The VM is diffed against Lean through the
machine code: `spockir.yml` dumps the same walks on the VM, twice, each in a fresh process,
and `ci/backenddiff.py` requires every model's walk document to equal the machine code's
exactly (the timing field `ms` aside; sets, maps and lists in their order). Equal documents
make the same comparisons with Lean, so the table above holds for the VM as written, and the
diff costs a dump, not a second Lean run. Where a model's documents differ, the script diffs
both backends' walks against Lean (`walkdiff.diff_model`) and reports which one Lean agrees
with. It follows Diffo's standard (pae-labs/Diffo):

- every model is a counted cell: `same`, `differ`, `missing` (in one dump or the IR census
  but not both dumps), or `refused` (every walk refused, or the run erred before one: the
  documents must still be equal, but no state was compared). Floors: at least 205 `same`,
  at most 56 `refused`;
- the VM's second dump must equal its first (determinism);
- seeded changes to copies of the VM's documents (a state value, a set reversed, a step
  dropped, an offered count, a probe answer, the stop reason) must each be a `differ`, and
  Lean must blame the VM for a changed state value;
- `ci/backends_known.txt` lists expected differences; it is empty, and an entry that stops
  differing fails.

The symmetric walks (`symwalks`) get the same diff, without the Lean attribution, and
`ci/symreach.py --vm` runs `spock check` on the VM for each symmetry-with-effects model,
whose distinct states, verdict and warning must equal the machine code's.

Result on main b8daae5 (local run): 214 of 267 models `same`, 53 `refused` (28 constraints,
16 symmetry, 7 no initial state, 1 no walk, 1 run error), none `differ`; the VM's two dumps
are equal; 36 of 36 seeded changes caught, Lean blamed the VM for 8 of 8 changed values.
Symmetric walks: 173 `same`, 54 fuzz specs erring before a walk, none `differ`. Symmetry
with effects: 11 of 11 models answer the same on both backends.

Not covered: the 28 models with constraints and the 16 with a symmetry are refused by the
plain walk on both backends (symmetric models are walked by `symwalks`); and a check's
search (`spock check` verdicts and counts) on the VM is diffed against Lean by the verdict
diff, not here.

### Results

`ci/certs.sh` (`.github/workflows/certificates.yml`):

- 24 refinements of 20 models pass with `--ir`, from 9 to 29,279 states: every index of the
  `refines` of 18 corpus models, one effect model and `ci/fair/gate.spock` (next section). The
  largest with fairness, `allocator_implementation` (17,701 states, 7 spec instances, 43
  helpers): 13.6 MB (56 MB in version 2), loads in 2.6 s (7.4 s), checks in 19 to 20 s in
  one process and in 8 to 9.4 s wall in four chunks on four cores (each chunk loads the
  whole file; CPU time goes up by about half). With the machine-closure test (rev 2.12):
  26 s in one process, and 12 to 13 s wall in four chunks, chunk `0` being the longest. `barriers/six` (29,279 states):
  8 MB (60 MB), 3.6 s to 2.5 s.
- The effect model: `examples/effects/token_ring.spock`'s `live` (the lossy ring with a fair
  `deliver`) refines `ring_spec::main`, an abstract ring with weakly fair `arrive`, through
  `as_spec`. Handler state is ordinary state after substitution, so no checker change. `write_through_cache/live` (a strongly fair helper) and
  `scheduling_allocator/refinement` (strong spec fairness) pass.
- Seeded wrong certificates fail on seven models, 10 kinds each where they apply, the token
  ring's 10 included (`ci/cert_mutants.py`); a mutant runs only if its base certificate
  passes. Version 3 has no representative to mutate. The
  erroring-view mutant runs unbound, so it fails on `total`, not on the binding.
- A vacuous refinement: `ci/vacuous/phantom.spock`'s `stuck` (no step, weak fairness of an
  action outside `next`). Spock passes it and writes a certificate; `spockcert` fails it
  ("the model's fairness is not machine closed: a finite run of the model has no fair
  continuation"), whole and in chunk 0, and passes `toggles`, the same fairness on a model
  that takes the action, and `avoids`, a strongly fair action outside `next` that is enabled
  at a state every fair behavior leaves for good (the graph of `mcGap`). The kernel form is
  `Cert/Kernel/Phantom.lean` (`rejected`, `not_closed`, `live_check`). All 24 certificates of
  `ci/certs.txt` and the nine kernel-checked ones pass the test.
- A liveness-failing refinement: `write_through_cache`'s `live` with its strong helper made
  weak. Spock refuses it and writes no certificate; `live`'s certificate with that program
  embedded fails `spockcert`, and so does `live`'s certificate checked against that IR.
- Six refused refinements are asserted with their reasons (`ci/certs_refused.txt`): four of
  the corpus, constraints (3) and `increment_racy`, which doesn't refine, and `gate.spock`'s
  `starved` and `held` (next section). Symmetric models are certified as quotients (F0015,
  `ci/certs_sym.txt`). Not
  run in CI: `ewd998` (two models) and `paxos/three_ballots` take longer than a minute, and
  `scheduling_allocator/three_clients`. `braf/braf` (onto `raf::main`) is symmetric and
  certified as a quotient, also outside CI: `spockcert` takes 644 s on it (F0015). So
  "every declared refinement" is of the models the three lists name, not of the corpus.

### Every declared refinement, and kernel-checked certificates

- **Every index.** `spock check --certificate` certifies one of the model's `refines`
  (`--refinement N`, default 0). `ci/certs.sh` reads the number a model declares from its IR
  (`model.refinements`) and certifies each index; `spockcert` prints the index in its verdict
  ("refinement 1 of 2 (refines peterson::main via State::as_peterson)"). The 20 models of
  `ci/certs.txt` declare 24 refinements, and all 24 pass, as JSON and as `.bin`. The four
  that index 0 left out: `lock_hs/two_procs` onto `peterson::main`, `increment_locked/two_threads`
  and `increment_seq/seq_threads` onto `increment_racy::main`, and `write_through_cache/live`
  onto `internal_memory::live_each` (4 spec fairness instances, 5 helpers).
- **Kernel-checked.** `spockcert --lean OUT.lean` writes the program and the certificate as
  Lean terms with `theorem check : certifyIR prog k file = true`, proved by `decide +kernel`
  in parts of 8 nodes, `refines := certifyIR_sound check`, and
  `fairness`: the strengths of the spec's fairness instances and of the model's helpers
  (`fairShape`, `Cert/FairShape.lean`), also by `decide +kernel`. `ci/kernel_certs.sh`
  re-emits each committed file and diffs it, and fails if a listed model declares a
  refinement that has no file. `lake build` in `formal/Cert` is the kernel check.

  | file (`formal/Cert/`) | model, refinement | nodes | spec instances (strong, weak) | helpers (strong, weak) | build |
  | --- | --- | --- | --- | --- | --- |
  | `Cert/Kernel/TokenRing.lean` | `token_ring/live`, 0: `ring_spec::main` | 6 | 0, 1 | 0, 1 | 3 s |
  | `Cert/Kernel/IncrementLocked.lean` | `increment_locked/two_threads`, 0: `increment_abstract::main` | 9 | 0, 0 | 0, 0 | 2 s |
  | `Cert/Kernel/IncrementLockedRacy.lean` | `increment_locked/two_threads`, 1: `increment_racy::main` | 9 | 0, 0 | 0, 0 | 4 s |
  | `Cert/Kernel/LockHs.lean` | `lock_hs/two_procs`, 0: `lock::main` | 28 | 0, 0 | 0, 0 | 7 s |
  | `Cert/Kernel/LockHsPeterson.lean` | `lock_hs/two_procs`, 1: `peterson::main` | 28 | 0, 0 | 0, 0 | 9 s |
  | `Cert/Kernel/Peterson.lean` | `peterson/two_procs`, 0: `lock::main` | 42 | 0, 0 | 0, 0 | 13 s |
  | `Cert/Kernel/Gate.lean` | `ci/fair/gate.spock` `fair`, 0: `gate_spec::main` | 12 | 2, 2 | 2, 4 | 12 s |
  | `Cert/Kernel/Avoids.lean` | `ci/vacuous/avoids10.spock` `avoids`, 0: `tick_spec::safe` | 20 | 0, 0 | 1, 0 | 4 s |
  | `KernelBig/Ewd840.lean` | `ewd840/ring_of_3`, 0: `sync_termination_detection::main` | 302 | 0, 1 | 0, 1 | 868 s, 5.1 GB |

  Build times are per module, on 4 cores with the modules in parallel (`Ewd840` alone). The
  counts are each file's `fairness` theorem, and for `Cert/Kernel` also
  `Cert/Kernel/Fairness.lean`. Five of the nine are safety theorems (no fairness instance,
  no helper).
- **Memory of the default build.** `lake build` in `formal/Cert` elaborates as many modules
  at once as Lean has threads, and Lake 5.0 (Lean 4.36) has no `--jobs`; `LEAN_NUM_THREADS`
  bounds it. A build from nothing (all four packages, 204 jobs; 4 cores, the `lean` and
  `lake` processes' resident memory summed every 2 s): 4 threads 58 s and 4.6 GB peak, 2
  threads 94 s and 2.8 GB, 1 thread 169 s and 1.7 GB. The two CI jobs that run it on `jog`
  (2 vCPU, 8 GB) set `LEAN_NUM_THREADS=2`, the runner's own core count, so the bound does
  not depend on what the runner reports.
- **Non-vacuity by parts.** A file of more than 8 nodes is checked in parts. The
  machine-closure test is one computation over the whole graph, and in the kernel it does
  not fit: for `ewd840` it alone was killed at 13.4 GB. When every helper that is enabled at
  a node has a step from it (the helpers are sub-actions of `next`), `spockcert --lean`
  writes parts of `certifySubPartIR` (`Cert/SubAction.lean`): the per-node checks and that
  condition, from which `certify_of_subParts` proves the test passes
  (`LGraph.machineClosed_of_subaction`, `LGraph.mcB_iff`) and `certify w F = true`.
  Otherwise it writes `certifyPartIR` parts, whose part `0` runs the test. Six of the seven
  multi-part files are of the first kind. The seventh, `Avoids`, is of the second:
  `ci/vacuous/avoids10.spock` is `phantom.spock`'s `avoids` (a strongly fair action that is
  no step of `next`) with a counter that makes 20 states, so three parts, and
  `ci/kernel_certs.sh` fails if its file stops being in that form. The kernel also runs the
  test itself in `TokenRing` (one part, a weak helper), in `Phantom.lean`, and on `Gate`'s
  graph with its strongly fair helpers (`KernelFairness.gate_closure_test`, 4 s).
- **Weak and strong fairness in the kernel: `Gate`.** `ci/fair/gate.spock` is a lock for two
  processes (12 states, 20 steps): `take(p)` is strongly fair, `finish(p)` and `unlock(p)`
  weakly fair. It refines `gate_spec::main`, whose `enter(p)` is strongly fair and whose
  `leave(p)` is weakly fair. Each kind is needed: with `take` weakly fair (`starved`) spock
  reports "fairness 1 is violated" (a waiting process is overtaken forever), and without
  fairness of `unlock` (`held`) "fairness 2 is violated"; both are in `ci/certs_refused.txt`.
  It is written for this purpose and is not a corpus model.
- **`ewd840` is not in the default build.** `KernelBig` is a Lake library outside
  `defaultTargets`; `lake build KernelBig` checks it (870 s wall, 5.1 GB peak, one process,
  parts one at a time). `.github/workflows/kernel-big.yml` runs it on `jog-4vcpu` weekly,
  on request, and on a push that changes a file the check reads: `KernelBig`, the modules
  it imports (18 of `Cert`, and `SpockIR`, `Composed`, `TypedTLA`) and the Lake
  configuration. `ci/kernel_big_paths.py`, run by `certificates.yml`, computes that import
  closure and fails if the workflow's paths miss a file of it. A push that changes none of
  them cannot change the check's outcome, short of the toolchain or the runner, which the
  weekly run covers. Measurements, including the failed attempts, are in
  `formal/Cert/KernelBig/README.md`.

### Binary certificates (rev 2.11)

A certificate path ending `.bin` gets a binary file with the same content as version 3's
JSON (`Certificate::write_binary`, read by `formal/Cert/Cert/Bin.lean`). Little-endian:

```text
"SPOCKCRT"  u32 version  u32 0
u64 h  header: h bytes of JSON (spec, model, program, version, refinement, init, fairness, helpers, depth)
u64 t  u64 entry_end[t]  entry bytes   value table
u64 n  u32 node[n]                     node i is table entry node[i]
u64 edge_end[n]  u64 m  u32 target[m]  node i's successors = target[edge_end[i-1]..edge_end[i]]
```

- **Values** (`spock_ir::value_bytes`): a tag byte, then LEB128 varints (zigzag for `Int`),
  no field names. The tags are pinned by a test.
- **Sharing.** The table hash-conses compound values: an entry's compound child is tag 11
  and the index of an earlier entry. A node is one entry. States that share a node record,
  a message or a log share its bytes.
- **Writing.** `certificate()` interns each state as it decodes it, and the file is
  serialized straight to disk, as is JSON now. Neither holds a decoded tree per state.
- **Trust.** The reader is outside the trusted base, like the JSON one. A wrong decoding
  only makes `certify` fail, since the checker recomputes successors and compares values.
  `ci/bin_mutants.py` damages a `.bin` (a node naming another entry, an edge to another
  node, a node past the table, a table byte, a cut-off file); each fails or is refused.
- **Chunk-local loading.** `spockcert --chunk j/k` now computes the successor rows (`tgt`,
  `seg`) only for its nodes `n % k = j`, and leaves the other rows empty. The exceptions are
  a chunk that holds a spec fairness instance `i % k = j`, and chunk `0` of a model with a
  fairness condition: the graph check of the one and the machine-closure test, which runs
  in chunk `0` alone, read every row.
  `LiveOracle.checkNode_congr` (`Cert/ChunkLocal.lean`, no `sorry`, axioms `propext` and
  `Quot.sound`) proves that `checkNode` at `n` reads only `n`'s row and the node-indexed
  fields. `SpockCert.certifyChunk_local` lifts it to the file: two files that agree but for
  the rows of other chunks' nodes (and, when an instance is in the chunk or the chunk is chunk `0` of a model with a fairness condition, on every row) get
  the same `certifyChunk`, so `certifyChunk_all` covers the emptied files (axioms `propext`,
  `Classical.choice`, `Quot.sound`).
  Every seeded mutant of `peterson` and `scheduling_allocator` fails in some chunk.

Results (4 cores, Lean 4.36, spockcert with PR 7's evaluator for `SeqOf`):

| certificate | states | file | peak to write | Lean, 1 process | Lean, 4 chunks |
|---|---|---|---|---|---|
| raft-rs `cert3` (§4) | 770,206 | 40 MB (JSON: out of memory past 13.8 GB) | 0.29 GB | 8.1 min, 0.57 GB | 2.2 min, 0.35 GB each |
| raft-rs `cert3`, pre-vote on | 4,034,040 | 212 MB (52 B a state) | 1.6 GB | not run | 9.4 min, 1.5 GB each |
| raft-rs `cert3_small` | 16,002 | 1.6 MB (JSON 64 MB) | | 14 s (load 4.5 s) | |

The state table takes about 24 B a state; the rest of the file is edges (4 B a target, 8 B a
node offset). spock checks the 4.0M model in 22 s (72 s with the certificate's graph). The
Lean check is about 26 times that on 4 chunks. Each node's successors are evaluated twice,
once to align the file's edges with the oracle's order (untrusted) and once in `checkNode`.

### Not yet

- Evaluating each node's successors once instead of twice. That changes `checkEdge` to
  find a successor among the node's edges rather than at an aligned index, a change to the
  checked algorithm.
- Fairness instances still make every chunk compute every row.
- `ewd998/four` has a state constraint, which certificates refuse. A guarded step, as in
  raft-rs `cert3`, changes the state count, and its 219M states (the spec's notes) are past
  this machine.

### Forward-backward certificates (Lean side only)

`Cert` gives each node one abstract representative, chosen when the concrete step happens:
a forward simulation with history. It is incomplete when the abstract spec makes a choice
earlier than the concrete one (prophecy): `prophecy_no_forward`
(`formal/Cert/Cert/Backward.lean`) shows no `FairObsSim` exists for a two-state example.

- Format `BCert`: a graph whose nodes carry a concrete state and a nonempty *list* of
  abstract images. Several nodes may carry the same state (history), a node may carry
  several images (prophecy). Per edge `(n, k)` and image `a'` of the target, `back n k j`
  is a segment `[a, …, a']` from an image `a` of `n`. Nodes and edges are addressed as in
  `Cert`; a `Cert` is the case of one image per node.
- Checker `SafeOracle.checkB` (`SafeOracle` is `CertOracle`'s non-fairness fields): an
  initial node's images are all initial; each image agrees with its node's observation;
  each successor's every image has its segment (`segCheck`). `checkBRange` splits it.
- Meaning `SafeOracle.refinesB`: a pass gives, for every behavior `Init ∧ □[Next]`, an
  abstract stuttering behavior with the same observations up to stuttering, related by the
  certificate at the matched points. The graph is the intermediate spec: concrete state to
  node is a forward `ObsSim`, node to image a backward `BackObsSim`, image-finite because
  images are lists; `refines_fwd_bwd` composes them. Backward soundness is König's lemma
  over the image lists (`back_koenig`, Sim.lean, now also the proof of leslie-sim's
  `BackwardSim.soundness`).
- Examples by `decide`: prophecy alone (`proph_check`), history and prophecy together
  (`r_check`: the abstract spec's first undecided state differs from later ones, so
  `none` needs two nodes), and three seeded wrong certificates rejected, among them the
  one-node-per-state version of `r_check`.

Completeness (`formal/Cert/Cert/Complete.lean`). `FinTraceIncl C A`: every finite concrete
execution has an abstract chain with the same observations, one `VPath` per step.
`fwd_bwd_complete`: it yields a forward `ObsSim` from `C` into `A` determinized along `C`'s
histories (states: the observation and the set of abstract states a matching chain can
be in) and a backward `BackObsSim` from there to `A`, image-finite when `A` has finitely
many reachable states. `refines_iff_fin_trace`: for such `A`, refinement of TLA behaviors
(observations up to stuttering) holds iff `FinTraceIncl` does. This follows Lynch and
Vaandrager's (1995) forward-backward completeness, over observed states with stuttering,
under a stronger finiteness hypothesis than their finite invisible nondeterminism.

Not yet:
- Spock emits no `BCert`. Its refinements are mappings, so forward certificates suffice;
  a `BCert` matters once a refinement needs prophecy.
- Completeness at the level of certificates: when `C` is finite too, pairs (concrete
  state, set) are finitely many and could be a `BCert`'s nodes, but nothing generates them.
- Fairness. Plausible route: ask every backward segment of a `C i` edge to contain an
  `A i` step and `wf_reflect` of every image, then reuse `FairObsSim.refines` as
  `BackObsSim.refines` does. Not done. Completeness cannot extend to liveness as stated,
  since fair behaviors are not determined by their finite prefixes.

## 3. Effect traces

A log line is `{action, args, ops, state}` (RFD0008 plus `ops`).

- **Format.** `"ops": [{"op": "Net.send", "args": [1, "Token"], "res": "Delivered"}]`. `op`
  is `Interface.op`, `field.op` for the carrier field it ran on (rev 2.16), or `op` alone when
  one interface has it. Where several fields hold the interface, `Interface.op` and `op` say
  nothing of the field, and the spec's operations in a miss are written `field.op`; `args` are the arguments after
  the handler; `res` is `T` of `-> (I, T)`. `args` and `res` may be left out or `null`. A line
  without `ops` says nothing of them, as RFD0008 reads any field a line leaves out; `[]` says
  the step did none.
- **What is listed.** The operations the model's own actions do at the effect boundary: not a
  constructor, and not an operation a handler's action does inside another. The first line is
  matched on its `ops` like every other (`init`'s `I::new` is not listed).
- **Engine.** At each non-tail bind of a listed operation the compiler adds `OpPush` (the
  handler action, its argument registers, the bound result) at the start of the continuation
  and `OpPop` at its end; every emitted state carries the records along its path
  (`Emitted::ops`). A run truncates the stack where it began. Both backends.
- **Gates (rev 2.6).** `spock trace` skips the binds whose sites name no step the line can
  be (RFD0008's gates). A bind whose continuation yields into an outer bind's continuation
  reaches sites compiled elsewhere, so it is never gated; before, an action that binds an
  operation-doing action and then changes the state matched no line naming it.
- **Matching.** Equal length, and per record the action, arguments and result component
  match the line's patterns by word, as arguments do. A miss whose action and arguments match
  reports `Why::Ops` with a few of the lists the spec's step does.
- **Rules enforced.** `hidden` may not list an action that does an operation (the log would
  not show it).
- **Fields (rev 2.16).** The compiler records, for `spock trace` only, the carrier field each
  recorded operation runs on (`OpCode::field`): `s.f`, `s.f[k]`, or a local an operation on
  `f` bound. A search compiles none of it. `on` on an operation of fields with and without
  keys needs the field named.
- **Ends of a log.** Lines end well by construction (failures are results). A driver's
  `DriverError::NotEnabled` on a first operation writes no line; any other `DriverError`
  ends the log (rev 9). That is the driver's and is unchanged here.

An operation on a per-key instance may say its key, `{"op": "append", "on": 1, "args":
[1]}`; a line without `on` says nothing of it, and `on` on an operation of a field with
one instance is an error. Not yet: a line's `state` may still name an interface field
(rev 9.1 says it should be compared on the other fields only); logs mapped by a `log` action
(RFD0008 slice 2) and multi-log checks don't read `ops`.

Tests: `spock_engine/tests/effects.rs`, module `traces` (6).

### Experimental abstract sends ([#385](https://github.com/vrai-lang/vrai/issues/385))

An adapter may observe one reply for a batch of entries. With
`--experimental-abstract-sends`, a single JSON trace can name the spec step
that sends an acknowledgement for each entry. For example, after init,
this record checks the third send of a three-entry flush.

```json
{"action":"State::flush","abstract_send":{"op":"net.send","count":3,"designated":2,"args":[{"to":7,"index":3}]}}
```

The adapter supplies the count and zero-based position. The checker requires
exactly that many operations on the step, all sends on the named field.
The engine compares the complete argument list at the designated position
with the observed message. The other sends occur in the spec and their
arguments are unobserved. The handler's return value and network delivery
are outside this comparison. The action, its arguments and any state
observations still have to match on the same transition.

This form requires a named action after the initial state and a direct,
non-keyed carrier field. Arguments are integers, booleans, atoms, characters,
strings or complete flat records of those values. Expansion is limited to
65,536 argument slots across a trace. The reader rejects ambiguous or
incomplete messages, a separate `ops` on the same step, mapped log lines
and a trace with no batch. In a mixed trace, every step after init with
`ops` or `abstract_send` must name an action other than the model's log
action. This prevents a stutter or mapping from skipping an operation
observation. The flag is incompatible with multi-log, depth
first, streaming, session and strict checks. Without it the standard reader
rejects `abstract_send`.

`just spock-abstract-sends` compares a small acknowledgement model with an
independent send sequence on both engine backends.

## 4. Case study: raft-rs `Storage` (rev 2.10)

Code: conformance-testbed branch `claude/project-thread-b12j1d` (5b9d494, 21f8d8c), off
`claude/project-thread-5m59dz` 712f134; spock at this branch (b057ef9). raft-rs is the
version the testbed's driver pins.

- **Spec.** `specs/raftrs/raftrs.spock` declares `interface Storage { new; save(term, vote,
  commit, log); load -> Saved }` with handler `Disk`, and `State.disk: Map<Node, Storage>`.
  Every input action saves at the node it writes; `restart` loads and rebuilds the node from
  what it loaded. A helper action would rename the step, so the save is inlined at each of
  the 39 sites. All 24 models load; state counts are unchanged (the disk is a function of the
  node fields it saves), and on `bounded` (6.75M states at the budget) and `wide_bounded`
  (5.83M) the check time differs by +0.5% and -6.5%, one run each.
- **Driver.** Each line's `ops` lists `load` (restart, read from `MemStorage` before the
  input) and `save` (read from `MemStorage` after the input's Readys), with `on` the node.
- **Clean.** 15 configurations x 35 walks x 200 steps, uniform: 525 walks, 105,000 operation
  lines, 0 rejected. Weighted (`--weight deliver=12 --weight propose=3 --weight tick=3`):
  519 walks, 103,800 lines, 0 rejected; 1 `wide_snap` walk ended in a driver error
  (`MemStorage` refused a Ready's snapshot as out of date), not a verdict.
- **Seeded faults.** 22 storage faults in the driver (`RAFTRS_FAULT`), 20 walks each:
  uniform 7 caught, weighted 11, together 12 of 22. Uniform walks never elect a leader (logs
  stay empty), so log and commit faults go unreached. Every catch is a state divergence or a
  refused input on the line after the fault, never an `ops` mismatch alone; the 10 misses
  (`append_drop_last`, `append_twice_stale`, `hs_old_commit`, `commit_*`, `compact_plus`,
  `restart_truncate`, `restart_commit_zero`, `snapshot_then_old`) are not yet triaged into
  unreached and masked by a later write in the same Ready loop.
- **Certificate.** `raftrs_commit.spock` is the committed log's terms (a step commits one or
  two entries). `cert3`: three nodes, restarts, terms <= 1 and logs <= 1 before a step, at
  most two messages in flight, no pre-vote, reads, transfers or conf changes, guarded in the
  step since certificates refuse constraints. spock checks `cert3` refines it: 770,206
  states, 9 s (4,034,040 with pre-vote). `cert3_small` (logs empty before a step): 16,002
  states, a 64 MB certificate, which `spockcert` passes in 24 s (load 13 s), or 17 s on 4
  chunks; the 4 seeded mutants fail. That needs `SeqOf` in the Lean evaluator (4b99ba5, PR 7's
  branch).
- **Scale (rev 2.11).** As JSON, `cert3`'s certificate ran out of 15 GB. As `.bin` it is 40 MB
  and passes Lean in 2.2 min on 4 chunks. With pre-vote on (4,034,040 states) it is 212 MB
  and passes in 9.4 min (§2, Binary certificates).

## Plan

1. (done) Effects, effect traces, `LCert` certificates with strong fairness, `certify_total`,
   CI on 17 corpus models with negatives. Rev 2.7: typed check, effect certificate, v3 and
   chunks.
2. (§4: clean, faults, a 16K-state Lean-checked certificate) raft-rs case study. The handler boundary is raft-rs's `Storage` (the implementation is the
   handler), with the Raft logic driven through `RawNode` at the action boundary; per-node
   `Net` instances need per-key handlers. A certificate for an effect model.
3. Scale beyond 10^5 states (above); version 3 and chunks are done.
4. (per-key instances and `on` done in rev 2.9) `state` compared without interface fields, `ops` in `log`-action
   and multi-log modes.
