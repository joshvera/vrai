# Spock surface scope ledger

**#248** Bounded scalar safety models translate with their requests intact for specific body grammars, including guarded literal choices.<br>
**#249** Selected actions preserve ordered successors and errors through typed translation. The corresponding IR and safety proofs still depend on demo graphs.<br>
**#273** One captured invocation has a checked IR safety proof. The source-level scalar demo is under review, and general CLI certification remains open.

Main [`0e5269a379bca406170ef5230fa67bd679b787e7`][main] · 264 models · 557 requests, including 151 temporal requests.

**Approximation.** The [stage ledger](approximation-ledger.tsv) uses the first column below as its key. [Reading the classifications](#reading-the-classifications) explains the comparison and the check.

**Reading the evidence.** **Proved** means a merged Lean theorem for every input satisfying the stated premises. **In progress** identifies a partial result, a demo or an open PR. **Open** links to the outstanding obligation. A successful run, a typed result conditional on translation success, or an IR-only theorem cannot establish a source guarantee.

* [#248][248] starts at [independent validity][valid] of a parsed graph. The scalar cases below require a single unit, one model, one record with a single `Int` field, at most 256 nodes and depth 16, an explicit spec selecting closed init and unary next, one constraint, one invariant and deadlock checking on. No additional requests are allowed. For [`FieldSequence`][fieldseq], other headers must satisfy `Guarded.Prior`. [Retention][retains] checks the selected bodies and names. The parser and exporter remain trusted.
* [Guarded choice][353] further requires `Initialization`, two `Comparison.Body` predicates, a receiver, a `Guards` prefix and 1–8 binder-free literal record arms. [Composition][362] restricts the prefix to `Requirements`. In particular, negating a comparison with a nonempty scoped operand can pass #353 and the builder while falling outside that composition theorem.
* [#249][249] requires correspondence through IR. “Typed” below stops at the typed action, including order, duplicates and the error flag. [`Body.preserves`][body] assumes a derivation and matching scalar layout. [Selected forests][355] require a valid graph, the fixed `S.n` receiver shape, classified companion bodies and an empty outer prefix. [Direct forest pairs][363] need the checker table and leaf facts. The [reset safety][reset] and [named IR replay][named] theorems quantify over demo families.
* [#273][273] follows a released invocation from bytes to verdict or real counterexample. [#357][357] checks a cover for one captured IR instance under external provenance, translation and execution assumptions. Open [#364][364] connects a scalar capture to `S::safe` for `q = 1` and rejects the cover for `q = 2`.

**Counting.** [The script](scope_counts.py) reads the [surface AST][ast] from the `spock_types` example `surface_ast_dump --inventory` and checks every model and request against the [pinned inventory][inventory]. Supply the exporter path as its sole argument from the repository root. Counts are **models** or **models / requests**. Multiple counts within a row follow the listed order. Rows overlap.

Syntax counts cover each model’s entry-file declarations, including shared or unused helpers, excluding imported bodies and configuration lists. They measure source presence. Settings follow model inheritance and spec selection. Rows marked `next` inspect the selected method directly. Helper calls match declared names syntactically. Absent features count as zero.

An action prefix or action-level `let` sits directly in the action body. Guard operators can occur anywhere in the condition. A literal arm constructs a record with one explicit integer literal field and no spread or type arguments. Every explicit choice in this corpus has at least one other kind of arm. The four single-`Int` models all share [fair_recovery.spock][recovery], whose `next` uses a match and method calls.

Property counts use effective requests, excluding synthetic refinement checks and external testbeds. Temporal operators count once per requested body, including nested occurrences without expanding calls. The first two outer-form rows partition the 151 requests. The next five break down the 22 binary formulas and 92 calls. Fairness settings and fairness used as a property are separate. [Typed temporal translation][temp] handles a subset on success. The [translation inventory][gaps] reports 110 translated and 41 refused. Neither number proves totality.

| Surface construct or property | [#248][248] translates, well-typed | [#249][249] meaning preserved | [#273][273] certified end to end | Corpus |
| --- | --- | --- | --- | ---: |
| **Model and state** · model declarations | [proved][353] scalar spec | [in progress][named] demo only | [in progress][364] scalar demo | 264 |
| Model extension | [open][248] | [open][249] | [open][273] | 50 |
| Explicit spec selection | [proved][353] one spec | [in progress][named] demo only | [in progress][364] demo | 48 |
| State record, one-field state | [proved][342] scalar only | [in progress][body] typed scalar | [in progress][364] demo | 257, 43 |
| Scalar state, exactly one field of type `Int` | [proved][353] guarded choice | [in progress][named] IR demo only | [in progress][364] demo | 4 |
| `init`, `next` settings | [proved][353] literal or local init | [in progress][358] unary entry | [in progress][364] demo | 257, 257 |
| Shorthand record fields | [open][248] | [open][249] | [open][273] | 101 |
| Record construction | [proved][342] explicit literal field only | [in progress][body] typed explicit field | [in progress][364] demo | 257 |
| Record update with spread | [open][248] | [open][249] | [open][273] | 212 |
| Field access, `self` | [proved][336] grouped receiver | [in progress][362] typed composition | [in progress][364] demo | 257, 257 |
| Derived fields | [open][248] | [open][249] | [open][273] | 0 |
| `impl`, top-level function | [proved][306] selected scalar entries | [in progress][358] entry binder | [open][273] | 257, 139 |
| Pure function, action declaration | [proved][353] four selected bodies | [in progress][358] restricted signatures | [in progress][364] demo | 256, 257 |
| Receiver action, receiver `next` | [proved][353] by value | [in progress][355] typed selected forest | [in progress][364] demo | 257, 257 |
| Borrowed receiver, spec-only function | [open][248] | [open][249] | [open][273] | 0, 0 |
| Ordinary parameters on functions, actions | [proved][349] one state parameter in predicates | [in progress][358] direct return method | [open][273] | 157, 176 |
| `use` path, alias, glob, selection list | [open][248] | [open][249] | [open][273] | 43, 1, 0, 0 |
| Import bindings for types, constants | [open][248] | [open][249] | [open][273] | 20, 23 |
| Constant declaration, model constant binding | [in progress][350] declaration order and [resolution][352] | [open][249] | [open][273] | 176, 175 |
| Type declaration | [proved][variant] nullary variants only | [open][249] | [open][273] | 237 |
| Type alias | [open][248] | [open][249] | [open][273] | 117 |
| Atom type, model atom assignment | [open][248] | [open][249] | [open][273] | 112, 112 |
| Variants, nullary constructors | [proved][variant] anchored tag equality | [in progress][match] demo only | [open][273] | 167, 166 |
| Positional, named constructor payloads | [open][248] | [open][249] | [open][273] | 28, 9 |
| Type parameters, bounds, explicit generic paths | [open][248] | [open][249] | [open][273] | 0, 0, 0 |
| Pure traits, laws | [open][248] | [open][249] | [open][273] | 0, 0 |
| Effect declarations, implementations, `any Trait` | [open][248] | [in progress][315] token ring only | [open][273] | 8, 8, 8 |
| Model type or handler binding | [open][248] | [in progress][315] Bag and Lossy only | [open][273] | 8 |
| Interface declarations and operations | [open][248] | [open][249] | [open][273] | 0 |
| **Actions** · statement prefix, prefix on `next` | [proved][fieldseq] `FieldSequence` ending in `self` | [in progress][358] arm inputs | [in progress][364] demo | 225, 13 |
| Prefix before `any`, on `next` alone | [proved][353] requires only, literal tail | [in progress][362] typed composition | [open][273] | 90, 6 |
| `require`, inside `next` | [proved][353] guarded choice | [in progress][362] typed composition | [open][273] | 241, 36 |
| Boolean literal as whole guard | [proved][353] grouped literal | [in progress][362] typed composition | [open][273] | 2 |
| Conjunction in guard | [proved][353] guard trees | [in progress][362] typed composition | [open][273] | 111 |
| Negation in guard | [proved][353] grouped or annotated formula | [in progress][362] typed grouped case | [open][273] | 100 |
| Nonempty block in guard, including scoped comparisons | [proved][353] supported guard trees | [in progress][362] typed scoped copies | [open][273] | 0 |
| Disjunction, implication in guard | [open][248] | [open][249] | [open][273] | 64, 27 |
| `require let` | [open][248] | [open][249] | [open][273] | 21 |
| Action-level `let`, on `next` alone | [proved][fieldseq] `FieldSequence` ending in `self` | [in progress][body] typed unannotated Int | [in progress][364] demo | 131, 8 |
| Plain, annotated `let` in any block | [proved][fieldseq] `FieldSequence` ending in `self` | [in progress][362] typed guard locals | [in progress][364] plain demo | 178, 7 |
| Same-block name rebinding | [proved][353] scoped copies | [in progress][362] typed nearest binding | [in progress][364] demo | 0 |
| `any`, explicit arm list | [proved][342] literal records | [in progress][355] typed selected forest | [open][273] | 252, 228 |
| All-literal `any`, any list with a literal arm | [proved][342] nonempty list of literal records | [in progress][362] typed composition | [open][273] | 0, 0 |
| `any` with a nonliteral arm | [in progress][363] demo graph translation | [in progress][363] typed forest pairs | [open][273] | 228 |
| `any` with binders, block body | [open][248] | [open][249] | [open][273] | 206, 204 |
| `one_of` action binding | [open][248] | [open][249] | [open][273] | 15 |
| Random selection | [open][248] | [open][249] | [open][273] | 5 |
| Action call by declared name | [in progress][358] local method translation | [in progress][358] explicit signature and checker facts | [open][273] | 221 |
| Pure helper or inline call by declared name | [open][248] | [open][249] | [open][273] | 184 |
| `enabled`, `steps_to` | [open][248] | [open][249] | [open][273] | 15, 10 |
| Holes | [open][248] | [open][249] | [open][273] | 0 |
| **Expressions** · paths | [proved][349] scoped paths only | [in progress][body] typed resolved locals | [in progress][364] demo | 264 |
| Boolean, integer type names | [proved][353] scalar fragment | [in progress][body] typed scalar | [open][273] | 249, 182 |
| Boolean, integer literals | [proved][353] guarded choice | [in progress][362] typed composition | [open][273] | 127, 205 |
| Bit-vector literal | [open][248] | [open][249] | [open][273] | 4 |
| Unary minus | [proved][349] signed literals | [in progress][body] typed signed literals | [open][273] | 20 |
| Addition, subtraction | [proved][336] grouped arithmetic | [in progress][body] typed checked arithmetic | [in progress][364] demo | 160, 143 |
| Multiplication, division, remainder | [open][248] | [open][249] | [open][273] | 37, 11, 26 |
| Bitwise xor, left shift, right shift | [open][248] | [open][249] | [open][273] | 0, 0, 0 |
| Equality, less than | [proved][353] guarded choice | [in progress][362] typed composition | [open][273] | 248, 109 |
| Inequality, ≤, >, ≥ | [open][248] | [open][249] | [open][273] | 142, 111, 86, 104 |
| Negation, conjunction | [proved][353] grouped formulas | [in progress][362] typed composition | [open][273] | 167, 215 |
| Disjunction, implication | [open][248] | [open][249] | [open][273] | 151, 152 |
| Block expression | [proved][336] grouped operands | [in progress][body] typed scoped body | [open][273] | 175 |
| Call, method call | [in progress][358] receiver helper | [in progress][358] nonrecursive scalar method | [open][273] | 226, 246 |
| Named arguments | [open][248] | [open][249] | [open][273] | 0 |
| Closure | [open][248] | [open][249] | [open][273] | 80 |
| `if`, without `else` | [open][248] | [open][249] | [open][273] | 150, 0 |
| `match` | [in progress][capture] captured-field demo | [in progress][match] two demo controls | [open][273] | 73 |
| Path patterns | [proved][fieldseq] local names | [in progress][body] typed scalar bindings | [in progress][364] demo | 246 |
| Wildcard pattern | [in progress][361] binder capture fix | [open][249] | [open][273] | 10 |
| Integer, Boolean, bit-vector patterns | [open][248] | [open][249] | [open][273] | 4, 0, 0 |
| Positional, named, tuple, alternative patterns | [open][248] | [open][249] | [open][273] | 36, 10, 29, 9 |
| Tuples, component projection | [open][248] | [open][249] | [open][273] | 49, 15 |
| `Option` type | [open][248] | [open][249] | [open][273] | 48 |
| Sets, literal, comprehension | [open][248] | [open][249] | [open][273] | 180, 158, 137 |
| Maps, literal, comprehension | [open][248] | [open][249] | [open][273] | 166, 2, 150 |
| Sequences, literal, comprehension | [open][248] | [open][249] | [open][273] | 78, 78, 1 |
| Filtered comprehension | [open][248] | [open][249] | [open][273] | 62 |
| Indexing, concatenation | [open][248] | [open][249] | [open][273] | 179, 27 |
| Membership, union, intersection | [open][248] | [open][249] | [open][273] | 100, 95, 27 |
| Exclusive, inclusive ranges | [open][248] | [open][249] | [open][273] | 66, 124 |
| Quantifiers, `all`, `exists`, `choose`, `sum` | [open][248] | [open][249] | [open][273] | 168, 158, 87, 43, 9 |
| Type, membership binder domains | [open][248] | [open][249] | [open][273] | 188, 154 |
| **Settings and properties** · assumptions | [open][248] | [open][249] | [open][273] | 96 |
| State constraints | [proved][349] one comparison predicate | [in progress][reset] demo only | [in progress][364] demo | 33 |
| Step constraints | [open][248] | [open][249] | [open][273] | 1 |
| Deadlock setting | [proved][353] enabled only | [in progress][dead] demo only | [open][273] | 95 |
| Terminal predicate | [open][248] | [open][249] | [open][273] | 19 |
| Symmetry, view | [open][248] | [open][249] | [open][273] | 16, 0 |
| Inputs, environment | [open][248] | [open][249] | [open][273] | 0, 0 |
| Inductive settings, rankings | [open][248] | [open][249] | [open][273] | 10, 4 |
| Hidden, log settings | [open][248] | [open][249] | [open][273] | 2, 1 |
| Expected outcome | [open][248] | [open][249] | [open][273] | 36 |
| Safety requests | [proved][353] one invariant only | [in progress][named] demo only | [in progress][357] captured IR only | 185 / 369 |
| Invariants | [proved][349] one comparison predicate | [in progress][named] demo only | [in progress][364] named demo | 166 / 327 |
| Step properties | [open][248] | [open][249] | [open][273] | 28 / 42 |
| Refinements | [open][248] | [in progress][315] token ring only | [open][273] | 33 / 37 |
| Fairness assumptions | [open][248] | [open][249] | [open][273] | 100 |
| Weak, strong fairness in settings | [open][248] | [open][249] | [open][273] | 97, 12 |
| **Temporal requests** · all | [open][248] | [open][249] | [open][273] | 106 / 151 |
| Requests under declared fairness | [open][248] | [open][249] | [open][273] | 77 / 113 |
| Outer call, quantifier, binary connective | [open][248] | [open][249] | [open][273] | 76 / 92, 19 / 29, 16 / 22 |
| Outer closure, fairness list, `within` | [open][248] | [open][249] | [open][273] | 1 / 1, 1 / 1, 6 / 6 |
| Outer conjunction, implication | [open][248] | [open][249] | [open][273] | 4 / 4, 12 / 18 |
| Outer `always`, `eventually`, `leads_to` | [open][248] | [open][249] | [open][273] | 25 / 29, 30 / 33, 12 / 15 |
| Outer `possibly`, `possibly_fair`, `potentially_always` | [open][248] | [open][249] | [open][273] | 2 / 2, 1 / 1, 1 / 1 |
| Outer `always_branch`, `inevitably` | [open][248] | [open][249] | [open][273] | 1 / 1, 2 / 2 |
| Outer `almost_surely`, `positively_all`, `positively_exists` | [open][248] | [open][249] | [open][273] | 4 / 4, 3 / 3, 1 / 1 |
| `always` | [open][248] | [open][249] | [open][273] | 38 / 49 |
| `eventually` | [open][248] | [open][249] | [open][273] | 58 / 74 |
| `leads_to` | [open][248] | [open][249] | [open][273] | 25 / 37 |
| `within` (all source bodies, then requested) | [open][248] | [open][249] | [open][273] | 13, 6 / 6 |
| Bounded `leads_to`, `possibly`, `possibly_fair`, binary formula | [open][248] | [open][249] | [open][273] | 2 / 2, 2 / 2, 1 / 1, 1 / 1 |
| `enabled`, `steps_to` in requests | [open][248] | [open][249] | [open][273] | 4 / 4, 0 / 0 |
| Weak, strong fairness as properties | [open][248] | [open][249] | [open][273] | 1 / 1, 0 / 0 |
| `all`, `exists` in requests | [open][248] | [open][249] | [open][273] | 28 / 41, 8 / 8 |
| Negation, conjunction in requests | [open][248] | [open][249] | [open][273] | 11 / 12, 13 / 14 |
| Disjunction, implication in requests | [open][248] | [open][249] | [open][273] | 7 / 8, 30 / 44 |
| Closures, qualified temporal helper calls | [open][248] | [open][249] | [open][273] | 53 / 79, 5 / 5 |
| `once` | [open][248] | [open][249] | [open][273] | 5 / 5 |
| `historically` | [open][248] | [open][249] | [open][273] | 2 / 2 |
| `previously`, `weak_previously` | [open][248] | [open][249] | [open][273] | 0 / 0, 0 / 0 |
| `prev_distinct` | [open][248] | [open][249] | [open][273] | 3 / 3 |
| `since` | [open][248] | [open][249] | [open][273] | 2 / 2 |
| `possibly` | [open][248] | [open][249] | [open][273] | 6 / 8 |
| `possibly_fair` | [open][248] | [open][249] | [open][273] | 2 / 2 |
| `possibly_next` | [open][248] | [open][249] | [open][273] | 1 / 1 |
| `always_branch` | [open][248] | [open][249] | [open][273] | 1 / 1 |
| `inevitably` | [open][248] | [open][249] | [open][273] | 2 / 2 |
| `potentially_always` | [open][248] | [open][249] | [open][273] | 1 / 1 |
| `almost_surely` | [open][248] | [open][249] | [open][273] | 4 / 4 |
| `positively_all` | [open][248] | [open][249] | [open][273] | 3 / 3 |
| `positively_exists` | [open][248] | [open][249] | [open][273] | 1 / 1 |

## Reading the classifications

The categories adapt [Code Proof's translation ledger](https://github.com/facebookresearch/code-proof/blob/main/skills/code-proof/breeze/references/translation.md). Each label applies only to the observation and domain in its justification. For example, retaining the name and body of a request says nothing about the result of running it. Read the proof status above separately.

* `source` compares independent Lean readings with Spock on corresponding inputs. A declaration or admission entry compares the two front ends before execution. Value and action entries use the cited evaluator, including the [interval](../../formal/Pipeline/Pipeline/Surface/Tr/Domains/Choice.lean), [collection](../../formal/Pipeline/Pipeline/Surface/Tr/Collections/Image.lean) and [byte contract](../../formal/Surface/Surface/Check/Contracts.lean) cases. Settings and temporal operators compare the same states, paths or finite supports with total atoms unless the entry discusses errors.
* `typed` compares translation with the source operation or requested obligations. Local operators take corresponding operands. A row about binding, dispatch or layout compares only that operation.
* `ir` compares Lean's `Pipeline.IR` lowering with the typed model, expression or action. Assume canonical inputs, related frames, checked 64-bit integer arithmetic and sufficient fuel, slots and collection capacity. A successful action lowering can coexist with a refused whole model. [Successful enumeration](../../formal/Pipeline/Pipeline/IR/SimA.lean) establishes successor membership in both directions. Order, multiplicity and fault behavior need separate evidence. Entries identify export fixtures explicitly.

The first side of each comparison is **exact** if it preserves the stated observation, **over-approximate** if it admits extra possibilities and **under-approximate** if it retains only a subset. Request lists count obligations. Fairness conditions determine admissible paths. **Unknown** includes unsupported forms and gaps such as a success-only implication when errors matter. A translation refusal alone gives no inclusion result.

For example, [`trFull`](../../formal/Pipeline/Pipeline/Surface/Tr/Full.lean) can succeed with a requested past operator in `propErrs`. The resulting `props` list then undercounts obligations. Similarly, [model-only lowering](../../formal/Pipeline/Pipeline/IR/Model.lean) takes the model component of [`Meaning`](../../formal/Pipeline/Pipeline/Surface/Meaning.lean) and embeds no temporal requests. [Dedicated checks](../../formal/Pipeline/Pipeline/IR/Live.lean) receive predicates separately. These counts say nothing about the truth of an omitted formula.

**Divergent** flags a concrete difference in meaning. Set `self.n` to the largest signed 64-bit integer. In `require true; any { S { n: self.n + 1 }, S { n: 0 } }` both evaluators enter the choice. The first arm overflows. Lean's raw fold records the later candidate and a failure flag. [Expansion](../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/Source.lean) prevents exploring a failed result. [Serial Spock search](../../spock/crates/spock_engine/src/search.rs) stops at the first error. A single binder exposes the same difference when returning `self.n - i` for `i` from −1 through 0.

For source interval comparisons, check the element count as well as the endpoints. [Spock's range iterator](../../spock/crates/spock_engine/src/vm.rs) can stream values when both endpoints fit Spock's small integer representation. For `36028797018963968..=36028797035741184` it must first build a set of 16,777,217 elements. That exceeds [MAX_ELEMENTS](../../spock/crates/spock_engine/src/rt.rs) by one, so Spock fails before the first binding. Lean's [universal fold](../../formal/Pipeline/Pipeline/Surface/Tr/Domains/Universal.lean) gives false for a constant false body.

The second pass covers the 66 rows with a **proved** or **in progress** cell or any model or request count of at least 100. Two source comparisons remain unknown there. The scalar evaluator lacks a pure helper call rule, and no single source verdict covers every temporal request family. An exact entry for one fragment of a grouped row does not extend to its other forms or to every model counted.

Run `just approximation-ledger` for counts by stage and negative controls. Gate runs the [checker](check_approximation.py) through [Python test discovery](../../ci/test_approximation_ledger.py). Every construct needs all three stages, a justification and one or more space-separated repository `file:line` citations per stage. If any proof column says **proved**, explain each divergence in the TSV's `note` field. The checker verifies locations. Reviewers check that the cited code still supports the classification.

[248]: https://github.com/joshvera/vrai/issues/248
[249]: https://github.com/joshvera/vrai/issues/249
[273]: https://github.com/joshvera/vrai/issues/273
[306]: https://github.com/joshvera/vrai/pull/306
[315]: https://github.com/joshvera/vrai/pull/315
[336]: https://github.com/joshvera/vrai/pull/336
[342]: https://github.com/joshvera/vrai/pull/342
[349]: https://github.com/joshvera/vrai/pull/349
[350]: https://github.com/joshvera/vrai/pull/350
[352]: https://github.com/joshvera/vrai/pull/352
[353]: https://github.com/joshvera/vrai/pull/353
[355]: https://github.com/joshvera/vrai/pull/355
[357]: https://github.com/joshvera/vrai/pull/357
[358]: https://github.com/joshvera/vrai/pull/358
[361]: https://github.com/joshvera/vrai/pull/361
[362]: https://github.com/joshvera/vrai/pull/362
[363]: https://github.com/joshvera/vrai/pull/363
[364]: https://github.com/joshvera/vrai/pull/364
[main]: https://github.com/joshvera/vrai/tree/0e5269a379bca406170ef5230fa67bd679b787e7
[ast]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/spock/crates/spock_syntax/src/ast.rs#L54
[recovery]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/spock/specs/fair_recovery.spock#L3
[inventory]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/research/translation-gaps/inventory.jsonl
[gaps]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/research/translation-gaps/README.md
[valid]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/formal/Pipeline/Pipeline/Surface/Tr/Fragment.lean#L351
[retains]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/formal/Pipeline/Pipeline/Surface/Tr/FragmentComplete.lean#L40
[fieldseq]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/formal/Pipeline/Pipeline/Surface/Tr/FragmentGuardSequence.lean#L6194
[variant]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/formal/Pipeline/Pipeline/Surface/Tr/FragmentComplete.lean#L1020
[capture]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/formal/Pipeline/Pipeline/Surface/Tr/FragmentComplete.lean#L161
[body]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/formal/Pipeline/Pipeline/Surface/Tr/Preservation/Actions.lean#L115
[named]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/formal/Pipeline/Pipeline/Surface/Tr/Preservation/ScalarIRNamed.lean#L35
[match]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/formal/Pipeline/Pipeline/Surface/Tr/Preservation/Match.lean#L108
[reset]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/formal/Pipeline/Pipeline/Surface/Tr/Preservation/DirectSafety.lean#L177
[dead]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/formal/Pipeline/Pipeline/Surface/Tr/Preservation/Deadlock.lean#L100
[temp]: https://github.com/joshvera/vrai/blob/0e5269a379bca406170ef5230fa67bd679b787e7/formal/Pipeline/Pipeline/Surface/Tr/Props.lean#L44
