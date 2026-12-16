# Spock surface scope ledger

**#248** Every corpus model uses at least one open construct. Whole-model proofs still cover bounded scalar fragments.<br>
**#249** Typed proofs now cover integer intervals, record layouts, guarded action calls and selected collections. IR and safety results still depend on demo graphs.<br>
**#273** The scalar demo connects a captured invocation to source safety. General CLI certification remains open.

Main [`d909990f53b1ad0fcf7a87b7fc77614779a230fb`][main] · 264 models · 557 requests, including 151 temporal requests.

**Whole models.** At both [the original snapshot][baseline] and this one, **0/264** models use only proved #248 constructs, and **0/264** use only proved or in-progress constructs. The original **4/264** counts models with exactly one `Int` state field. All four share [fair_recovery.spock][recovery], where `next` uses `match` and method calls and `repaired` uses disjunction. Disjunction alone excludes all four even under the relaxed test.

**Largest #248 blockers.** Method calls occur in **246** models, nonliteral `any` arms in **228**, ordinary calls in **226**, calls matching declared action names in **221**, and record updates with spread in **212**. These are individual construct counts from rows without a #248 proof. They overlap, including when a declared action is called as a method. Removing one blocker need not admit any whole model.

**Method.** Definitions and usage counts are unchanged. Twelve of 134 rows moved from open to in progress for #248. There are now 38 proved rows under stated premises, 18 in progress and 78 open, counting the first status in each cell. The new whole-model test joins each model’s features to the #248 column below. It first grants every proved row its full count, even where the proof has narrower premises. The relaxed test grants every in-progress row the same treatment. Every model still hits an open row. Any future survivors would need individual premise checks before counting as fully in scope.

**Approximation.** The [stage ledger](approximation-ledger.tsv) uses the first column below as its key. [Reading the classifications](#reading-the-classifications) explains the comparison and the check.

**Reading the evidence.** **Proved** means a merged Lean theorem for every input satisfying the stated premises. **In progress** identifies a partial result, a demo or an open PR. **Open** links to the outstanding obligation. A successful run, a typed result conditional on translation success, or an IR-only theorem cannot establish a source guarantee.

* [#248][248] starts at [independent validity][valid] of a parsed graph. The scalar cases below require a single unit, one model, one record with a single `Int` field, at most 256 nodes and depth 16, an explicit spec selecting closed init and unary next, one constraint, one invariant and deadlock checking on. No additional requests are allowed. For [`FieldSequence`][fieldseq], other headers must satisfy `Guarded.Prior`. [Retention][retains] checks the selected bodies and names. The parser and exporter remain trusted.
* [Guarded choice][353] further requires `Initialization`, two `Comparison.Body` predicates, a receiver, a `Guards` prefix and 1–8 binder-free literal record arms. [Composition][362] restricts the prefix to `Requirements`. In particular, negating a comparison with a nonempty scoped operand can pass #353 and the builder while falling outside that composition theorem.
* [#249][249] requires correspondence through IR. “Typed” below stops at the typed evaluator, including order, duplicates and the error flag for actions. [`Body.preserves`][body] assumes a derivation and matching scalar layout. [Selected forests][355] require a valid graph, the fixed `S.n` receiver shape, classified companion bodies and an empty outer prefix. [Direct forest pairs][363] need the checker table and leaf facts. The [reset safety][reset] and [named IR replay][named] theorems quantify over demo families.
* [#361][361] preserves completed translations as fuel increases. It does not prove initial success. [#371][371] composes guarded choices of resolved, nonrecursive actions on `S.n`. Receiver methods require a successful body derivation and free actions return a parameter in a record. Pure calls remain open.
* [#366][366] covers one named binder over checked integer literal endpoints, including empty ranges and shadowing. Choice needs a scalar `Body`, and `all` needs a statement-free `Guard`. [#372][372] uses the same interval for integer set images with optional filters and unfiltered maps keyed by the binder. It also handles sequence literals of integer expressions, membership in those sets, and checked map and sequence indexing.
* [#369][369] requires distinct integer fields within layout depth, a nonopaque declaration, checker facts and agreement on successful field expressions and locals. The schema route allows at most eight fields. Spread uses a local source rule for `..self`. These local results still need a path from independent graph validity for #248 and through IR for #249.
* [#273][273] follows a released invocation from bytes to verdict or real counterexample. [#357][357] checks a cover for one captured IR instance under external provenance, translation and execution assumptions. [#364][364] connects a scalar capture to `S::safe` for `q = 1` and rejects the cover for `q = 2`.

[Spec freeze][373] and its [base-commit checks][376], the [approximation ledger][374] and the [Lean 4.37 port][370] change verification or evidence without expanding the proved source language.

**Counting.** [The script](scope_counts.py) reads the [surface AST][ast] from the `spock_types` example `surface_ast_dump --inventory` and checks every model and request against the [pinned inventory][inventory]. Run `just scope-counts PATH_TO_surface_ast_dump` from the repository root. Counts are **models** or **models / requests**. Multiple counts within a row follow the listed order. Rows overlap.

Syntax counts cover each model’s entry-file declarations, including shared or unused helpers, excluding imported bodies and configuration lists. They measure source presence. Settings follow model inheritance and spec selection. Rows marked `next` inspect the selected method directly. Helper calls match declared names syntactically. Absent features count as zero.

An action prefix or action-level `let` sits directly in the action body. Guard operators can occur anywhere in the condition. A literal arm constructs a record with one explicit integer literal field and no spread or type arguments. Every explicit choice in this corpus has at least one other kind of arm. Ordinary calls and method calls use the distinct `Call` and `Method` AST forms.

Property counts use effective requests, excluding synthetic refinement checks and external testbeds. Temporal operators count once per requested body, including nested occurrences without expanding calls. The first two outer-form rows partition the 151 requests. The next five break down the 22 binary formulas and 92 calls. Fairness settings and fairness used as a property are separate. [Typed temporal translation][temp] handles a subset on success. The [translation inventory][gaps] reports 110 translated and 41 refused. Neither number proves totality.

| Surface construct or property | [#248][248] translates, well-typed | [#249][249] meaning preserved | [#273][273] certified end to end | Corpus |
| --- | --- | --- | --- | ---: |
| **Model and state** · model declarations | [proved][353] scalar spec | [in progress][named] demo only | [in progress][364] scalar demo | 264 |
| Model extension | [open][248] | [open][249] | [open][273] | 50 |
| Explicit spec selection | [proved][353] one spec | [in progress][named] demo only | [in progress][364] demo | 48 |
| State record, one-field state | [proved][342] scalar only, [in progress][369] integer layouts | [in progress][369] typed integer layouts | [in progress][364] demo | 257, 43 |
| Scalar state, exactly one field of type `Int` | [proved][353] guarded choice | [in progress][named] IR demo only | [in progress][364] demo | 4 |
| `init`, `next` settings | [proved][353] literal or local init | [in progress][358] unary entry | [in progress][364] demo | 257, 257 |
| Shorthand record fields | [in progress][369] local lookup | [in progress][369] typed local values | [open][273] | 101 |
| Record construction | [proved][342] explicit literal field only, [in progress][369] integer tuples | [in progress][369] typed declaration order | [in progress][364] demo | 257 |
| Record update with spread | [in progress][369] `..self` | [in progress][369] typed overrides and omitted fields | [open][273] | 212 |
| Field access, `self` | [proved][336] grouped receiver, [in progress][369] integer tuples | [in progress][369] typed projection | [in progress][364] demo | 257, 257 |
| Derived fields | [open][248] | [open][249] | [open][273] | 0 |
| `impl`, top-level function | [proved][306] selected scalar entries | [in progress][358] entry binder | [open][273] | 257, 139 |
| Pure function, action declaration | [proved][353] four selected bodies | [in progress][358] restricted signatures | [in progress][364] demo | 256, 257 |
| Receiver action, receiver `next` | [proved][353] by value | [in progress][355] selected forest and [guarded calls][371] | [in progress][364] demo | 257, 257 |
| Borrowed receiver, spec-only function | [open][248] | [open][249] | [open][273] | 0, 0 |
| Ordinary parameters on functions, actions | [proved][349] one state parameter in predicates | [in progress][371] scalar action arguments | [open][273] | 157, 176 |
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
| **Actions** · statement prefix, prefix on `next` | [proved][fieldseq] `FieldSequence` ending in `self` | [in progress][361] stable `Body` budgets, [guarded calls][371] | [in progress][364] demo | 225, 13 |
| Prefix before `any`, on `next` alone | [proved][353] requires only, literal tail | [in progress][362] typed composition and [call forests][371] | [open][273] | 90, 6 |
| `require`, inside `next` | [proved][353] guarded choice | [in progress][371] typed guard before calls | [open][273] | 241, 36 |
| Boolean literal as whole guard | [proved][353] grouped literal | [in progress][362] typed composition | [open][273] | 2 |
| Conjunction in guard | [proved][353] guard trees | [in progress][362] typed composition | [open][273] | 111 |
| Negation in guard | [proved][353] grouped or annotated formula | [in progress][362] typed grouped case | [open][273] | 100 |
| Nonempty block in guard, including scoped comparisons | [proved][353] supported guard trees | [in progress][362] typed scoped copies | [open][273] | 0 |
| Disjunction, implication in guard | [open][248] | [open][249] | [open][273] | 64, 27 |
| `require let` | [open][248] | [open][249] | [open][273] | 21 |
| Action-level `let`, on `next` alone | [proved][fieldseq] `FieldSequence` ending in `self` | [in progress][body] typed unannotated Int | [in progress][364] demo | 131, 8 |
| Plain, annotated `let` in any block | [proved][fieldseq] `FieldSequence` ending in `self` | [in progress][362] typed guard locals | [in progress][364] plain demo | 178, 7 |
| Same-block name rebinding | [proved][353] scoped copies | [in progress][362] typed nearest binding | [in progress][364] demo | 0 |
| `any`, explicit arm list | [proved][342] literal records | [in progress][355] typed selected forest and [nested calls][371] | [open][273] | 252, 228 |
| All-literal `any`, any list with a literal arm | [proved][342] nonempty list of literal records | [in progress][362] typed composition | [open][273] | 0, 0 |
| `any` with a nonliteral arm | [in progress][371] resolved action leaves | [in progress][371] typed ordered call forests | [open][273] | 228 |
| `any` with binders, block body | [in progress][366] one integer interval | [in progress][366] typed ordered choice and errors | [open][273] | 206, 204 |
| `one_of` action binding | [open][248] | [open][249] | [open][273] | 15 |
| Random selection | [open][248] | [open][249] | [open][273] | 5 |
| Action call by declared name | [in progress][371] resolved scalar actions | [in progress][371] typed method or free action | [open][273] | 221 |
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
| Call, method call | [in progress][371] action calls only | [in progress][371] nonrecursive scalar actions | [open][273] | 226, 246 |
| Named arguments | [open][248] | [open][249] | [open][273] | 0 |
| Closure | [open][248] | [open][249] | [open][273] | 80 |
| `if`, without `else` | [open][248] | [open][249] | [open][273] | 150, 0 |
| `match` | [in progress][capture] captured-field demo | [in progress][match] two demo controls | [open][273] | 73 |
| Path patterns | [proved][fieldseq] local names | [in progress][body] typed scalar bindings | [in progress][364] demo | 246 |
| Wildcard pattern | [in progress][361] stable naming only | [open][249] | [open][273] | 10 |
| Integer, Boolean, bit-vector patterns | [open][248] | [open][249] | [open][273] | 4, 0, 0 |
| Positional, named, tuple, alternative patterns | [open][248] | [open][249] | [open][273] | 36, 10, 29, 9 |
| Tuples, component projection | [open][248] | [open][249] | [open][273] | 49, 15 |
| `Option` type | [open][248] | [open][249] | [open][273] | 48 |
| Sets, literal, comprehension | [in progress][372] interval comprehensions | [in progress][372] typed image and deduplication | [open][273] | 180, 158, 137 |
| Maps, literal, comprehension | [in progress][372] interval comprehensions | [in progress][372] typed binder keys and lookup | [open][273] | 166, 2, 150 |
| Sequences, literal, comprehension | [in progress][372] integer sequence literals | [in progress][372] typed order and duplicates | [open][273] | 78, 78, 1 |
| Filtered comprehension | [in progress][372] set filter | [in progress][372] typed guarded image | [open][273] | 62 |
| Indexing, concatenation | [in progress][372] indexing only | [in progress][372] typed map and sequence bounds | [open][273] | 179, 27 |
| Membership, union, intersection | [in progress][372] membership only | [in progress][372] typed set membership | [open][273] | 100, 95, 27 |
| Exclusive, inclusive ranges | [in progress][366] literal endpoints | [in progress][366] typed ascending enumeration | [open][273] | 66, 124 |
| Quantifiers, `all`, `exists`, `choose`, `sum` | [in progress][366] interval `all` only | [in progress][366] typed short-circuit and errors | [open][273] | 168, 158, 87, 43, 9 |
| Type, membership binder domains | [in progress][366] interval membership only | [in progress][366] typed lexical extension | [open][273] | 188, 154 |
| **Settings and properties** · assumptions | [open][248] | [open][249] | [open][273] | 96 |
| State constraints | [proved][349] one comparison predicate | [in progress][reset] demo only | [in progress][364] demo | 33 |
| Step constraints | [open][248] | [open][249] | [open][273] | 1 |
| Deadlock setting | [proved][353] enabled only | [in progress][dead] demo only | [in progress][364] scalar demo | 95 |
| Terminal predicate | [open][248] | [open][249] | [open][273] | 19 |
| Symmetry, view | [open][248] | [open][249] | [open][273] | 16, 0 |
| Inputs, environment | [open][248] | [open][249] | [open][273] | 0, 0 |
| Inductive settings, rankings | [open][248] | [open][249] | [open][273] | 10, 4 |
| Hidden, log settings | [open][248] | [open][249] | [open][273] | 2, 1 |
| Expected outcome | [open][248] | [open][249] | [open][273] | 36 |
| Safety requests | [proved][353] one invariant only | [in progress][named] demo only | [in progress][364] named scalar demo | 185 / 369 |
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

The second pass covers the 68 rows with a **proved** or **in progress** cell or any model or request count of at least 100. Two source comparisons remain unknown there. The scalar evaluator lacks a pure helper call rule, and no single source verdict covers every temporal request family. An exact entry for one fragment of a grouped row does not extend to its other forms or to every model counted.

Run `just approximation-ledger` for counts by stage and negative controls. Gate runs the [checker](check_approximation.py) through [Python test discovery](../../ci/test_approximation_ledger.py). Every construct needs all three stages, a justification and one or more space-separated repository `file:line` citations per stage. If any proof column says **proved**, explain each divergence in the TSV's `note` field. The checker verifies locations. Reviewers check that the cited code still supports the classification.

[248]: https://github.com/vrai-lang/vrai/issues/248
[249]: https://github.com/vrai-lang/vrai/issues/249
[273]: https://github.com/vrai-lang/vrai/issues/273
[306]: https://github.com/vrai-lang/vrai/pull/306
[315]: https://github.com/vrai-lang/vrai/pull/315
[336]: https://github.com/vrai-lang/vrai/pull/336
[342]: https://github.com/vrai-lang/vrai/pull/342
[349]: https://github.com/vrai-lang/vrai/pull/349
[350]: https://github.com/vrai-lang/vrai/pull/350
[352]: https://github.com/vrai-lang/vrai/pull/352
[353]: https://github.com/vrai-lang/vrai/pull/353
[355]: https://github.com/vrai-lang/vrai/pull/355
[357]: https://github.com/vrai-lang/vrai/pull/357
[358]: https://github.com/vrai-lang/vrai/pull/358
[361]: https://github.com/vrai-lang/vrai/pull/361
[362]: https://github.com/vrai-lang/vrai/pull/362
[363]: https://github.com/vrai-lang/vrai/pull/363
[364]: https://github.com/vrai-lang/vrai/pull/364
[366]: https://github.com/vrai-lang/vrai/pull/366
[369]: https://github.com/vrai-lang/vrai/pull/369
[370]: https://github.com/vrai-lang/vrai/pull/370
[371]: https://github.com/vrai-lang/vrai/pull/371
[372]: https://github.com/vrai-lang/vrai/pull/372
[373]: https://github.com/vrai-lang/vrai/pull/373
[374]: https://github.com/vrai-lang/vrai/pull/374
[376]: https://github.com/vrai-lang/vrai/pull/376
[baseline]: https://github.com/vrai-lang/vrai/blob/e81f78ad3d3eb14ab7e67a8b8da0728706219a26/docs/research/scope-ledger.md
[main]: https://github.com/vrai-lang/vrai/tree/d909990f53b1ad0fcf7a87b7fc77614779a230fb
[ast]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/spock/crates/spock_syntax/src/ast.rs#L54
[recovery]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/spock/specs/fair_recovery.spock#L3
[inventory]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/research/translation-gaps/inventory.jsonl
[gaps]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/research/translation-gaps/README.md
[valid]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/formal/Pipeline/Pipeline/Surface/Tr/Fragment.lean#L351
[retains]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/formal/Pipeline/Pipeline/Surface/Tr/FragmentComplete.lean#L40
[fieldseq]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/formal/Pipeline/Pipeline/Surface/Tr/FragmentGuardSequence.lean#L6194
[variant]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/formal/Pipeline/Pipeline/Surface/Tr/FragmentComplete.lean#L1020
[capture]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/formal/Pipeline/Pipeline/Surface/Tr/FragmentComplete.lean#L161
[body]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/formal/Pipeline/Pipeline/Surface/Tr/Preservation/Actions.lean#L115
[named]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/formal/Pipeline/Pipeline/Surface/Tr/Preservation/ScalarIRNamed.lean#L35
[match]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/formal/Pipeline/Pipeline/Surface/Tr/Preservation/Match.lean#L108
[reset]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/formal/Pipeline/Pipeline/Surface/Tr/Preservation/DirectSafety.lean#L177
[dead]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/formal/Pipeline/Pipeline/Surface/Tr/Preservation/Deadlock.lean#L100
[temp]: https://github.com/vrai-lang/vrai/blob/d909990f53b1ad0fcf7a87b7fc77614779a230fb/formal/Pipeline/Pipeline/Surface/Tr/Props.lean#L44
