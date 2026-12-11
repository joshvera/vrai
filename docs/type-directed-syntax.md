# Resolve meaning by expected type, not by new keywords

Status: rule adopted for vrai's `.spock` surface (Dec 2026). First application implemented:
unsuffixed integer literals take a fixed-width type from where they stand.

## Purpose and scope

The `.spock` checker already knows, at almost every expression, the type its position
expects: a field's, a parameter's, a result's, a `let` annotation's, the other operand's
(`lower.rs` threads this as `want`; F0019's Lean checker mirrors it as `want`). This note
states one design rule for the surface language that follows from that, lists the places it
applies today, and records which were changed. It covers the parser (`spock_syntax`), the
checker and lowering (`spock_types`), and the Lean surface checker (`formal/Surface`).

The rule comes from the type-specific languages work of Omar et al. (Wyvern TSLs, ECOOP
2014), whose central move is to let the expected type pick a literal's meaning instead of
growing the grammar. `.spock` already did this for `{}`; the rule makes it the default.

## The rule

1. **When a form's meaning depends on what type it produces, let the expected type pick
   the meaning.** Do not add a keyword, a sigil or a suffix that only restates a type the
   checker already knows.
2. **The resolved form lowers to exactly the IR of the explicit form.** `x: 254` in a `u8`
   field and `x: 254u8` give the same `spock_ir::Program`. A test lowers both and compares
   the IR without spans, so the engine, its speed and every certificate see nothing new.
3. **Resolution picks a meaning; it never inserts a conversion or a check that can fail at
   run time.** A literal that doesn't fit the expected type is a compile-time error, as
   `256u8` is. Value conversions (`.to_u8()`, `.to_int()`) stay explicit.
4. **With no expected type, keep today's default** (`Int` for a literal, an error for `{}`
   and `[]`), and keep the explicit form (`5u8`, `Pc::Read`) for those places.
5. **The Lean surface checker is updated in the same change**, so F0019's D0 (Lean accepts
   what `lower.rs` accepts) and D0.5 (same type at every span) keep holding.
6. **A construct that needs new syntax because it binds names or opens a scope** (`sum x in
   s { .. }`, `random x in s { .. }`, `within(k) { .. }`) is introduced by a contextual
   word at the start of the construct, never by a reserved keyword, so existing names keep
   working. New declaration kinds at item level (`trait`, and `effect` if the soft rename
   lands) have no expected type to dispatch on, so an item-start word is the right tool
   there too, and it should be contextual as well.

## Survey of the surface

"Today" is vrai `main` at 1a517c2.

| Form | Today | By expected type | Verdict |
|---|---|---|---|
| `{}` empty set or empty map | resolved by expected type | yes | Already follows the rule; the precedent. |
| `[]`, `None` | need an expected type or a sibling branch | yes | Already follows the rule. |
| Bare constructor `Read` vs `Pc::Read` | bare when the expected type says which | yes | Already follows the rule. |
| Generic constructor `Just(1)` for `Opt<Int>` | type arguments inferred from the expected type | yes | Already follows the rule; the turbofish `::<..>` is never needed in the corpus (0 uses). |
| Integer literal as `Nat` or `Int` | resolved by expected type (RFD0018) | yes | Already follows the rule. |
| Fixed-width literal `5u8` | **suffix required** in every position, even `x: 254u8` for a `u8` field | yes | **Changed in this PR.** An unsuffixed literal takes the expected fixed-width type. |
| Literal left of an operator, `0 < x` with `x: u8` | `0u8` required | yes, from the other operand | **Changed in this PR.** |
| `x in {1, 8}` with `x: u8` | `{1u8, 8u8}` required | yes, from `x` | **Changed in this PR.** |
| Integer pattern on a fixed-width scrutinee, `-128 =>` | `-128i8 =>` required | yes, from the scrutinee | **Changed in this PR.** |
| Casts `.to_u8()`, `.to_i16()`, `.to_int()` | one method per target type | a single context-typed cast is possible | **Keep.** A cast can fail at run time (rule 3); its target should be visible where it happens. |
| `sum x in s { e }`, `random x in s { .. }`, `within(k) { .. }` | contextual words, names elsewhere | no: they bind names or bound a formula, they don't pick a value's type | **Keep**, and keep them contextual (rule 6). |
| `refines = [spec via f]` | the parser switches grammar on the setting name `refines`; `via` is contextual | partly: the setting's type is known | **Don't change now.** A typed setting (`refines = [(spec, f)]`) would drop `via` but breaks upstream syntax for no checking gain. Revisit if more settings need their own grammar. |
| `any Net` (type) vs `any x: T { .. }` (step choice) | one keyword in two syntactic positions | not needed: position already disambiguates | Keep. |
| Model `type Net = Bag;` naming a type or a trait | resolved by what `Net` names | yes | Already follows the rule. |
| `trait` / `effect` declarations | `trait` reserved; `effect` proposed | no expected type at item level | Item-start word is right (rule 6); make `effect` contextual. Decided in the "rename traits to effects" work. |
| `u64` literals above `i64::MAX` | suffix required (`18446744073709551615u64`) | yes in principle | **Not done.** The AST stores literals as `i64`; widening it touches the AST JSON and the Lean decoder. Follow-up. |

The parser round trip (vrai PR 49/52) found eight grammar gaps. Four sit in range types
written with expression syntax in type position (`type T = f(1)..3;` read as a variant,
paren lookahead stopping at commas, swallowed errors in bounds), two in one-element tuples
and closure bodies, one in `i64::MIN` method calls and one in RFD0001's precedence table.
None of them comes from a keyword that expected types could replace, so this rule does not
fix them; they are parsing ambiguities between type and expression grammar.

## What changed

Implemented in `spock_types` (`lower.rs`, `lower/bitvec.rs`) and mirrored in
`formal/Surface/Surface/Check/{Base,Expr}.lean`:

- `ExprKind::Int(n)` with a fixed-width `want` lowers to `ExprKind::BitVec` of that type
  (`fixed_width_literal` / `bvWant`); out of range is the same error as for a suffixed
  literal ("integer 256 does not fit in u8").
- `-n` with a fixed-width `want` is the literal `-n` of that type, so `-128` fits `i8`.
- In a pair (`==`, `<`, `+`, ...), an unsuffixed literal on the left takes the right
  operand's fixed-width type (`pair`); on the right it already took the left's.
- `x in {1, 8}`: a set literal of unsuffixed literals takes `x`'s fixed-width type.
- An integer pattern takes the scrutinee's fixed-width type.

Every change only accepts programs that were rejected before, with one exception in
ordering: for `lit op e` and `x in {lits}` the operand that gives the type is now checked
first, which can change which of two errors is reported first. Accepted programs lower to
the same IR as before; a corpus IR diff against `main` shows no change.

Evidence:

- `spock_types/tests/bitvec.rs`: the existing fixed-width source with every redundant
  suffix removed lowers to the same IR as the suffixed source; literals on the left and in
  `in` sets likewise; out-of-range and mixed-width cases are still rejected.
- `specs/packet_sequence.spock` drops its `u8` suffixes (the `u64` maximum keeps its own);
  same verdicts and state counts.
- F0019 differential, locally: corpus D0 317 models agree, 0 failures; D0.5 84,387
  expressions with the same type, 0 different; spock_types cases D0 0 failures; 10 mutant
  seeds 0 D0 failures, 0 type differences. New cases `tools/surface/cases/case0234` (accepted)
  and `case0235` (out of range, rejected by both).
- No engine change; `spock_ir` is untouched.

## Limits

- The expected type flows down, not across: `exists y in {1, 2} { x == y }` with `x: u8`
  still types `{1, 2}` as `Set<Int>`. A set's elements get a fixed-width type only from an
  expected type or from `in`.
- A `let n = 5;` without an annotation is still an `Int`.
