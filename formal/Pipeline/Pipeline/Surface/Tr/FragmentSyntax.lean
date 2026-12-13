import Surface.Syntax

/-!
# Structural conditions on a single parsed file (experimental F0019 / #248)

The parser and export of the source bytes remain trusted. Check the parts
of that contract needed for lookup independently. Siblings occupy ordered
disjoint nonempty byte ranges. An expression strictly contains each child
expression, though a path may share its enclosing expression's range.
Thus separate occurrences cannot alias in a span-indexed table. This walk
covers the syntax allowed by the fragment, without inferring any types.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface

/-- spock_syntax's Word, excluding the lone underscore and lexer keywords.
Contextual words such as effect, Some and None remain identifiers. -/
def identifier (x : String) : Bool :=
  let keywords := ["action", "all", "any", "as", "choose", "const", "else", "exists",
    "false", "fn", "for", "if", "impl", "in", "let", "match", "model", "require",
    "self", "spec", "struct", "trait", "true", "type", "use"]
  match x.toList with
  | [] => false
  | c :: cs => (c.isAlpha || (c == '_' && !cs.isEmpty)) &&
    cs.all (fun d => d.isAlphanum || d == '_') && !keywords.contains x

namespace Syntax

private def ordered (lo : Nat) : List (Option Span) → Option Nat
  | [] => some lo
  | some s :: rest => do
    guard (lo ≤ s.lo && s.lo < s.hi)
    ordered s.hi rest
  | none :: _ => none

private def withinSpan (s : Span) (children : List (Option Span)) : Option Span := do
  guard (s.lo < s.hi)
  let last ← ordered s.lo children
  guard (last ≤ s.hi)
  return s

private def name (x : Ident) : Option Span := do
  guard (identifier x.text && x.span.hi == x.span.lo + x.text.utf8ByteSize)
  return x.span

private def path (p : Path) : Option Span := do
  guard (!p.segments.isEmpty)
  withinSpan p.span (p.segments.map name)

private def ty : TypeExpr → Option Span
  | .mk (.path p []) s => withinSpan s [path p]
  | _ => none

private def pat : Pattern → Option Span
  | .mk (.path p) s => withinSpan s [path p]
  | .mk .wild s => some s
  | _ => none

private def block (visit : Expr → Option Span) : Block → Option Span
  | .mk stmts tail s => do
    let children := stmts.map fun
      | .let_ p t v sp => withinSpan sp ([pat p] ++ t.toList.map ty ++ [visit v])
      | .require e sp => withinSpan sp [visit e]
      | _ => none
    let last ← visit tail
    guard (last.hi < s.hi)
    withinSpan s (children ++ [some last])

private def expression : Nat → Expr → Option Span
  | 0, _ => none
  | n+1, .mk k s => do
    let child := expression n
    match k with
    | .bool _ | .int _ | .selfValue => some s
    | .path p => withinSpan s [path p]
    | .unary _ e =>
      let sub ← child e
      guard (s.lo < sub.lo)
      withinSpan s [some sub]
    | .binary _ l r => withinSpan s [child l, child r]
    | .field e x => withinSpan s [child e, name x]
    | .struct p [] fs none =>
      withinSpan s (path p :: fs.flatMap fun (x, v) => name x :: v.toList.map child)
    | .block b => withinSpan s [block child b]
    | .match_ e arms => withinSpan s (child e :: arms.map fun (.mk p v sp) =>
        withinSpan sp [pat p, child v])
    | .any [] (.arms es) | .seq es =>
      let last ← ordered (s.lo + 1) (es.map child)
      guard (last < s.hi)
      return s
    | _ => none

private def function (f : FnItem) : Option Span :=
  let params := f.params.map fun (.mk x t s) => withinSpan s [name x, ty t]
  withinSpan f.span ([name f.name] ++ f.selfParam.toList.map (some ·.span) ++
    params ++ [ty f.ret, block (expression 16) f.body])

private def entry : ModelEntry → Option Span
  | .set x v s => withinSpan s [name x, expression 16 v]
  | .spec p s => withinSpan s [path p]
  | _ => none

private def item : Item → Option Span
  | .type t => do
    let .variant cs := t.def_ | none
    withinSpan t.span (name t.name :: cs.map fun c => withinSpan c.span [name c.name])
  | .struct r => withinSpan r.span (name r.name :: r.fields.map fun f =>
      withinSpan f.span [name f.name, ty f.ty])
  | .impl i => do
    guard i.bounds.isEmpty
    withinSpan i.span (name i.ty :: i.items.map function)
  | .fn f => function f
  | .spec s => withinSpan s.span (name s.name :: s.entries.map entry)
  | .model m => withinSpan m.span (name m.name :: m.entries.map entry)
  | _ => none

end Syntax

def wellFormed (g : Graph) : Bool :=
  match g.files with
  | [f] => !g.entry.isEmpty && g.entry == f.path &&
      (Syntax.ordered 0 (f.ast.items.map Syntax.item)).isSome
  | _ => false

/-- Syntactic exclusions used to rule out the checker's desugaring and
interface paths. No restrictions on source names beyond the lexer. -/
def ordinary : Item → Prop
  | .trait _ | .interface _ | .use _ | .const _ => False
  | .impl i => i.bounds = []
  | _ => True

private theorem ordered_items {xs : List Item} {lo : Nat}
    (h : (Syntax.ordered lo (xs.map Syntax.item)).isSome) :
    ∀ x ∈ xs, ordinary x := by
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    cases he : Syntax.item x with
    | none => simp [he, Syntax.ordered] at h
    | some s =>
      simp [he, Syntax.ordered, guard] at h
      split at h <;> simp [failure] at h
      refine List.forall_mem_cons.mpr ⟨?_, ih h⟩
      cases x <;> simp [ordinary, Syntax.item, guard] at he ⊢
      split at he
      · assumption
      · contradiction

theorem wellFormed_file {g : Graph} (h : wellFormed g) :
    ∃ f, g.files = [f] ∧ ∀ x ∈ f.ast.items, ordinary x := by
  unfold wellFormed at h
  split at h
  · rename_i f hf
    exact ⟨f, hf, ordered_items (Bool.and_eq_true_iff.mp h).2⟩
  · contradiction

/-- A free function key cannot contain the method separator. -/
theorem free_identifier {g : Graph} (h : wellFormed g) {f : SourceFile} (hf : g.files = [f])
    {fn : FnItem} (mem : .fn fn ∈ f.ast.items) : identifier fn.name.text := by
  simp only [wellFormed, hf, Bool.and_eq_true] at h
  have present {xs : List Item} {lo} (ok : (Syntax.ordered lo (xs.map Syntax.item)).isSome)
      (inList : .fn fn ∈ xs) : (Syntax.item (.fn fn)).isSome := by
    induction xs generalizing lo with
    | nil => contradiction
    | cons x xs ih =>
      cases hx : Syntax.item x with
      | none => simp [hx, Syntax.ordered] at ok
      | some s =>
        rcases List.mem_cons.mp inList with rfl | rest
        · simp [hx]
        simp [Syntax.ordered, hx, guard] at ok
        split at ok <;> simp [failure] at ok
        exact ih ok rest
  have ok := present h.2 mem
  simp only [Syntax.item, Syntax.function, Syntax.withinSpan, Syntax.name, List.cons_append] at ok
  by_cases no : identifier fn.name.text = true
  · exact no
  simp [no, guard, Syntax.ordered, failure] at ok

end Pipeline.Surface.Tr.Fragment
