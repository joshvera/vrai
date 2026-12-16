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

/-- Model selection cannot include a bracketed interface assignment. -/
theorem model_identifier {g : Graph} (h : wellFormed g) {f : SourceFile} (hf : g.files = [f])
    {mo : ModelItem} (mem : .model mo ∈ f.ast.items) : identifier mo.name.text := by
  simp only [wellFormed, hf, Bool.and_eq_true] at h
  have present {xs : List Item} {lo} (ok : (Syntax.ordered lo (xs.map Syntax.item)).isSome)
      (inList : .model mo ∈ xs) : (Syntax.item (.model mo)).isSome := by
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
  simp only [Syntax.item, Syntax.withinSpan, Syntax.name] at ok
  by_cases no : identifier mo.name.text = true
  · exact no
  simp [no, guard, Syntax.ordered, failure] at ok

end Pipeline.Surface.Tr.Fragment

namespace Pipeline.Surface.Tr.Fragment.Syntax
open _root_.Surface

/-! Consequences of the private span walk for the recording proofs. -/

def Inside (outer p : Span) : Prop :=
  outer.lo ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ outer.hi

theorem Inside.trans {a b c : Span} (ab : Inside a b) (bc : Inside b c) : Inside a c :=
  ⟨Nat.le_trans ab.1 bc.1, bc.2.1, Nat.le_trans bc.2.2 ab.2.2⟩

private theorem ordered_cons {lo hi : Nat} {p : Option Span} {ps : List (Option Span)}
    (ok : ordered lo (p :: ps) = some hi) :
    ∃ sp, p = some sp ∧ lo ≤ sp.lo ∧ sp.lo < sp.hi ∧ ordered sp.hi ps = some hi := by
  cases p with
  | none => contradiction
  | some sp =>
    simp only [ordered, guard] at ok
    split at ok <;> try contradiction
    rename_i h
    have hs : lo ≤ sp.lo ∧ sp.lo < sp.hi := by simpa using h
    exact ⟨sp, rfl, hs.1, hs.2, ok⟩

private theorem ordered_le {lo hi : Nat} {ps : List (Option Span)}
    (ok : ordered lo ps = some hi) : lo ≤ hi := by
  induction ps generalizing lo with
  | nil => exact Nat.le_of_eq (Option.some.inj ok)
  | cons _ _ ih =>
    obtain ⟨sp, _, a, b, tail⟩ := ordered_cons ok
    have := ih tail
    omega

private theorem within_ok {p sp : Span} {ps : List (Option Span)}
    (ok : withinSpan p ps = some sp) :
    p = sp ∧ ∃ hi, ordered p.lo ps = some hi ∧ hi ≤ p.hi := by
  simp only [withinSpan, guard, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, hi, run, _, last, eq⟩ := ok
  split at last <;> try contradiction
  rename_i bound
  exact ⟨Option.some.inj eq, hi, run, by simpa using bound⟩

private theorem child {sp p : Span} {ps : List (Option Span)}
    (ok : withinSpan sp ps = some p) {x : Option Span} (mem : x ∈ ps) :
    ∃ q, x = some q ∧ Inside p q := by
  obtain ⟨rfl, hi, run, bound⟩ := within_ok ok
  suffices aux : ∀ {lo ps}, ordered lo ps = some hi → x ∈ ps →
      ∃ q, x = some q ∧ lo ≤ q.lo ∧ q.lo < q.hi ∧ q.hi ≤ hi by
    obtain ⟨q, hit, a, b, c⟩ := aux run mem
    exact ⟨q, hit, a, b, Nat.le_trans c bound⟩
  intro lo xs h hx
  induction xs generalizing lo with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, hit, a, b, rest⟩ := ordered_cons h
    rcases List.mem_cons.mp hx with rfl | tail
    · exact ⟨q, hit, a, b, ordered_le rest⟩
    obtain ⟨r, eq, lo', more⟩ := ih rest tail
    exact ⟨r, eq, by omega, more⟩

def Placed (f : FnItem) : Prop := function f = some f.span

private def Ranges (lo hi : Nat) (fs : List FnItem) : Prop :=
  (∀ f ∈ fs, Placed f ∧ lo ≤ f.span.lo ∧ f.span.hi ≤ hi) ∧
    fs.Pairwise fun f g => f.span.hi ≤ g.span.lo

private theorem collect_ranges {α : Type} (visit : α → Option Span) (take : α → List FnItem)
    (one : ∀ a sp, visit a = some sp → Ranges sp.lo sp.hi (take a))
    {lo hi : Nat} {xs : List α} (ok : ordered lo (xs.map visit) = some hi) :
    Ranges lo hi (xs.flatMap take) := by
  induction xs generalizing lo with
  | nil => simp [Ranges]
  | cons x xs ih =>
    rw [List.map_cons] at ok
    obtain ⟨sp, eq, a, bnd, rest⟩ := ordered_cons ok
    obtain ⟨front, pairs⟩ := one x sp eq
    obtain ⟨back, later⟩ := ih rest
    rw [List.flatMap_cons]
    refine ⟨List.forall_mem_append.mpr ⟨?_, ?_⟩, List.pairwise_append.mpr ⟨pairs, later, ?_⟩⟩
    · intro f hf
      obtain ⟨placed, l, r⟩ := front f hf
      exact ⟨placed, Nat.le_trans a l, Nat.le_trans r (ordered_le rest)⟩
    · intro f hf
      obtain ⟨placed, l, r⟩ := back f hf
      exact ⟨placed, by omega, r⟩
    · intro f hf g hg
      exact Nat.le_trans (front f hf).2.2 (back g hg).2.1

private theorem one_function (f : FnItem) (sp : Span) (ok : function f = some sp) :
    Ranges sp.lo sp.hi [f] := by
  have eq : f.span = sp := (within_ok ok).1
  subst sp
  simpa [Ranges, Placed] using ok

def functions : Item → List FnItem
  | .fn f => [f]
  | .impl i => i.items
  | _ => []

private theorem item_ranges (x : Item) (sp : Span) (ok : item x = some sp) :
    Ranges sp.lo sp.hi (functions x) := by
  cases x <;> simp only [functions] <;> try solve | simp [Ranges]
  · rename_i i
    simp only [item, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, run⟩ := ok
    obtain ⟨rfl, hi, ord, upper⟩ := within_ok run
    obtain ⟨p, _, l, r, tail⟩ := ordered_cons ord
    have bounds := collect_ranges function (fun f => [f]) one_function tail
    simp only [List.flatMap_singleton'] at bounds
    refine ⟨?_, bounds.2⟩
    intro f hf
    obtain ⟨placed, a, b⟩ := bounds.1 f hf
    exact ⟨placed, by omega, Nat.le_trans b upper⟩
  · exact one_function _ _ ok

theorem function_ranges {g : Graph} (ok : wellFormed g)
    {f : SourceFile} (hf : g.files = [f]) :
    (∀ fn ∈ f.ast.items.flatMap functions, Placed fn) ∧
      (f.ast.items.flatMap functions).Pairwise fun a b => a.span.hi ≤ b.span.lo := by
  simp only [wellFormed, hf, Bool.and_eq_true] at ok
  obtain ⟨_, ord⟩ := Option.isSome_iff_exists.mp ok.2
  obtain ⟨bounds, pairs⟩ := collect_ranges item functions item_ranges ord
  exact ⟨fun fn mem => (bounds fn mem).1, pairs⟩

/-- A completed expression visit with a nonempty range inside its function. -/
def Located (outer : Span) (e : Expr) : Prop :=
  ∃ d sp, expression d e = some sp ∧ Inside outer sp

private theorem tail_inside {outer p : Span} {stmts e b d}
    (ok : block (expression d) (.mk stmts e b) = some p)
    (inside : Inside outer p) : Located outer e := by
  simp only [block, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨q, eq, _, _, run⟩ := ok
  obtain ⟨_, hit, sub⟩ := child run (x := some q) (by simp)
  cases hit
  exact ⟨d, q, eq, inside.trans sub⟩

theorem Placed.tail {f : FnItem} (ok : Placed f) {stmts e b}
    (shape : f.body = .mk stmts e b) : Located f.span e := by
  unfold Placed function at ok
  rw [shape] at ok
  obtain ⟨_, run, inside⟩ := child ok (x := block (expression 16) (.mk stmts e b)) (by simp)
  exact tail_inside run inside

private theorem child_span {k q d p} (eq : expression d (.mk k q) = some p) : q = p := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression.eq_def] at eq
    dsimp only at eq
    split at eq <;> try first | contradiction | exact Option.some.inj eq | exact (within_ok eq).1
    all_goals
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at eq
      obtain ⟨_, _, _, _, final⟩ := eq
      first | exact (within_ok final).1 | exact Option.some.inj final

theorem Located.span {outer k p} (ok : Located outer (.mk k p)) : Inside outer p := by
  obtain ⟨d, sp, eq, inside⟩ := ok
  rw [child_span eq]
  exact inside

/-- Recenter the span walk at its own root before descending. -/
theorem Located.tight {outer k q} (ok : Located outer (.mk k q)) : Located q (.mk k q) := by
  obtain ⟨d,p,hit,_,len,_⟩ := ok
  rw [← child_span hit] at len hit
  exact ⟨d,_,hit,Nat.le_refl _,len,Nat.le_refl _⟩

theorem Located.unary {outer op e sp} (ok : Located outer (.mk (.unary op e) sp)) :
    Located outer e := by
  obtain ⟨d, p, eq, inside⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression] at eq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at eq
    obtain ⟨q, sub, _, _, rest⟩ := eq
    obtain ⟨_, hit, within⟩ := child rest (x := some q) (.head _)
    cases hit
    exact ⟨d, q, sub, inside.trans within⟩

theorem Located.group {outer stmts e b sp}
    (ok : Located outer (.mk (.block (.mk stmts e b)) sp)) : Located outer e := by
  obtain ⟨d, p, eq, inside⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression] at eq
    obtain ⟨_, run, sub⟩ := child eq (.head _)
    exact tail_inside run (inside.trans sub)

theorem Located.unary_start {outer op k q sp} (ok : Located outer (.mk (.unary op (.mk k q)) sp)) :
    sp.lo < q.lo := by
  obtain ⟨d,p,eq,_⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression] at eq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at eq
    obtain ⟨q, sub, _, guardOk, rest⟩ := eq
    obtain ⟨_, hit, _⟩ := child rest (x := some q) (.head _)
    cases hit
    rw [child_span sub]
    unfold guard at guardOk
    split at guardOk <;> first | assumption | contradiction

theorem Located.group_end {outer k q b sp}
    (ok : Located outer (.mk (.block (.mk [] (.mk k q) b)) sp)) : q.hi < sp.hi := by
  obtain ⟨d,p,eq,_⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression] at eq
    obtain ⟨rfl,_⟩ := within_ok eq
    obtain ⟨_, run, inside⟩ := child eq (.head _)
    simp only [block, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨q,sub,_,guardOk,rest⟩ := run
    obtain ⟨rfl,_⟩ := within_ok rest
    obtain ⟨_,hit,_⟩ := child rest (x := some q) (by simp)
    cases hit
    rw [child_span sub]
    apply Nat.lt_of_lt_of_le _ inside.2.2
    unfold guard at guardOk
    split at guardOk <;> first | assumption | contradiction

theorem Located.pathSpan {outer p sp} (ok : Located outer (.mk (.path p) sp)) :
    Inside outer p.span := by
  obtain ⟨d, q, eq, inside⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression] at eq
    obtain ⟨r, run, sub⟩ := child eq (.head _)
    simp only [path, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, valid⟩ := run
    rw [(within_ok valid).1]
    exact inside.trans sub

/-- The path and label precede the value. In particular the record and
its explicit value have different starting positions. -/
theorem Located.one_field {outer p f k inner sp}
    (ok : Located outer (.mk (.struct p [] [(f, some (.mk k inner))] none) sp)) :
    Inside outer inner ∧ sp.lo < inner.lo := by
  obtain ⟨d, q, eq, inside⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression] at eq
    change withinSpan sp [path p, name f, expression d (.mk k inner)] = some q at eq
    obtain ⟨rfl, hi, ord, bound⟩ := within_ok eq
    obtain ⟨u, _, a, b, tail⟩ := ordered_cons ord
    obtain ⟨v, _, c, l, tail⟩ := ordered_cons tail
    obtain ⟨w, hit, m, n, tail⟩ := ordered_cons tail
    have := ordered_le tail
    have sub : Inside sp w := ⟨by omega, n, by omega⟩
    have pos : Located w (.mk k inner) := ⟨d, w, hit, Nat.le_refl _, n, Nat.le_refl _⟩
    have := pos.span.1
    exact ⟨(inside.trans sub).trans pos.span, by omega⟩

/-- The value of a single let precedes the tail record, even when
the statement and record ranges are adjacent. -/
theorem Placed.let_record {f : FnItem} (ok : Placed f) {patn n lit stmt p fs sp b}
    (shape : f.body = .mk [.let_ patn none (.mk (.int n) lit) stmt]
      (.mk (.struct p [] fs none) sp) b) :
    Inside f.span lit ∧ lit.hi ≤ sp.lo := by
  unfold Placed function at ok
  obtain ⟨_, run, inside⟩ := child ok (x := block (expression 16) f.body) (by simp)
  rw [shape] at run
  simp only [block, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨q, tail, _, _, ord⟩ := run
  rw [expression] at tail
  obtain rfl := (within_ok tail).1
  change withinSpan b [withinSpan stmt [pat patn, some lit], some sp] = _ at ord
  obtain ⟨_, eq, sub⟩ := child ord (.head _)
  obtain ⟨_, hit, value⟩ := child eq (.tail _ (.head _))
  cases hit
  obtain ⟨_, _, order, _⟩ := within_ok ord
  obtain ⟨_, same, _, _, rest⟩ := ordered_cons order
  rw [eq] at same
  cases same
  obtain ⟨_, last, sep, _⟩ := ordered_cons rest
  cases last
  exact ⟨(inside.trans sub).trans value, Nat.le_trans value.2.2 sep⟩

theorem Located.field_value {outer p f e sp}
    (ok : Located outer (.mk (.struct p [] [(f, some e)] none) sp)) : Located outer e := by
  obtain ⟨d, q, eq, inside⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression] at eq
    change withinSpan sp [path p, name f, expression d e] = some q at eq
    obtain ⟨_, run, sub⟩ := child eq (.tail _ (.tail _ (.head _)))
    exact ⟨d, _, run, inside.trans sub⟩


/-- For a field selection the base may start at the very same byte.
The following nonempty field label separates their end positions. -/
theorem Located.projection {outer k base field sp}
    (ok : Located outer (.mk (.field (.mk k base) field) sp)) :
    Located outer (.mk k base) ∧ base.hi < sp.hi := by
  obtain ⟨d, q, eq, inside⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression] at eq
    obtain ⟨rfl, hi, ord, bound⟩ := within_ok eq
    obtain ⟨u, hit, a, b, rest⟩ := ordered_cons ord
    obtain ⟨v, _, c, l, tail⟩ := ordered_cons rest
    have := ordered_le tail
    have sub : Inside sp u := ⟨a, b, by omega⟩
    have pos : Located u (.mk k base) := ⟨d, u, hit, Nat.le_refl _, b, Nat.le_refl _⟩
    have := pos.span.2.2
    exact ⟨⟨d, u, hit, inside.trans sub⟩, by omega⟩

/-- A single unannotated initializer is disjoint from every tail visit. -/
theorem Placed.let_value {f : FnItem} (ok : Placed f) {patn k v stmt l p b}
    (shape : f.body = .mk [.let_ patn none (.mk k v) stmt] (.mk l p) b) :
    Located f.span (.mk k v) ∧ v.hi ≤ p.lo := by
  unfold Placed function at ok
  obtain ⟨_, run, inside⟩ := child ok (x := block (expression 16) f.body) (by simp)
  rw [shape] at run
  simp only [block, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨q, tail, _, _, ord⟩ := run
  obtain rfl := child_span tail
  change withinSpan b [withinSpan stmt [pat patn, expression 16 (.mk k v)], some _] = _ at ord
  obtain ⟨_, eq, sub⟩ := child ord (.head _)
  obtain ⟨_, hit, value⟩ := child eq (.tail _ (.head _))
  rw [← child_span hit] at value hit
  obtain ⟨_, _, order, _⟩ := within_ok ord
  obtain ⟨_, same, _, _, rest⟩ := ordered_cons order
  rw [eq] at same
  cases same
  obtain ⟨_, last, sep, _⟩ := ordered_cons rest
  cases last
  exact ⟨⟨16, _, hit, (inside.trans sub).trans value⟩, Nat.le_trans value.2.2 sep⟩

theorem Placed.let_projection {f : FnItem} (ok : Placed f) {patn e field proj stmt p fs sp b}
    (shape : f.body = .mk [.let_ patn none (.mk (.field e field) proj) stmt]
      (.mk (.struct p [] fs none) sp) b) :
    Located f.span (.mk (.field e field) proj) ∧ proj.hi ≤ sp.lo := by
  unfold Placed function at ok
  obtain ⟨_, run, inside⟩ := child ok (x := block (expression 16) f.body) (by simp)
  rw [shape] at run
  simp only [block, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨q, tail, _, _, ord⟩ := run
  rw [expression] at tail
  obtain rfl := (within_ok tail).1
  change withinSpan b [withinSpan stmt [pat patn, expression 16 (.mk (.field e field) proj)],
    some sp] = _ at ord
  obtain ⟨_, eq, sub⟩ := child ord (.head _)
  obtain ⟨_, hit, value⟩ := child eq (.tail _ (.head _))
  obtain ⟨_, _, order, _⟩ := within_ok ord
  obtain ⟨_, same, _, _, rest⟩ := ordered_cons order
  rw [eq] at same
  cases same
  obtain ⟨_, last, sep, _⟩ := ordered_cons rest
  cases last
  refine ⟨⟨16, _, hit, (inside.trans sub).trans value⟩, ?_⟩
  rw [expression] at hit
  rw [(within_ok hit).1]
  exact Nat.le_trans value.2.2 sep

/-- A syntactic receiver use cannot refer to an ordinary parameter
spelled self, even on a graph supplied directly to the reader. -/
theorem Placed.param_name {f : FnItem} (ok : Placed f) {x t sp}
    (mem : .mk x t sp ∈ f.params) : x.text ≠ "self" := by
  unfold Placed function at ok
  obtain ⟨_, eq, _⟩ := child ok (x := withinSpan sp [name x, ty t]) (by
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨_, mem, rfl⟩)
  obtain ⟨_, hit, _⟩ := child eq (.head _)
  intro bad
  simp [name, bad, show identifier "self" = false by decide, guard, failure] at hit


/-- A one-segment path cannot stand for the dedicated receiver syntax. -/
theorem Located.path_name {outer x p sp} (ok : Located outer (.mk (.path ⟨[x], p⟩) sp)) :
    x.text ≠ "self" := by
  obtain ⟨d, _, eq, _⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression] at eq
    obtain ⟨_, run, _⟩ := child eq (.head _)
    simp only [path, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, valid⟩ := run
    obtain ⟨_, hit, _⟩ := child valid (.head _)
    intro bad
    simp [name, bad, show identifier "self" = false by decide, guard, failure] at hit

theorem Located.path_inside {outer p sp} (ok : Located outer (.mk (.path p) sp)) :
    Inside sp p.span := by
  obtain ⟨d, q, eq, _⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression] at eq
    obtain ⟨r, run, sub⟩ := child eq (.head _)
    simp only [path, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, valid⟩ := run
    rw [(within_ok valid).1, (within_ok eq).1]
    exact sub

/-- The singleton binder path lies in its pattern, including any
padding between the identifier and the end of that pattern. -/
theorem Placed.let_path {f : FnItem} (ok : Placed f) {p patSp e stmt tail b}
    (shape : f.body = .mk [.let_ (.mk (.path p) patSp) none e stmt] tail b) :
    Inside patSp p.span := by
  unfold Placed function at ok
  obtain ⟨_, run, _⟩ := child ok (x := block (expression 16) f.body) (by simp)
  rw [shape] at run
  simp only [block, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨q, _, _, _, ord⟩ := run
  change withinSpan b [withinSpan stmt [pat (.mk (.path p) patSp), expression 16 e],
    some q] = _ at ord
  obtain ⟨_, eq, _⟩ := child ord (.head _)
  obtain ⟨_, hp, _⟩ := child eq (.head _)
  simp only [pat] at hp
  obtain ⟨_, hit, sub⟩ := child hp (.head _)
  simp only [path, Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
  obtain ⟨_, _, valid⟩ := hit
  rw [(within_ok valid).1, (within_ok hp).1]
  exact sub

/-- The two operand ranges are ordered even when the parent shares its
start with the left operand or its end with the right operand. -/
theorem Located.binary {outer op l r a b sp}
    (ok : Located outer (.mk (.binary op (.mk l a) (.mk r b)) sp)) :
    Located outer (.mk l a) ∧ Located outer (.mk r b) ∧
    sp.lo ≤ a.lo ∧ a.hi ≤ b.lo ∧ b.hi ≤ sp.hi := by
  obtain ⟨d, p, eq, inside⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression] at eq
    obtain ⟨rfl, hi, ord, bound⟩ := within_ok eq
    obtain ⟨u, left, start, hu, rest⟩ := ordered_cons ord
    obtain ⟨v, right, sep, hv, tail⟩ := ordered_cons rest
    have := ordered_le tail
    have lu : Located u (.mk l a) := ⟨d, u, left, Nat.le_refl _, hu, Nat.le_refl _⟩
    have rv : Located v (.mk r b) := ⟨d, v, right, Nat.le_refl _, hv, Nat.le_refl _⟩
    obtain ⟨al, _, ah⟩ := lu.span
    obtain ⟨bl, _, bh⟩ := rv.span
    exact ⟨⟨d, u, left, inside.trans ⟨start, hu, by omega⟩⟩,
      ⟨d, v, right, inside.trans ⟨by omega, hv, by omega⟩⟩, by omega, by omega, by omega⟩

/-- A following spec cannot overwrite a resolution from the preceding
implementation, including the final method at a shared boundary. -/
theorem impl_before_spec {g : Graph} (ok : wellFormed g)
    {f : SourceFile} (hf : g.files = [f]) {xs ys : List Item} {i : ImplItem} {sp : SpecItem}
    (order : f.ast.items = xs ++ .impl i :: .spec sp :: ys) :
    ∀ fn ∈ i.items, fn.span.hi ≤ sp.span.lo := by
  simp only [wellFormed, hf, Bool.and_eq_true] at ok
  obtain ⟨_, ord⟩ := Option.isSome_iff_exists.mp ok.2
  rw [order, List.map_append] at ord
  have skip : ∀ {lo hi : Nat} {ps qs : List (Option Span)},
      ordered lo (ps ++ qs) = some hi → ∃ n, ordered n qs = some hi := by
    intro lo hi ps qs visit
    induction ps generalizing lo with
    | nil => exact ⟨lo, visit⟩
    | cons _ _ ih =>
      obtain ⟨_, _, _, _, more⟩ := ordered_cons visit
      exact ih more
  obtain ⟨_, rest⟩ := skip ord
  obtain ⟨a, implOk, _, _, tail⟩ := ordered_cons rest
  obtain ⟨b, specOk, sep, _⟩ := ordered_cons tail
  have eq : sp.span = b := (within_ok (by exact specOk :
    withinSpan sp.span (name sp.name :: sp.entries.map entry) = some b)).1
  intro fn mem
  rw [eq]
  exact Nat.le_trans ((item_ranges (.impl i) a implOk).1 fn mem).2.2 sep

/-- Two nonoverlapping byte ranges. The declarations can occur in either order. -/
def Apart (a b : Span) : Prop := a.hi ≤ b.lo ∨ b.hi ≤ a.lo

theorem Apart.inside {a b p q} (sep : Apart a b) (x : Inside a p) (y : Inside b q) :
    Apart p q := by
  unfold Inside at x y
  unfold Apart at sep ⊢
  omega

private theorem member_range {α : Type} {visit : α → Option Span}
    {xs : List α} {lo hi : Nat} (ok : ordered lo (xs.map visit) = some hi)
    {x : α} (mem : x ∈ xs) :
    ∃ p, visit x = some p ∧ lo ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ hi := by
  induction xs generalizing lo with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨p, eq, l, ne, rest⟩ := ordered_cons ok
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨p, eq, l, ne, ordered_le rest⟩
    obtain ⟨q, hit, start, len, stop⟩ := ih rest later
    exact ⟨q, hit, by omega, len, stop⟩

private theorem sibling_ranges {α : Type} {visit : α → Option Span}
    {xs : List α} {lo hi : Nat} (ok : ordered lo (xs.map visit) = some hi)
    {x y : α} (a : x ∈ xs) (b : y ∈ xs) (ne : x ≠ y)
    {p q} (xp : visit x = some p) (yq : visit y = some q) : Apart p q := by
  induction xs generalizing lo with
  | nil => contradiction
  | cons z xs ih =>
    obtain ⟨r, hit, _, _, tail⟩ := ordered_cons ok
    rcases List.mem_cons.mp a with rfl | later
    · obtain rfl := Option.some.inj (hit.symm.trans xp)
      have mem := (List.mem_cons.mp b).resolve_left (Ne.symm ne)
      obtain ⟨_, eq, lower, _⟩ := member_range tail mem
      obtain rfl := Option.some.inj (eq.symm.trans yq)
      exact Or.inl lower
    rcases List.mem_cons.mp b with rfl | later'
    · obtain rfl := Option.some.inj (hit.symm.trans yq)
      obtain ⟨_, eq, lower, _⟩ := member_range tail later
      obtain rfl := Option.some.inj (eq.symm.trans xp)
      exact Or.inr lower
    exact ih tail later later'

/-- Path positions, independent of the spelling of the setting or the
path. A singleton sequence contributes its element's path, not its brackets. -/
inductive PathValue (p : Path) : Expr → Prop where
  | direct (sp) : PathValue p (.mk (.path p) sp)
  | singleton (sp seq) : PathValue p (.mk (.seq [.mk (.path p) sp]) seq)

def SettingPath (es : List ModelEntry) (key : String) (p : Path) : Prop :=
  ∃ x e loc, ModelEntry.set x e loc ∈ es ∧ x.text = key ∧ PathValue p e

private theorem PathValue.inside {p e outer} (v : PathValue p e) (loc : Located outer e) :
    Inside outer p.span := by
  cases v with
  | direct => exact loc.pathSpan
  | singleton sp seq =>
    obtain ⟨d, q, eq, sub⟩ := loc
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expression] at eq
      simp only [List.map_cons, List.map_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
        pure, Option.some.injEq] at eq
      obtain ⟨hi, run, _, bound, rfl⟩ := eq
      unfold guard at bound
      split at bound <;> try contradiction
      rename_i lt
      obtain ⟨r, ok, start, len, stop⟩ := ordered_cons run
      have := ordered_le stop
      have inner : Located seq (.mk (.path p) sp) := ⟨d, r, ok, by omega, len, by omega⟩
      exact sub.trans inner.pathSpan

def EntriesPlaced (outer : Span) (es : List ModelEntry) : Prop :=
  ∃ lo hi, outer.lo ≤ lo ∧ ordered lo (es.map entry) = some hi ∧ hi ≤ outer.hi

private theorem set_inside {x e loc a p} (ok : entry (.set x e loc) = some a)
    (val : PathValue p e) : Inside a p.span := by
  unfold entry at ok
  obtain ⟨u, hit, sub⟩ := child ok (.tail _ (.head _))
  exact val.inside ⟨16, u, hit, sub⟩

theorem EntriesPlaced.inside {outer es key p} (ok : EntriesPlaced outer es)
    (path : SettingPath es key p) : Inside outer p.span := by
  obtain ⟨lo, hi, l, run, r⟩ := ok
  obtain ⟨_, _, _, mem, _, val⟩ := path
  obtain ⟨a, hit, lb, ne, ub⟩ := member_range run mem
  exact Inside.trans ⟨Nat.le_trans l lb, ne, Nat.le_trans ub r⟩ (set_inside hit val)

theorem EntriesPlaced.apart {outer es k l p q} (ok : EntriesPlaced outer es)
    (x : SettingPath es k p) (y : SettingPath es l q) (diff : k ≠ l) : Apart p.span q.span := by
  obtain ⟨_, _, _, run, _⟩ := ok
  obtain ⟨_, _, _, a, rfl, v⟩ := x
  obtain ⟨_, _, _, b, rfl, w⟩ := y
  obtain ⟨_, ha, _⟩ := member_range run a
  obtain ⟨_, hb, _⟩ := member_range run b
  have sep := sibling_ranges run a b (by intro eq; cases eq; contradiction) ha hb
  exact sep.inside (set_inside ha v) (set_inside hb w)

private theorem entries_placed {name : Ident} {outer es}
    (ok : withinSpan outer (Syntax.name name :: es.map entry) = some outer) :
    EntriesPlaced outer es := by
  obtain ⟨_, hi, ord, bound⟩ := within_ok ok
  obtain ⟨_, _, lo, len, tail⟩ := ordered_cons ord
  exact ⟨_, _, by omega, tail, bound⟩

structure RequestRanges (xs : List Item) (sp : SpecItem) (mo : ModelItem) : Prop where
  spec : EntriesPlaced sp.span sp.entries
  model : EntriesPlaced mo.span mo.entries
  apart : Apart sp.span mo.span
  bodies : ∀ fn ∈ xs.flatMap functions, Apart fn.span sp.span ∧ Apart fn.span mo.span

/-- An item cannot overwrite a path from another item, regardless of
declaration order or intervening items. -/
theorem request_ranges {g : Graph} (ok : wellFormed g) {f : SourceFile} (hf : g.files = [f])
    {sp : SpecItem} {mo : ModelItem} (spec : Item.spec sp ∈ f.ast.items)
    (model : Item.model mo ∈ f.ast.items) : RequestRanges f.ast.items sp mo := by
  simp only [wellFormed, hf, Bool.and_eq_true] at ok
  obtain ⟨_, run⟩ := Option.isSome_iff_exists.mp ok.2
  obtain ⟨a, ha, _, sa, _⟩ := member_range run spec
  obtain ⟨b, hb, _, mb, _⟩ := member_range run model
  have eqS : sp.span = a := (within_ok (by exact ha :
    withinSpan sp.span (name sp.name :: sp.entries.map entry) = some a)).1
  have eqM : mo.span = b := (within_ok (by exact hb :
    withinSpan mo.span (name mo.name :: mo.entries.map entry) = some b)).1
  subst a b
  refine ⟨entries_placed (name := sp.name) ha, entries_placed (name := mo.name) hb,
    sibling_ranges run spec model (by simp) ha hb, ?_⟩
  intro fn mem
  obtain ⟨x, hx, fnMem⟩ := List.mem_flatMap.mp mem
  obtain ⟨p, hp, _⟩ := member_range run hx
  obtain ⟨inside, l, r⟩ := (item_ranges x p hp).1 fn fnMem
  have len : fn.span.lo < fn.span.hi := by
    unfold Placed function withinSpan at inside
    unfold guard at inside
    split at inside <;> first | assumption | contradiction
  have sub : Inside p fn.span := ⟨l, len, r⟩
  have noS : x ≠ .spec sp := by intro h; subst x; contradiction
  have noM : x ≠ .model mo := by intro h; subst x; contradiction
  exact ⟨(sibling_ranges run hx spec noS hp ha).inside sub ⟨Nat.le_refl _, sa, Nat.le_refl _⟩,
    (sibling_ranges run hx model noM hp hb).inside sub ⟨Nat.le_refl _, mb, Nat.le_refl _⟩⟩

end Pipeline.Surface.Tr.Fragment.Syntax

namespace Pipeline.Surface.Tr.Fragment.Syntax
open _root_.Surface

/-- The remaining statements and tail occupy the part of the function
after the preceding statement. The last child is always present. -/
def SuffixAt (d : Nat) (p : Span) (ss : List Stmt) (e : Expr) : Prop :=
  let children := ss.map fun
    | .let_ a t v sp => withinSpan sp ([pat a] ++ t.toList.map ty ++ [expression d v])
    | .require v sp => withinSpan sp [expression d v]
    | _ => none
  ∃ q hi, expression d e = some q ∧
    ordered p.lo (children ++ [some q]) = some hi ∧ hi ≤ p.hi

def Suffix (p : Span) (ss : List Stmt) (e : Expr) : Prop := SuffixAt 16 p ss e

theorem Placed.suffix {f : FnItem} (ok : Placed f) {ss e b} (shape : f.body = .mk ss e b) :
    ∃ p, Inside f.span p ∧ Suffix p ss e := by
  unfold Placed function at ok
  obtain ⟨_, run, inside⟩ := child ok (x := block (expression 16) f.body) (by simp)
  rw [shape] at run
  simp only [block,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨q,tail,_,_,ord⟩ := run
  obtain ⟨rfl,hi,visit,last⟩ := within_ok ord
  exact ⟨_,inside,q,hi,tail,visit,last⟩

theorem SuffixAt.letCons {d p a ann k v sp ss e}
    (ok : SuffixAt d p (.let_ a ann (.mk k v) sp :: ss) e) :
    Located p (.mk k v) ∧ ∃ r, Inside p r ∧ v.hi ≤ r.lo ∧ SuffixAt d r ss e := by
  obtain ⟨q,hi,tail,ord,last⟩ := ok
  obtain ⟨t,hit,start,len,rest⟩ := ordered_cons ord
  change withinSpan sp ([pat a] ++ ann.toList.map ty ++ [expression d (.mk k v)]) = some t at hit
  obtain ⟨u,got,sub⟩ := child hit (x := expression d (.mk k v)) (by simp)
  have stop := ordered_le rest
  have strict : t.hi < hi := by
    cases ss <;> obtain ⟨_,_,le,lt,more⟩ := ordered_cons rest <;>
      exact Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le lt (ordered_le more))
  have inside : Inside p t := ⟨start,len,Nat.le_trans stop last⟩
  refine ⟨⟨d,u,got,inside.trans sub⟩,⟨t.hi,hi⟩,⟨by dsimp; omega,strict,last⟩,?_,q,hi,tail,rest,Nat.le_refl _⟩
  rw [← child_span got] at sub
  exact sub.2.2

theorem SuffixAt.cons {d p a k v sp ss e}
    (ok : SuffixAt d p (.let_ a none (.mk k v) sp :: ss) e) :
    Located p (.mk k v) ∧ ∃ r, Inside p r ∧ v.hi ≤ r.lo ∧ SuffixAt d r ss e :=
  SuffixAt.letCons ok

theorem SuffixAt.nil {d p e} (ok : SuffixAt d p [] e) : Located p e := by
  obtain ⟨q,hi,tail,ord,last⟩ := ok
  obtain ⟨_,eq,start,len,rest⟩ := ordered_cons ord
  cases eq
  exact ⟨d,q,tail,start,len,Nat.le_trans (ordered_le rest) last⟩

theorem Suffix.cons {p a k v sp ss e}
    (ok : Suffix p (.let_ a none (.mk k v) sp :: ss) e) :
    Located p (.mk k v) ∧ ∃ r, Inside p r ∧ v.hi ≤ r.lo ∧ Suffix r ss e :=
  SuffixAt.cons ok

theorem Suffix.nil {p e} (ok : Suffix p [] e) : Located p e := SuffixAt.nil ok

private theorem ordered_last {xs : List (Option Span)} {lo q hi}
    (run : ordered lo (xs ++ [some q]) = some hi) : lo < hi ∧ hi = q.hi := by
  induction xs generalizing lo with
  | nil =>
    obtain ⟨_,hit,start,len,rest⟩ := ordered_cons run
    cases hit
    cases Option.some.inj rest
    exact ⟨Nat.lt_of_le_of_lt start len,rfl⟩
  | cons _ _ ih =>
    obtain ⟨_,_,start,len,rest⟩ := ordered_cons run
    obtain ⟨lt,eq⟩ := ih rest
    exact ⟨by omega,eq⟩

/-- The final child ends before the block closes. This separates the
block's own type write from every write made inside it. -/
theorem Located.suffix {outer ss e b sp}
    (ok : Located outer (.mk (.block (.mk ss e b)) sp)) :
    ∃ d r, Inside sp r ∧ r.hi < sp.hi ∧ SuffixAt d r ss e := by
  obtain ⟨d,p,eq,_⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expression] at eq
    obtain ⟨rfl,_⟩ := within_ok eq
    obtain ⟨_,run,inside⟩ := child eq (.head _)
    simp only [block,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨q,tail,_,guardOk,ord⟩ := run
    obtain ⟨rfl,hi,visit,_⟩ := within_ok ord
    obtain ⟨len,rfl⟩ := ordered_last visit
    have stop : q.hi < b.hi := by
      unfold guard at guardOk
      split at guardOk <;> first | assumption | contradiction
    have lt := Nat.lt_of_lt_of_le stop inside.2.2
    exact ⟨d,⟨b.lo,q.hi⟩,⟨inside.1,len,Nat.le_of_lt lt⟩,lt,q,_,tail,visit,Nat.le_refl _⟩

end Pipeline.Surface.Tr.Fragment.Syntax

namespace Pipeline.Surface.Tr.Fragment.Syntax
open _root_.Surface

/-- A guard finishes before every remaining statement and the tail. -/
theorem SuffixAt.require {d p k v sp ss e}
    (ok : SuffixAt d p (.require (.mk k v) sp :: ss) e) :
    Located p (.mk k v) ∧ ∃ r, Inside p r ∧ v.hi ≤ r.lo ∧ SuffixAt d r ss e := by
  obtain ⟨q,hi,tail,ord,last⟩ := ok
  obtain ⟨t,hit,start,len,rest⟩ := ordered_cons ord
  change withinSpan sp [expression d (.mk k v)] = some t at hit
  obtain ⟨u,got,sub⟩ := child hit (.head _)
  have strict : t.hi < hi := (ordered_last rest).1
  have inside : Inside p t := ⟨start,len,by omega⟩
  refine ⟨⟨d,u,got,inside.trans sub⟩,⟨t.hi,hi⟩,⟨by dsimp; omega,strict,last⟩,?_,q,hi,tail,rest,Nat.le_refl _⟩
  rw [← child_span got] at sub
  exact sub.2.2

end Pipeline.Surface.Tr.Fragment.Syntax

namespace Pipeline.Surface.Tr.Fragment.Syntax
open _root_.Surface

/-- The expression lemmas for predicates take a placed Boolean method
as a parameter. Only its owner, name and receiver enter the expression
environment. Supply the other fields after the original name span.
This parameter is never installed or checked as a declaration. -/
def guardSignature (x : Ident) : FnItem :=
  let a := x.span.hi
  let t : Span := ⟨a+4,a+8⟩
  ⟨false,.fn,x,some ⟨.move,a,a+4⟩,[],
    .mk (.path ⟨[⟨"Bool",t⟩],t⟩ []) t,
    .mk [] (.mk (.bool true) ⟨a+8,a+12⟩) ⟨a+8,a+13⟩,⟨x.span.lo,a+13⟩,[]⟩

theorem Placed.guardSignature {f : FnItem} (ok : Placed f) :
    Placed (Syntax.guardSignature f.name) := by
  unfold Placed function at ok
  obtain ⟨p,hit,_,lt,_⟩ := child ok (x := name f.name) (by simp)
  have eq : f.name.span = p := by
    unfold name at hit
    simp only [guard] at hit
    split at hit <;> first | exact Option.some.inj hit | contradiction
  subst p
  have b : name ⟨"Bool",f.name.span.hi+4,f.name.span.hi+8⟩ =
      some ⟨f.name.span.hi+4,f.name.span.hi+8⟩ := by
    simp [name,show identifier "Bool" = true by decide,show "Bool".utf8ByteSize = 4 by decide,guard]
  have len : f.name.span.lo < f.name.span.hi+13 := by omega
  simp [Placed,function,Syntax.guardSignature,block,expression,ty,path,b,hit,withinSpan,
    ordered,guard,len,lt]

end Pipeline.Surface.Tr.Fragment.Syntax

namespace Pipeline.Surface.Tr.Fragment.Syntax
open _root_.Surface

/-- Retain the depth used for the span check. In particular, a negative
literal visits its operand here even though type inference folds the pair. -/
def Visited (d : Nat) (e : Expr) : Prop := ∃ p, expression d e = some p

theorem Visited.pos {d e} (h : Visited d e) : 0 < d := by
  obtain ⟨_,run⟩ := h
  cases d <;> first | contradiction | exact Nat.succ_pos _

theorem Visited.unary {d op e sp} (h : Visited (d+1) (.mk (.unary op e) sp)) :
    Visited d e := by
  obtain ⟨_,run⟩ := h
  rw [expression] at run
  obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨_,hit⟩

theorem Visited.binary {d op l r sp} (h : Visited (d+1) (.mk (.binary op l r) sp)) :
    Visited d l ∧ Visited d r := by
  obtain ⟨_,run⟩ := h
  rw [expression] at run
  obtain ⟨_,left,_⟩ := child run (.head _)
  obtain ⟨_,right,_⟩ := child run (.tail _ (.head _))
  exact ⟨⟨_,left⟩,⟨_,right⟩⟩

theorem Visited.tail {d ss e b sp} (h : Visited (d+1) (.mk (.block (.mk ss e b)) sp)) :
    Visited d e := by
  obtain ⟨_,run⟩ := h
  rw [expression] at run
  obtain ⟨_,inside,_⟩ := child run (.head _)
  simp only [block,Option.bind_eq_bind,Option.bind_eq_some_iff] at inside
  exact ⟨_,inside.choose_spec.1⟩

theorem Visited.line {d ss e b sp} (h : Visited (d+1) (.mk (.block (.mk ss e b)) sp)) :
    Inside sp b ∧ SuffixAt d b ss e := by
  obtain ⟨_,run⟩ := h
  rw [expression] at run
  obtain ⟨rfl,_⟩ := within_ok run
  obtain ⟨_,inside,sub⟩ := child run (.head _)
  simp only [block,Option.bind_eq_bind,Option.bind_eq_some_iff] at inside
  obtain ⟨q,tail,_,_,ord⟩ := inside
  obtain ⟨rfl,_,visit,last⟩ := within_ok ord
  exact ⟨sub,q,_,tail,visit,last⟩

theorem SuffixAt.binding {d x p patSp ann v stmt ss e b}
    (h : SuffixAt d b (.let_ (.mk (.path ⟨[x],p⟩) patSp) ann v stmt :: ss) e) :
    x.text ≠ "self" ∧ Visited d v := by
  obtain ⟨_,_,_,order,_⟩ := h
  obtain ⟨_,first,_⟩ := ordered_cons order
  obtain ⟨_,hit,_⟩ := child first (x := expression d v) (by simp)
  refine ⟨?_,_,hit⟩
  obtain ⟨_,hp,_⟩ := child first (.head _)
  simp only [pat] at hp
  obtain ⟨_,ok,_⟩ := child hp (.head _)
  simp only [path, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,valid⟩ := ok
  obtain ⟨_,nameOk,_⟩ := child valid (.head _)
  intro bad
  simp [name,bad,show identifier "self" = false by decide,guard,failure] at nameOk

theorem SuffixAt.visited {d p c sp ss e} (h : SuffixAt d p (.require c sp :: ss) e) :
    Visited d c := by
  obtain ⟨_,_,_,ord,_⟩ := h
  obtain ⟨t,hit,_⟩ := ordered_cons ord
  change withinSpan sp [expression d c] = some t at hit
  obtain ⟨_,got,_⟩ := child hit (.head _)
  exact ⟨_,got⟩

end Pipeline.Surface.Tr.Fragment.Syntax
