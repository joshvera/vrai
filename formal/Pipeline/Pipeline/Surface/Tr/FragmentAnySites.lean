import Pipeline.Surface.Tr.FragmentAny

/-! Experimental F0019 / #248. Recover the coordinates of each alternative
from the same ordered span walk that establishes source validity. -/

namespace Pipeline.Surface.Tr.Fragment.Syntax
open _root_.Surface

private theorem widen_location {p q : Span} {e : _root_.Surface.Expr}
    (h : Located p e) (left : q.lo ≤ p.lo) (right : p.hi ≤ q.hi) : Located q e := by
  obtain ⟨d, s, hit, a, b, c⟩ := h
  exact ⟨d, s, hit, Nat.le_trans left a, b, Nat.le_trans c right⟩

-- The start of the suffix is the end returned for its predecessor.
-- Induct on the original indices, without sorting or erasing duplicates.
private theorem arm_ranges {α : Type} (kind : α → ExprKind) (site : α → Span)
    {scan : Nat → List (Option Span) → Option Nat} {visit : _root_.Surface.Expr → Option Span}
    (nil : ∀ lo, scan lo [] = some lo)
    (miss : ∀ lo rest, scan lo (none :: rest) = none)
    (step : ∀ lo s rest, scan lo (some s :: rest) = (do
      guard (lo ≤ s.lo && s.lo < s.hi)
      scan s.hi rest))
    (locate : ∀ e s, visit e = some s → s.lo < s.hi → Located s e)
    {lo hi : Nat} {xs : List α}
    (run : scan lo ((xs.map fun x => _root_.Surface.Expr.mk (kind x) (site x)).map visit) = some hi) :
    lo ≤ hi ∧ (∀ x ∈ xs, Located ⟨lo, hi⟩ (.mk (kind x) (site x))) ∧
      xs.Pairwise (fun x y => (site x).hi ≤ (site y).lo) := by
  induction xs generalizing lo with
  | nil =>
    rw [List.map_nil, List.map_nil, nil] at run
    refine ⟨Nat.le_of_eq (Option.some.inj run), ⟨?_, List.Pairwise.nil⟩⟩
    intro x mem
    cases mem
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons] at run
    cases hit : visit (.mk (kind x) (site x)) with
    | none => rw [hit, miss] at run; contradiction
    | some s =>
      rw [hit, step] at run
      unfold guard at run
      split at run <;> try contradiction
      rename_i test
      have bounds : lo ≤ s.lo ∧ s.lo < s.hi := by simpa using test
      have head := locate _ _ hit bounds.2
      obtain ⟨stop, tail, pairs⟩ := ih run
      have lower := Nat.le_trans bounds.1 (Nat.le_of_lt bounds.2)
      refine ⟨Nat.le_trans lower stop, List.forall_mem_cons.mpr
        ⟨widen_location head bounds.1 stop, ?_⟩, List.pairwise_cons.mpr ⟨?_, pairs⟩⟩
      · intro y mem
        exact widen_location (tail y mem) lower (Nat.le_refl _)
      · intro y mem
        exact Nat.le_trans head.span.2.2 (tail y mem).span.1

/-- Invert an arbitrary binder-free choice. Neither the shape of each
arm nor the number of arms is restricted by this location lemma. -/
theorem Located.any_arms {α : Type} (kind : α → ExprKind) (site : α → Span)
    {outer p : Span} {xs : List α}
    (ok : Located outer (.mk (.any [] (.arms (xs.map fun x => .mk (kind x) (site x)))) p)) :
    (∀ x ∈ xs, Located p (.mk (kind x) (site x))) ∧
    xs.Pairwise (fun x y => (site x).hi ≤ (site y).lo) := by
  obtain ⟨d, q, run, _⟩ := ok
  cases d with
  | zero => contradiction
  | succ d =>
    -- Expose only the choice branch of Located. Match the actual fold
    -- and child visit in its first bind, then check their equations.
    change ((do
      let last ← (_ : Option Nat)
      guard (last < p.hi)
      return p) : Option Span) = some q at run
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨last, read, _, test, _⟩ := run
    have cap : last < p.hi := by
      unfold guard at test
      split at test <;> first | assumption | contradiction
    have bounds : p.lo + 1 ≤ last ∧
        (∀ x ∈ xs, Located ⟨p.lo + 1, last⟩ (.mk (kind x) (site x))) ∧
        xs.Pairwise (fun x y => (site x).hi ≤ (site y).lo) := by
      revert read
      apply arm_ranges kind site
      · intro lo; rfl
      · intro lo rest; rfl
      · intro lo s rest; rfl
      · intro e s hit len
        exact ⟨d, s, hit, Nat.le_refl _, len, Nat.le_refl _⟩
    exact ⟨fun x mem => widen_location (bounds.2.1 x mem) (Nat.le_succ _) (Nat.le_of_lt cap), bounds.2.2⟩

end Pipeline.Surface.Tr.Fragment.Syntax

namespace Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
open _root_.Surface

private def literalKind (r : IntRecord) : ExprKind :=
  .struct ⟨[r.owner], r.path⟩ [] [(r.field, some (.mk (.int r.value) r.inner))] none

theorem sites_of_location {outer sp : Span} {rs : List IntRecord}
    (ok : Syntax.Located outer (choice rs sp)) : Sites sp rs := by
  obtain ⟨each, order⟩ := Syntax.Located.any_arms literalKind IntRecord.outer
    (outer := outer) (p := sp) (xs := rs) ok
  refine ⟨?_, order⟩
  intro r mem
  have child := each r mem
  unfold literalKind at child
  exact ⟨child.span, child.tight.one_field⟩

theorem sites_of_valid {g : Graph} {m : String} {src : Source} {outer sp : Span}
    {rs : List IntRecord} (valid : Valid g m src)
    (body : src.next.decl.body = .mk [] (choice rs sp) outer) : Sites sp rs := by
  obtain ⟨_, _, n, _, _, hf, mem, _⟩ := selected_headers valid
  have placed := (header_ranges valid.2.1 hf).1 (n, src.next.decl) mem
  exact sites_of_location (placed.tail body)

/-- The selected body and independent validity supply all source locations.
Retain the reviewed translation, typing, exact requests, action and writes. -/
theorem complete_of_valid {g : Graph} {m : String} {src : Source} {sp outer : Span}
    {first : IntRecord} {rest : List IntRecord}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    (allow : Predicate src.constraint.decl.body) (inv : Predicate src.invariant.decl.body)
    (shape : src.next.decl.body = .mk [] (choice (first::rest) sp) outer) :
    ∃ n last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      t.model.M.next = action (first::rest) ∧
      CompareGuards.Recorded src.layout (n,src.next.decl) (marks (first::rest)) last :=
  complete v init allow inv shape (sites_of_valid v shape)

end Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
