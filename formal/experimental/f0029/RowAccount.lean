import Provider

/-! A reference-cost and recording projection from M1 evidence. It does
not run either checker or read historical tables. Its reference comparisons
are executable controls, not a general equivalence theorem. -/
namespace F0029.Raw.Account
open Surface Slice

def pos : Expr → Span | .mk _ s => s

structure Visit where
  depth : Nat
  order : List Span
  deriving Inhabited

/-- Keep the local type of each row and the common core layout. The
reference stamps the outer type even on a more specific suffix. -/
structure Row (shape : Shape) where
  span : Span
  localType : Ty
  layout : localType.shape = shape
  test : Visit
  arm : Visit
  deferred : Bool

structure Chain (shape : Shape) where
  rows : List (Row shape)
  last : Visit

def Chain.checkDepth (c : Chain shape) : Nat :=
  c.rows.foldr (fun r d => max r.test.depth (max (r.arm.depth + 1) d)) c.last.depth + 4

def ordinary (rows : List (Row shape)) (last : List Span) :=
  rows.foldr (fun r tail => r.test.order ++ r.arm.order ++ tail) last

/-- A later seed precedes even the first guard. Resume from the first
row and skip the seeded arm when its original position is reached. -/
def seeded : List (Row shape) → List Span → List Span × List Span
  | [], last => (last, [])
  | r :: rest, last =>
    if r.deferred then
      let (seed, tail) := seeded rest last
      (seed, r.test.order ++ r.arm.order ++ tail)
    else (r.arm.order, r.test.order ++ ordinary rest last)

def Chain.order (c : Chain shape) : List Span :=
  match c.rows with
  | [] => c.last.order
  | r :: rest =>
    if r.deferred then
      let (seed, tail) := seeded rest c.last.order
      seed ++ r.test.order ++ r.arm.order ++ tail
    else ordinary c.rows c.last.order

-- Compare visit multisets, including multiplicity at repeated spans.
private theorem moveSeed (seed before after_ : List Span) :
    (seed ++ (before ++ after_)).Perm (before ++ (seed ++ after_)) := by
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := seed)
    (l₂ := before)).append_right after_

theorem seeded_perm (rows : List (Row shape)) (last : List Span) :
    ((seeded rows last).1 ++ (seeded rows last).2).Perm (ordinary rows last) := by
  induction rows with
  | nil => simp [seeded, ordinary]
  | cons r rest ih =>
    by_cases h : r.deferred = true
    · simp only [seeded, h, ite_true]
      apply (moveSeed _ (r.test.order ++ r.arm.order) _).trans
      exact ih.append_left _
    · simpa [seeded, h, ordinary, List.append_assoc] using
        moveSeed r.arm.order r.test.order (ordinary rest last)

theorem Chain.order_perm (c : Chain shape) :
    c.order.Perm (ordinary c.rows c.last.order) := by
  cases c with
  | mk rows last =>
    cases rows with
    | nil => exact List.Perm.refl _
    | cons r rest =>
      by_cases h : r.deferred = true
      · simp only [Chain.order, h, ite_true, List.append_assoc]
        simpa only [seeded, h, ite_true, List.append_assoc] using
          seeded_perm (r :: rest) last.order
      · simp [Chain.order, h]

structure Summary (t : Ty) where
  check : Visit
  tr : Nat
  chain : Option (Chain t.shape) := none
  peeled : Option Visit := none
  conversions : List Span := []

def Summary.asElse (a : Summary t) : Chain t.shape :=
  a.chain.getD ⟨[], a.peeled.getD a.check⟩

def stamps (a : Summary t) : List (Span × Ty × Ty) :=
  a.asElse.rows.map fun r => (r.span, r.localType, t)

theorem stamp_layout (a : Summary t) (hit : (p, u, v) ∈ stamps a) : u.shape = v.shape := by
  obtain ⟨r, _, eq⟩ := List.mem_map.mp hit
  cases eq
  exact r.layout

def isLater : Order w a u v wa wb → Bool
  | .first _ => false
  | .later _ => true

def row (s : Span) (g : Summary (.scalar .bool)) (a : Summary u) (b : Summary v)
    (later : Bool) (layout : v.shape = t.shape) : Summary t :=
  let tail : Chain t.shape := layout ▸ b.asElse
  let chain : Chain t.shape :=
    ⟨⟨s, t, rfl, g.check, a.check, later⟩ :: tail.rows, tail.last⟩
  -- tr calls trAt on guard and else, trBlockAt then trBlock on the arm.
  let fuel := 1 + max (1 + g.tr) (max (2 + a.tr) (1 + b.tr))
  ⟨⟨chain.checkDepth, chain.order ++ [s]⟩, fuel, some chain, none,
    g.conversions ++ a.conversions ++ b.conversions⟩

/-- Positions refer to the raw expressions. A naked final empty block
is stripped by ifExprAt but the translator still pays for the wrapper.
Only an actual narrowing mark costs a second tr at its own site. -/
def account {Γ w e t} (c : Checked Γ w e t) : Summary t :=
  let s := pos e
  match c with
  | .int .. | .bool .. | .nat .. => { check := ⟨3,[s]⟩, tr := 1 }
  | @Checked.neg _ _ _ p _ .. => { check := ⟨6,[p,s]⟩, tr := 1 }
  | @Checked.negZero _ p _ => { check := ⟨6,[p,s]⟩, tr := 2, conversions := [s] }
  | .localVar .. => { check := ⟨4,[s]⟩, tr := 2 }
  | .narrow .. => { check := ⟨4,[s]⟩, tr := 3, conversions := [s] }
  | .nil => { check := ⟨3,[s]⟩, tr := 2 }
  | @Checked.one _ _ p _ .. => { check := ⟨7,[p,s]⟩, tr := 4 }
  | .block child =>
    let b := account child
    { check := ⟨4 + b.check.depth, b.check.order ++ [s]⟩, tr := 2 + b.tr, peeled := some b.check,
        conversions := b.conversions }
  | .bind _ rhs body =>
    let a := account rhs
    let b := account body
    { check := ⟨4 + max a.check.depth b.check.depth, a.check.order ++ b.check.order ++ [s]⟩,
      tr := 3 + max a.tr b.tr, conversions := a.conversions ++ b.conversions }
  | .same g a b o | .left g a b o | .right g a b o =>
    row s (account g) (account a) (account b) (isLater o) rfl

#print axioms moveSeed

end F0029.Raw.Account
