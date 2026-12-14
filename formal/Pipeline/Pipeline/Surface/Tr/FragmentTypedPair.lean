import Pipeline.Surface.Tr.FragmentTypedSide
import Pipeline.Surface.Tr.FragmentScopePair

/-! # Experimental F0019 / #248, lexical probes and exact sibling order -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain
open _root_.Surface _root_.Surface.Check Syntax Variant
open Mixed (within)

def orderPair (l r : SExpr) (ps : List Mark) :=
  let xs := ordered (ps.take (width l))
  let ys := ordered (ps.drop (width l))
  if rhsFirst 15 l r then ys ++ xs else xs ++ ys

def close (base : St) (h : Header) (l r : SExpr) (sp : Span) : Finish := fun ps st =>
  saveType (replay base h (orderPair l r ps) st) (headerKey h) sp .bool

theorem framed_close (base h l r sp) : Framed (close base h l r sp) := by
  constructor
  · intro ps sc st
    rw [close,close,replay_scope]
    unfold saveType IntLet.inScope
    simp only
    split <;> rfl
  · intro ps st
    rw [close]
    unfold saveType
    split <;> exact (framed base h).body _ _

variable {base st : St} {p sp : Span} {s : Schema} {h : Header} {ρ : Env} {ps xs ys : List Mark}
  {o : String} {i j d : Nat} {l r : SExpr}

theorem order_split (x : Operand s ρ o (rhsFirst 15 l r) l xs i) (ys : List Mark) :
    orderPair l r (xs ++ ys) = if rhsFirst 15 l r then ordered ys ++ ordered xs
      else ordered xs ++ ordered ys := by
  simp only [orderPair,← x.length,List.take_left,List.drop_left]

/-- The second sibling sees precisely the incoming scope, with both
hits and misses. Only the first sibling's recordings have changed. -/
theorem two (first : Operand s ρ o false l xs i) (second : Operand s ρ o true r ys j)
    (x : Located sp l) (y : Located sp r) (sep : Variant.Apart l.sp r.sp)
    (lx : ∀ q, Inside l.sp q → q ≠ sp) (ry : ∀ q, Inside r.sp q → q ≠ sp)
    (a : Context base s h ρ sp st) (fuel : 6 * max i j ≤ d) :
    let t := replay base h (ordered xs) st
    let z := replay base h (ordered xs ++ ordered ys) st
    Entries false d (eid base o) l st t ∧ Entries true d (eid base o) r t z ∧ Owner base o ∧
    Frame sp st z ∧ Basis s z ∧ Kept base h l.sp z xs ∧ Kept base h r.sp z ys ∧ SameAt st z sp := by
  have res := Scoped.two first.scoped second.scoped x y sep lx ry a fuel
  simp only [first.writes_eq,second.writes_eq] at res
  exact res

theorem pair (left : Operand s ρ o (rhsFirst 15 l r) l xs i)
    (right : Operand s ρ o (!rhsFirst 15 l r) r ys j)
    (pos : Located p (.mk (.binary .eq l r) sp))
    (a : Context base s h ρ sp st) (fuel : 6 * max i j ≤ d) :
    let t := replay base h (orderPair l r (xs ++ ys)) st
    (pairAt (d+8) l r).run st =
      .ok (({ty := .def_ (eid base o)},{ty := .def_ (eid base o)}),t) ∧
    Owner base o ∧ Frame sp st t ∧ Basis s t ∧
    Kept base h l.sp t xs ∧ Kept base h r.sp t ys ∧ SameAt st t sp := by
  have res := Scoped.pair left.scoped right.scoped pos a fuel
  simp only [Scoped.order_split left.scoped,left.writes_eq,right.writes_eq] at res
  rw [order_split left]
  exact res

theorem compared (base s h o l r sp) :
    Terminal base s h o (Equal s l r o) (.mk (.binary .eq l r) sp)
      (some .bool) .bool (close base h l r sp) := by
  rintro ρ ps n p st d ⟨xs,ys,i,j,left,right,rfl,rfl⟩ pos a fuel
  obtain ⟨k,rfl⟩ : ∃ k, d = k+6 := ⟨d-6,by omega⟩
  obtain ⟨run,own,frame,b,lhs,rhs,same⟩ := pair left right pos a (d := k) (by omega)
  have here : Inside sp sp := pos.tight.span
  have slot := a.slot here frame same
  obtain ⟨basis,root⟩ := Deep.saved b slot .bool
  have f := type_frame (replay base h (orderPair l r (xs ++ ys)) st) here (headerKey h) .bool
  refine ⟨bool_of_pair run slot,own,root,frame.trans f,basis,?_⟩
  intro last keep m mem
  obtain ⟨x,y,lx,ry⟩ := children pos
  -- The Boolean write must miss every operand site, even with shared endpoints.
  rcases List.mem_append.mp mem with hit | hit
  · exact lhs ((keep.restrict (within x)).before f.types (fun q i =>
      SameAt.type_other _ (lx q i) _ _)) m hit
  · exact rhs ((keep.restrict (within y)).before f.types (fun q i =>
      SameAt.type_other _ (ry q i) _ _)) m hit

end Pipeline.Surface.Tr.Fragment.TypedChain
