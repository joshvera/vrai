import Pipeline.Surface.Tr.FragmentAndReads
import Pipeline.Surface.Tr.FragmentBoolTreeTr

/-! # Experimental F0019 / #248, translation visits the original conjunction tree -/

namespace Pipeline.Surface.Tr.Fragment.BoolFormula
open _root_.Surface _root_.Surface.Check TypedTLA
open BoolTree (atBool finish predicate_of_term)

variable {e : _root_.Surface.Expr} {ps qs : List Span} {n : Nat} {cx : Cx}

private theorem within {outer} (ok : Syntax.Located outer e) : Syntax.Inside outer e.sp := by
  cases e
  exact ok.span

private theorem operands {outer op l r sp}
    (ok : Syntax.Located outer (.mk (.binary op l r) sp)) :
    Syntax.Located outer l ∧ Syntax.Located outer r := by
  cases l
  cases r
  exact ⟨ok.binary.1,ok.binary.2.1⟩

/-- The checker flattens the left spine. The translator instead reads
both operands at every binary node, including intermediate conjunctions. -/
theorem translate (tree : BoolFormula e ps qs n) (plain : NamedLt.Plain cx.st)
    {outer} (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      tr fuel .empty (Pipeline.Model.selfTy .int) cx e = .ok ⟨.bool,t⟩ := by
  induction tree generalizing fuel with
  | lit b =>
    cases fuel with
    | zero => contradiction
    | succ =>
      refine ⟨Tm.boolLit b, ?_⟩
      rw [tr, plain.want]; rfl
  | neg _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2 := ⟨fuel-2, by omega⟩
    obtain ⟨t,term⟩ := ih ok.unary d (by omega)
    refine ⟨Tm.not t, ?_⟩
    rw [tr, plain.want]; simp only [atBool term]; rfl
  | group _ _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2 := ⟨fuel-2, by omega⟩
    obtain ⟨t,term⟩ := ih ok.group d (by omega)
    refine ⟨t, ?_⟩
    rw [tr, plain.want]
    simp only [trBlock, term]
  | @equal l r _ _ _ _ _ _ _ _ _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+3 := ⟨fuel-3, by omega⟩
    obtain ⟨left,right⟩ := operands ok
    obtain ⟨x,lhs⟩ := il left (d+1) (by omega)
    obtain ⟨y,rhs⟩ := ir right d (by omega)
    refine ⟨Tm.eq x y, ?_⟩
    rw [tr, plain.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) cx .eq l r = _
    rw [trBinary]
    simp only [safe _ (within left), safe _ (within right), lhs, Bind.bind, Except.bind, atBool rhs]
    rfl
  | @conj l r _ _ _ _ _ _ _ _ _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+3 := ⟨fuel-3, by omega⟩
    obtain ⟨left,right⟩ := operands ok
    obtain ⟨x,lhs⟩ := il left d (by omega)
    obtain ⟨y,rhs⟩ := ir right d (by omega)
    refine ⟨Tm.and x y, ?_⟩
    rw [tr, plain.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) cx .and l r = _
    rw [trBinary]
    simp only [safe _ (within left), safe _ (within right), atBool lhs, atBool rhs]
    rfl

theorem predicate {s id h hs st outer last}
    (tree : BoolFormula e ps qs n) (ready : LoopReady s id (h :: hs) st)
    (shape : h.2.body = .mk [] e outer)
    (body : Positions.BodyAt h (finish ps id h st) last)
    (plain : NamedLt.Plain last) (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  have depth := (tree.inputs shape input).2
  have no : NamedLt.Plain (NamedLt.bound h last).st := by
    rw [show (NamedLt.bound h last).st = last from (Witness.Action.context_frame true h last).1]
    exact plain
  obtain ⟨t,term⟩ := tree.translate no (placed.tail shape)
    (fun _ => no_bv ready body) 998 (by omega)
  exact ⟨t, predicate_of_term sig shape plain arity term⟩

end Pipeline.Surface.Tr.Fragment.BoolFormula
