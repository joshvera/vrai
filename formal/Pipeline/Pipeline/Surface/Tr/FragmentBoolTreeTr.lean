import Pipeline.Surface.Tr.FragmentBoolTreeReads

/-! # Experimental F0019 / #248, translating branching Boolean expressions -/

namespace Pipeline.Surface.Tr.Fragment.BoolTree
open _root_.Surface _root_.Surface.Check TypedTLA Inventory

variable {e : _root_.Surface.Expr} {ps : List Span} {n : Nat} {cx : Cx}

theorem root (tree : BoolTree e ps n) : e.sp ∈ ps := by
  cases tree <;> exact .head _

theorem atBool {d : Nat} {t : Tm .empty (Pipeline.Model.selfTy .int) .bool}
    (run : tr d .empty (Pipeline.Model.selfTy .int) cx e = .ok ⟨.bool,t⟩) :
    trAt (d+1) .empty (Pipeline.Model.selfTy .int) cx .bool e = .ok t := by
  rw [trAt.eq_def]
  change (do let v ← tr d .empty (Pipeline.Model.selfTy .int) cx e
             v.at .bool "an expression") = _
  rw [run]; rfl

/-- Equality translates the left operand with tr, the right with trAt.
The two recorded operand types rule out the bit-vector branch. -/
theorem translate (tree : BoolTree e ps n) (plain : NamedLt.Plain cx.st)
    (reads : ∀ p ∈ ps, cx.tyAtRec cx.unit p = some .bool)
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
    obtain ⟨t,term⟩ := ih (List.forall_mem_cons.mp reads).2 d (by omega)
    refine ⟨Tm.not t, ?_⟩
    rw [tr, plain.want]; simp only [atBool term]; rfl
  | group _ _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2 := ⟨fuel-2, by omega⟩
    obtain ⟨t,term⟩ := ih (List.forall_mem_cons.mp reads).2 d (by omega)
    refine ⟨t, ?_⟩
    rw [tr, plain.want]
    simp only [trBlock, term]
  | @equal l r ls rs a b sp left right il ir =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+3 := ⟨fuel-3, by omega⟩
    obtain ⟨sr,sl⟩ := List.forall_mem_append.mp (List.forall_mem_cons.mp reads).2
    have bl : bvAt cx l.sp = none := by rw [bvAt, sl _ left.root]; rfl
    have br : bvAt cx r.sp = none := by rw [bvAt, sr _ right.root]; rfl
    obtain ⟨x,lhs⟩ := il sl (d+1) (by omega)
    obtain ⟨y,rhs⟩ := ir sr d (by omega)
    refine ⟨Tm.eq x y, ?_⟩
    rw [tr, plain.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) cx .eq l r = _
    rw [trBinary]
    simp only [bl, br, lhs, Bind.bind, Except.bind, atBool rhs]
    rfl

theorem predicate_of_term {s id h outer last}
    (sig : Signature s h) (shape : h.2.body = .mk [] e outer)
    (plain : NamedLt.Plain last) (arity : parameterTypes id h.2 = [.def_ id])
    {t : Tm .empty (Pipeline.Model.selfTy .int) .bool}
    (term : tr 998 .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.bool,t⟩) :
    statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  have count : h.2.selfParam.toList.length + h.2.params.length = 1 := by
    have params := sig.2.2
    unfold Params at params
    split at params
    · rename_i absent empty
      simp [parameterTypes, absent, empty] at arity
    · rename_i self empty
      rw [self, empty]; rfl
    · rename_i _ _ _ absent one
      rw [absent, one]; rfl
    · contradiction
  have checked : (NamedLt.context h last).checkedState h.2 = .ok (NamedLt.bound h last) := by
    simp only [Cx.checkedState, NamedLt.context, plain.effects]; rfl
  unfold NamedLt.context at checked
  simp only [statePredFn, count, beq_self_eq_true, ↓reduceIte, shape, checked, Bind.bind, Except.bind]
  exact Capture.pred_block 998 term

theorem predicate {s id h hs st outer last}
    (tree : BoolTree e ps n) (ready : LoopReady s id (h :: hs) st)
    (shape : h.2.body = .mk [] e outer)
    (body : Positions.BodyAt h (finish ps id h st) last)
    (plain : NamedLt.Plain last) (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  obtain ⟨_,input,sig,_⟩ := ready.inputs h (.head _)
  have depth := (tree.inputs shape input).2
  have no : NamedLt.Plain (NamedLt.bound h last).st := by
    rw [show (NamedLt.bound h last).st = last from (Witness.Action.context_frame true h last).1]
    exact plain
  obtain ⟨t,term⟩ := tree.translate no (tree.recorded shape ready body) 998 (by omega)
  exact ⟨t, predicate_of_term sig shape plain arity term⟩

end Pipeline.Surface.Tr.Fragment.BoolTree
