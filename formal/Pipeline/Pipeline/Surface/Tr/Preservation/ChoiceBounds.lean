import Pipeline.Surface.Tr.Preservation.ChoiceBridge

/-! # Experimental F0019 / #249, bounds from the selected source action

For the general span-indexed Arms relation, recover the signed literal
bounds and the observation depth from independent source inference.
No witness-file layout or checker run is needed for the bounds.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.ChoiceBridge
open _root_.Surface TypedTLA
open Cases.ReceiverSafety.Flat.Recursive.GuardedChoiceEvents

variable {s : Schema} {method action : Bool} {ρ : Env} {d : Nat}
  {want : Option SortTy} {t : Typed} {xs : List SExpr}

private def Inputs (s : Schema) (method : Bool) (ρ : Env) (d : Nat) (es : List SExpr) :=
  ∀ e ∈ es, ∃ u, expr s method d ρ true (some .state) e = some u

private theorem choices {sp}
    (run : expr s method (d+1) ρ action want (.mk (.any [] (.arms xs)) sp) = some t) :
    Inputs s method ρ d xs := by
  rw [expr] at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,_,_,branches,_⟩ := run
  intro e mem
  obtain ⟨_,hit⟩ := each_success branches e mem
  obtain ⟨u,ok,_⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨u,ok⟩

private theorem payload {l h e}
    (run : expr s method d ρ true (some .state) (Witness.ret l h e) = some t) :
    ∃ k ty u, d = k+1 ∧ expr s method k ρ false (some ty) e = some u := by
  cases d with
  | zero => contradiction
  | succ k =>
    unfold Witness.ret at run
    rw [expr] at run
    simp only [record,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,_,_,_,_,_,fields,_⟩ := run
    obtain ⟨_,hit⟩ := each_success fields _ (.head _)
    obtain ⟨ty,_,value⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨u,ok,_⟩ := Option.bind_eq_some_iff.mp value
    exact ⟨k,ty,u,rfl,ok⟩

private theorem literal_bound {v p}
    (run : expr s method d ρ false want (lit v p) = some t) :
    inI64b v = true ∧ 1 ≤ d := by
  cases d with
  | zero => contradiction
  | succ k =>
    rw [lit,expr] at run
    change (do guard (i64 v); return ⟨.int,leaf⟩ : Option Typed) = some t at run
    refine ⟨?_,Nat.succ_le_succ (Nat.zero_le _)⟩
    change i64 v = true
    cases fit : i64 v
    · rw [fit] at run
      contradiction
    · rfl

private theorem operands {op : _root_.Surface.BinaryOp} {l r sp}
    (ordinary : (op == .eq) = false)
    (run : expr s method (d+1) ρ false want (.mk (.binary op l r) sp) = some t) :
    ∃ u v, expr s method d ρ false none l = some u ∧
      expr s method d ρ false (some u.ty) r = some v := by
  rw [expr] at run
  simp only [ordinary,Bool.false_and,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨u,left,v,right,_⟩ := run
  exact ⟨u,v,left,right⟩

private theorem shift_bound {lo q p a}
    (run : expr s method d ρ false want (plus lo q p a) = some t) :
    inI64b q = true ∧ 1 ≤ d := by
  cases d with
  | zero => contradiction
  | succ k =>
    unfold plus at run
    obtain ⟨_,_,_,rhs⟩ := operands (op := .add) rfl run
    exact ⟨(literal_bound rhs).1,Nat.succ_le_succ (Nat.zero_le _)⟩

/-- A guarded block spends one descent entering the block and another
entering the tail choice. Both operands are checked even if the guard
will be false for the particular receiver used at evaluation time. -/
private theorem guarded_inputs {lo q p a b z sp r i j}
    (run : expr s method d ρ true (some .state)
      (gatedArm (.mk (.binary .lt (plus lo q p a) (lit b z)) sp) xs r i j) = some t) :
    ∃ k locals, d = k+2 ∧ inI64b q = true ∧ inI64b b = true ∧ Inputs s method locals k xs := by
  cases d with
  | zero => contradiction
  | succ k =>
    rw [gatedArm,expr] at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨_,blockOk,_⟩ := run
    simp only [block,List.forIn_cons,pure,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.some.injEq] at blockOk
    obtain ⟨final,⟨_,⟨_,_,_,test,_⟩,_⟩,_,tail,_⟩ := blockOk
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨_,_,sum,bound⟩ := operands (op := .lt) rfl test
      exact ⟨k,final.1,rfl,(shift_bound sum).1,(literal_bound bound).1,choices tail⟩

variable {cx : Cx} {id : Nat} {tree : LabelTree}

private theorem bounds (form : Arms cx id xs tree) (inputs : Inputs s method ρ d xs) :
    tree.Fits ∧ 2 * tree.height + 2 ≤ d := by
  induction form generalizing ρ d with
  | literal v _ _ =>
    obtain ⟨_,read⟩ := inputs _ (.head _)
    obtain ⟨_,_,_,eq,value⟩ := payload read
    obtain ⟨fit,depth⟩ := literal_bound value
    rw [LabelTree.Fits,LabelTree.height]
    exact ⟨List.forall_mem_singleton.mpr fit,by omega⟩
  | shift q _ _ =>
    obtain ⟨_,read⟩ := inputs _ (.head _)
    obtain ⟨_,_,_,eq,value⟩ := payload read
    obtain ⟨fit,depth⟩ := shift_bound value
    rw [LabelTree.Fits,LabelTree.height]
    exact ⟨List.forall_mem_singleton.mpr fit,by omega⟩
  | guard q b _ _ _ _ ih =>
    obtain ⟨_,read⟩ := inputs _ (.head _)
    obtain ⟨_,_,eq,offset,bound,child⟩ := guarded_inputs read
    obtain ⟨fit,depth⟩ := ih child
    rw [LabelTree.Fits,LabelTree.height]
    exact ⟨⟨offset,bound,fit⟩,by omega⟩
  | siblings _ _ left right =>
    obtain ⟨first,last⟩ := List.forall_mem_append.mp inputs
    obtain ⟨a,h⟩ := left first
    obtain ⟨b,k⟩ := right last
    rw [LabelTree.Fits,LabelTree.height]
    exact ⟨⟨a,b⟩,by omega⟩

variable {g : Graph} {m : String} {src : Source} {sp outer : Span}

/-- Use the actual selected header. Of sixteen descents, the outer
choice consumes one and every return needs at least two. -/
theorem Arms.valid_bounds (form : Arms cx id xs tree) (valid : Valid g m src)
    (shape : src.next.decl.body = .mk [] (.mk (.any [] (.arms xs)) sp) outer) :
    tree.Fits ∧ tree.height ≤ 6 := by
  obtain ⟨_,_,_,_,_,file,member,_⟩ := Reuse.selected_headers valid
  obtain ⟨_,run,_⟩ := body_inputs valid file _ member
  dsimp only at run
  rw [shape] at run
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at run
  obtain ⟨_,hit,_⟩ := run
  obtain ⟨fit,limit⟩ := bounds form (choices (d := 15) hit)
  exact ⟨fit,by omega⟩

/-- Uniform observation at the source choice depth. Neither the observation
budget nor the translation budget is a caller obligation. -/
theorem translate_preserves_of_valid {st : Check.St}
    (valid : Valid g m src) (recv : src.next.decl.selfParam.isSome = true)
    (shape : src.next.decl.body = .mk [] (.mk (.any [] (.arms xs)) sp) outer)
    (layout : Layout (context src.next st) id) (form : Arms (context src.next st) id xs tree) :
    ∃ a : Step, stepActOf st .int src.next.resolved env true = .ok a ∧ a.a = .any tree.arms ∧
      ∀ (c : Cfg), c.ints = .checked64 → ∀ (n : Int) (below : Nat → List Action → List Event),
        let η := Model.env (.int n)
        let labels := tree.labels n
        let events := layers c η below 7 15 tree.arms
        let result := evalActionM c η a.a
        events = labels.map mark ∧ collect events = result ∧
        result = ((labels.filter inI64b).map Val.int, labels.any fun i => !inI64b i) := by
  obtain ⟨fit,height⟩ := form.valid_bounds valid shape
  obtain ⟨a,hit,body,observe⟩ := translate_preserves recv shape layout form (by omega) fit
  exact ⟨a,hit,body,fun c mode n below => observe c mode n below 6 15 height (by omega)⟩

end Pipeline.Surface.Tr.Fragment.Preservation.ChoiceBridge
