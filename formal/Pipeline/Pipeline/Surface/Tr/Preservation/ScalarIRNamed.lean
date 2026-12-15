import Pipeline.Surface.Tr.Preservation.ScalarIRTrace

/-! # Experimental #249, replay of S::safe on a supplied unary trace

The typed invariant index is zero. The corresponding entry of the IR
invariant list points to function one. The final predicate is evaluated
independently of whether the endpoint can supply a further edge.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open TypedTLA (Val)
open Pipeline (Model)
open Pipeline.Witness (replayNamedInvC replayNamedInvC_sound)
open ScalarDemo.Export (state)
open BlockAt.MethodSites (thresholdTerm threshold_eval)
open Dump

variable {f : FileSites} {k : Int} {src : Source} {t : TFull}

private theorem replay_test (m : Model) (tr : List Val) (i : Nat) :
    replayNamedInvC m tr i = true ↔
      CheckedEnd m tr (fun s => ∃ p, m.invs[i]? = some p ∧
        m.ev (Model.env s) p = .ok (.bool false)) := by
  constructor
  · intro h
    obtain ⟨hc,_,⟨s,p,head,inv,bad⟩,_⟩ := replayNamedInvC_sound h
    have path := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2
    exact ⟨hc,path,s,head,p,inv,bad⟩
  · rintro ⟨hc,path,s,head,p,inv,bad⟩
    simp [replayNamedInvC,hc,path,head,inv,bad]

/-- Both truth values at the same checked endpoint. No relation between
endpoint predicates is assumed. The validity and acceptance equations
select the source request and the corresponding translated model. -/
theorem named_results (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) (tr : List Val) (b : Bool) :
    let hit := SourceEnd src tr (fun r => predicate src.layout src.invariant r = some b)
    (hit ↔ CheckedEnd t.model.M tr (fun s => ∃ p, t.model.M.invs[0]? = some p ∧
      t.model.M.ev (Model.env s) p = .ok (.bool b))) ∧
    (hit ↔ IREnd (Unary.run k) tr (fun s => (Unary.run k).predicate 1 s = .ok b)) := by
  obtain ⟨u,accepted,_,model,_,_,lift⟩ := finite v
  have eq : t = u := Except.ok.inj (ok.symm.trans accepted)
  subst u
  have g := v
  unfold requestAt at g
  obtain ⟨_,_,_,pred⟩ := BlockAt.MethodSites.threshold_fixed g
  constructor
  · apply lift
    intro n
    have inv : t.model.M.invs[0]? = some (thresholdTerm 2).e := by rw [model]; rfl
    have ev : t.model.M.ev (Model.env (.int n)) (thresholdTerm 2).e =
        .ok (.bool (decide (n < 2))) := by
      rw [model]
      unfold targetAt
      exact threshold_eval (by decide) _ n
    simp [(pred n).2,inv,ev]
  · apply end_iff v
    intro n
    simp [(pred n).2,Unary.predicate]

/-- One accepted translation for all submitted traces and all indices.
An out-of-range index cannot identify either a source or an IR violation. -/
theorem named_iff (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧ src.invariant.path = ["S","safe"] ∧
      t.invNames = ["safe"] ∧ SpockIR.Ctx.load (Unary.program k) = .ok (Unary.run k) ∧
      Pipeline.Lowering.checkLowering (Unary.run k) t.model.M = true ∧
      (Unary.run k).prog.model.invariants = [1] ∧
      (Unary.run k).prog.fns.toList.map (·.name) = ["S::allowed","S::safe"] ∧
      ∀ (tr : List Val) (i : Nat),
        (replayNamedInvC t.model.M tr i = true ↔
          i = 0 ∧ SourceEnd src tr (fun r => predicate src.layout src.invariant r = some false)) ∧
        (replayNamedInvC t.model.M tr i = true ↔
          ∃ f, (Unary.run k).prog.model.invariants[i]? = some f ∧
            IREnd (Unary.run k) tr (fun s => (Unary.run k).predicate f s = .ok false)) := by
  obtain ⟨t,ok,label,model,pass,_⟩ := finite v
  have g := v
  unfold requestAt at g
  obtain ⟨_,_,path,_⟩ := BlockAt.MethodSites.threshold_fixed g
  refine ⟨t,ok,path,label,Unary.loaded k,pass,rfl,rfl,?_⟩
  intro tr i
  have ids : (Unary.run k).prog.model.invariants = [1] := rfl
  cases i with
  | zero =>
    obtain ⟨typed,ir⟩ := named_results v ok tr false
    rw [replay_test,← typed,ids]
    simpa using ir
  | succ j =>
    have inv : t.model.M.invs = [(thresholdTerm 2).e] := by rw [model]; rfl
    simp [replayNamedInvC,inv,ids]

/-- A false named predicate and a failed expansion are different tests.
At zero adjustment the two-step witness ends cleanly. For every k > 1
some trace ends in overflow while the invariant holds there. -/
theorem named_cases (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) :
    let c := Unary.run k
    ((∃ tr i, replayNamedInvC t.model.M tr i = true) ↔ k = 0) ∧
    (k = 0 → replayNamedInvC t.model.M [.int 2,.int 1,.int 0] 0 = true ∧
      ∃ xs, c.successors (state 2) = .ok xs) ∧
    (1 < k → ∃ tr, IREnd c tr (faultAt c) ∧
      SourceEnd src tr (fun r => predicate src.layout src.invariant r = some true) ∧
      replayNamedInvC t.model.M tr 0 = false) := by
  obtain ⟨u,accepted,_,_,_,_,ids,_,replay⟩ := named_iff v
  have eq : t = u := Except.ok.inj (ok.symm.trans accepted)
  subst u
  obtain ⟨lo,fit,neg⟩ := operand_bounds v
  have positive (pos : 0 < k) (tr : List Val) (i : Nat) :
      replayNamedInvC t.model.M tr i = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨f,idx,start,ls,d,rev,path,bad⟩ := (replay tr i).2.mp h
    have index := ((replay tr i).1.mp h).1
    rw [ids,index] at idx
    obtain rfl : 1 = f := Option.some.inj idx
    have hit := (finite_ir v d).mpr ⟨tr,start,ls,d,rev,path,rfl⟩
    rw [(Unary.invariant lo fit neg).mpr pos d hit] at bad
    cases bad
  have short (zero : k = 0) :
      replayNamedInvC t.model.M [.int 2,.int 1,.int 0] 0 = true ∧
      ∃ xs, (Unary.run k).successors (state 2) = .ok xs := by
    subst k
    have allowed (n j : Int) : (Unary.run 0).inModel (state n) (state j) = .ok true := by
      rw [SpockIR.Ctx.inModel,Unary.permit]; rfl
    have first : (Unary.run 0).successors (state 0) = .ok [state 1,state 1] :=
      Unary.successors fit neg 0
    have second : (Unary.run 0).successors (state 1) = .ok [state 1,state 2] :=
      Unary.successors fit neg 1
    refine ⟨(replay _ _).2.mpr ⟨1,rfl,⟨_,Unary.start 0,.head _,Unary.permit _ _⟩,
      [.int 1,.int 2],state 2,rfl,?_,Unary.zero.2⟩, [state 1,state 3],Unary.successors fit neg 2⟩
    exact .step ⟨⟨_,first,.head _⟩,allowed 0 1,1,rfl,rfl⟩
      (.step ⟨⟨_,second,.tail _ (.head _)⟩,allowed 1 2,2,rfl,rfl⟩ (.refl _))
  refine ⟨⟨?_,fun zero => ⟨_,_,(short zero).1⟩⟩,short,?_⟩
  · rintro ⟨tr,i,h⟩
    apply Classical.byContradiction
    intro ne
    rw [positive (by omega) tr i] at h
    contradiction
  · intro large
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,inv,fail⟩ := classified_ir v
    obtain ⟨n,j,_,_,hit,_,_,outside,err⟩ := fail.mpr (by omega)
    obtain ⟨tr,start,ls,d,rev,path,rfl⟩ := (finite_ir v _).mp hit
    exact ⟨tr,⟨start,ls,_,rev,path,j,outside,err⟩,
      (named_results v ok tr true).2.mpr ⟨start,ls,_,rev,path,inv.mpr (by omega) _ hit⟩,
      positive (by omega) tr 0⟩

/-- At MAX-1 both the named check and the next expansion fail. The
endpoint remains a valid named witness. Appending either raw survivor
loses that witness, even when the appended state also violates safe. -/
theorem named_overlap :
    ∃ src t tr, Valid (family 0) "demo" src ∧ accept (family 0) "demo" = .ok t ∧
      tr.head? = some (Val.int (SpockIR.i64max-1)) ∧
      IREnd (Unary.run 0) tr (faultAt (Unary.run 0)) ∧
      replayNamedInvC t.model.M tr 0 = true ∧
      ∀ j ∈ [1,SpockIR.i64max], Pipeline.isTraceCB t.model.M (.int j :: tr) = true ∧
        replayNamedInvC t.model.M (.int j :: tr) 0 = false := by
  obtain ⟨src,t,tr,v,ok,head,fail,_,_,blocked⟩ := zero_escape
  obtain ⟨u,accepted,_,model,_,_,_⟩ := finite v
  have eq : t = u := Except.ok.inj (ok.symm.trans accepted)
  subst u
  obtain ⟨hc,path,_⟩ := (failed_end v ok tr).2.1.mp fail
  refine ⟨src,t,tr,v,ok,head,fail,(replay_test _ _ _).mpr ⟨hc,path,_,head,(thresholdTerm 2).e,?_,?_⟩,?_⟩
  · rw [model]; rfl
  · rw [model]
    unfold targetAt
    exact threshold_eval (by decide) _ (SpockIR.i64max-1)
  · intro j member
    obtain ⟨raw,dirty,_⟩ := blocked j member
    exact ⟨raw,by simp [replayNamedInvC,dirty]⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
