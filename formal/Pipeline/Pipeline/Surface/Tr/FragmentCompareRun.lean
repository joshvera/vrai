import Pipeline.Surface.Tr.FragmentCompareCheck

/-! # Experimental F0019 / #248, translating guards at the final action state -/

namespace Pipeline.Surface.Tr.Fragment.CompareGuards
open _root_.Surface _root_.Surface.Check Syntax Mixed TypedTLA CoveredBody Inventory

variable {s : Schema} {h : Header} {ss : List SStmt} {sp p : Span} {ps : TypeWrites}
  {st last : St} {id : Nat}

def atFuel (h : Header) (last : St) (ss : List SStmt) (sp : Span) (k : Nat) :=
  trBlockA k .empty (Model.selfTy .int) (NamedLt.bound h last) _
    (Alg.act .empty .int) (Out.top .int) ss (.mk .selfValue sp)

/-- The guard and the suffix get the same remaining fuel. All operand
reads, including misses at suppressed chain roots, are on last. -/
theorem Plan.render (plan : Plan s h sp ss ps) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last)
    (safe : ∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none)
    (seen : Reads id (NamedLt.bound h last) ps) {k : Nat} (room : budget ss ≤ k) :
    ∃ t, atFuel h last ss sp k = .ok t := by
  unfold budget at room
  induction plan generalizing p k with
  | done =>
    have no : NamedLt.Plain (NamedLt.bound h last).st := by
      rw [show (NamedLt.bound h last).st = last from (Witness.Action.context_frame true h last).1]
      exact plain
    have self : (NamedLt.bound h last).self = some "self" := by
      obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp has
      simp [NamedLt.bound,Cx.bindState,eq]
    exact ⟨_,(Fuel.self_run (p := sp) (Γ := Model.selfTy .int) (S := .int) .empty
      no self rfl).enough (by omega)⟩
  | @guard c _ xs _ _ tail ys tree small input rest ih =>
    cases c
    obtain ⟨here,_,sub,_,later⟩ := SuffixAt.require loc
    obtain ⟨back,front⟩ := List.forall_mem_append.mp seen
    simp only [List.length_cons] at room
    obtain ⟨d,rfl⟩ : ∃ d, k = d+2 := ⟨k-2,by omega⟩
    have env := context has last
    obtain ⟨x,guardTerm⟩ := group_translate tree plain scalar input here
      (by rw [env]; exact safe) (.inl (by rw [env]; exact front)) (by simp [Names]) d (by omega)
    rw [env] at guardTerm
    obtain ⟨y,suffix⟩ := ih later (fun q i => safe q (sub.trans i)) back (k := d+1) (by omega)
    refine ⟨(Alg.act .empty .int).req x y,?_⟩
    unfold atFuel at suffix ⊢
    rw [trBlockA.eq_def]
    simp only [BoolTree.atBool guardTerm,suffix]
    rfl

/-- Relate the budgeted call to the production fixed entry point. -/
theorem entry {outer} (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (plain : NamedLt.Plain last) :
    stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true = atFuel h last ss sp 1000 := by
  unfold stepActOf stepIn
  simp only [↓reduceIte,shape,Cx.checkedState,plain.effects,atFuel,NamedLt.bound,NamedLt.context,Steps.act]
  rfl

def Recorded (s : Schema) (h : Header) (ps : TypeWrites) (last : St) :=
  ∃ id st hs,
    let mid := finishParams ps [] id h st
    LoopReady s id (h :: hs) st ∧ last.names.get? s.state = some (.def_ id) ∧
    (checkBody id h.2).run (enterBody id h st) =
      .ok ((),save id (headerKey h) (enterBody id h st) ps) ∧
    (∀ ds, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid) ∧
    Positions.BodyAt h mid last ∧ Range h.2.span ps ∧
    Reads id (NamedLt.bound h last) ps ∧
    ∀ q, Inside h.2.span q → (∀ w ∈ ps, q ≠ w.1) →
      (NamedLt.bound h last).tyAtRec 0 q = none

theorem Recorded.render (recorded : Recorded s h ps last) (plan : Plan s h sp ss ps)
    {outer} (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (has : h.2.selfParam.isSome = true) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (owner : last.names.get? s.state = some (.def_ id))
    {k} (room : budget ss ≤ k) : ∃ t, atFuel h last ss sp k = .ok t := by
  obtain ⟨j,st,hs,ready,name,_,_,body,range,seen,_⟩ := recorded
  cases name.symm.trans owner
  obtain ⟨_,sub,loc⟩ := (ready.inputs _ (.head _)).1.suffix shape
  exact plan.render loc has plain scalar
    (fun q i => written_no_bv range ready body plain scalar (sub.trans i)) seen room

end Pipeline.Surface.Tr.Fragment.CompareGuards
