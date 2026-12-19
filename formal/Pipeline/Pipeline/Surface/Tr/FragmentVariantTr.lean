import Pipeline.Surface.Tr.FragmentVariantCheck

/-! # Experimental F0019 / #248, constructor injection at the recorded index -/

namespace Pipeline.Surface.Tr.Fragment.Variant
open _root_.Surface TypedTLA

private abbrev Decl := _root_.Surface.CtorDecl

def payloads (ds : List Decl) : List TypedTLA.Ty := ds.map fun _ => .bool

private theorem payload_layout (cx : Cx) {id owner ds}
    (slot : cx.st.types[id]? = some ⟨owner,.variant (tagLayout ds)⟩) :
    cx.payloadTys (.def_ id) = .ok (payloads ds) := by
  simp only [Cx.payloadTys,Cx.ctors,slot,Bind.bind,Except.bind,Pure.pure,Except.pure]
  clear slot
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [tagLayout,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil,
      payloads] at ih ⊢
    rw [ih]
    rfl

theorem inject (Φ : FnTyEnv) (Γ : TyEnv) (ds : List Decl) (i : Nat) (bound : i < ds.length) :
    ∃ tm : Tm Φ Γ (Front.sumTy (payloads ds)), nullary (payloads ds) i = .ok tm := by
  unfold nullary
  induction ds generalizing i with
  | nil => contradiction
  | cons a ds ih =>
    cases ds with
    | nil =>
      have eq : i = 0 := by simp at bound; omega
      subst i
      exact ⟨Tm.boolLit false,rfl⟩
    | cons b ds =>
      cases i with
      | zero => exact ⟨Tm.inl (Front.sumTy (payloads (b :: ds))) (Tm.boolLit false),rfl⟩
      | succ i =>
        obtain ⟨tm,run⟩ := ih i (Nat.lt_of_succ_lt_succ bound)
        refine ⟨Tm.inr .bool tm,?_⟩
        change (do let v ← Tm.inject (payloads (b :: ds)) i (Φ := Φ) (Γ := Γ)
                     ⟨.bool,Tm.boolLit false⟩
                   pure (Tm.inr .bool v)) = .ok (Tm.inr .bool tm)
        rw [run]
        rfl

theorem Reads.translate {cx : Cx} {owner path sp id i}
    (saved : Reads cx.st cx.key owner path sp id i)
    (unit : cx.unit = 0) (noneAt : cx.wantAtRec cx.unit sp = none)
    (Φ : FnTyEnv) (Γ : TyEnv) (fuel : Nat) :
    ∃ ds, cx.st.types[id]? = some ⟨owner,.variant (tagLayout ds)⟩ ∧
      (tagLayout ds)[i]? = some ⟨spelling path,[]⟩ ∧
      ∃ tm : Tm Φ Γ (Front.sumTy (payloads ds)), nullary (payloads ds) i = .ok tm ∧
        trPath (fuel+1) Φ Γ cx path.span = .ok ⟨_,tm⟩ ∧
        tr (fuel+2) Φ Γ cx (.mk (.path path) sp) = .ok ⟨_,tm⟩ := by
  obtain ⟨ds,slot,atI⟩ := saved.layout
  have bound := (List.getElem?_eq_some_iff.mp atI).choose
  simp only [tagLayout,List.length_map] at bound
  obtain ⟨tm,ok⟩ := inject Φ Γ ds i bound
  have res : cx.resAtRec cx.unit path.span = some (.ctor (.def_ id) i) := by
    rw [unit]
    exact saved.res cx rfl
  have run (atSp : SSpan) : trPath (fuel+1) Φ Γ cx path.span atSp = .ok ⟨_,tm⟩ := by
    rw [trPath]
    simp only [Cx.res,res,Bind.bind,Except.bind,Pure.pure,Except.pure,payload_layout cx slot,ok]
  refine ⟨ds,slot,atI,tm,ok,run path.span,?_⟩
  rw [tr,noneAt]
  exact run sp

end Pipeline.Surface.Tr.Fragment.Variant
