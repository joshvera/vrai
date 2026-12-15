import Pipeline.Surface.Tr.FragmentTypedRender

/-! # Experimental F0019 / #248, one unit of extra translation fuel per available level -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Scoped
open _root_.Surface _root_.Surface.Check Variant TypedTLA

variable {last : St} {h : Header} {s : Schema} {ρ : Env} {Γ : TyEnv} {cx : Cx}
  {o : String} {e : SExpr} {sel : Bool} {ps : List Mark} {n k d : Nat}

theorem Tree.root (tree : Tree s o sel d e ρ ps n)
    (seen : ∀ m ∈ ps, Read last h last m) :
    Root h e.sp (.def_ (eid last o)) last := by
  cases d with
  | zero => contradiction
  | succ =>
    rcases tree with ⟨_,a,rfl,_⟩ | ⟨_,_,_,_,_,_,rfl,_,rfl,_⟩
    · cases a with
      | ctor => exact (seen _ (.head _)).2.ty
      | use => exact fun cx key => ((seen _ (.head _)).2 cx key).2
    exact (seen _ (.head _)).2

theorem Tree.positive (tree : Tree s o sel d e ρ ps n) : 0 < d ∧ 0 < n := by
  cases d with
  | zero => contradiction
  | succ =>
    rcases tree with ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl⟩ <;> omega

theorem inner_depth {ss} (chain : Chain s (Tree s o sel d e) ρ ss ps n) : 0 < d := by
  induction chain with
  | done t => exact t.positive.1
  | step _ _ _ _ ih => exact ih

/-- The source cost counts each block once. Entering tr and then
trBlock charges twice. Decreasing the depth pays the second unit. -/
theorem Tree.term (tree : Tree s o sel d e ρ ps n)
    (seen : ∀ m ∈ ps, Read last h last m)
    (env : Visible last ρ Γ cx) (ctx : AtHeader h last cx) (fuel : n+d ≤ k) :
    ∃ τ, AsTag last o τ ∧ ∃ t : Tm .empty Γ τ, tr k .empty Γ cx e = .ok ⟨τ,t⟩ := by
  induction d generalizing e ρ ps n Γ cx k with
  | zero => contradiction
  | succ d ih =>
    rcases tree with ⟨_,a,rfl,rfl⟩ | ⟨ss,e,_,_,ps,n,rfl,chain,rfl,rfl⟩
    · exact a.render (seen _ (.head _)) env ctx (by omega)
    have tail : RendersEnd h last (Tree s o sel d e) e (AsTag last o) d := by
      refine ⟨inner_depth chain,?_,?_⟩
      · intro _ _ _ t
        have := t.positive
        omega
      intro _ _ _ _ _ _ t reads visible context room
      exact ih t reads visible context room
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    obtain ⟨_,tag,t,run⟩ := chain.render (List.forall_mem_cons.mp seen).2 env ctx tail
      (k := j) (by omega)
    refine ⟨_,tag,t,?_⟩
    rw [tr,ctx.plain.want]
    exact run

theorem Tree.render (tree : Tree s o sel d e ρ ps n)
    (seen : ∀ m ∈ ps, Read last h last m)
    (env : Visible last ρ Γ cx) (ctx : AtHeader h last cx) (fuel : n+d ≤ k) :
    bvAt cx e.sp = none ∧ ∃ τ, AsTag last o τ ∧
      ∃ t : Tm .empty Γ τ, tr k .empty Γ cx e = .ok ⟨τ,t⟩ := by
  have root := tree.root seen cx ctx.key
  rw [← ctx.state] at root
  have translated := tree.term seen env ctx fuel
  refine ⟨?_,translated⟩
  obtain ⟨_,⟨_,ds,slot,_⟩,_⟩ := translated
  rw [← ctx.state] at slot
  apply variant_not_bv slot ctx.plain.clear
  rw [ctx.unit]
  exact root

end Pipeline.Surface.Tr.Fragment.TypedChain.Scoped
