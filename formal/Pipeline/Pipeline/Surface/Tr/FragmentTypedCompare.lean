import Pipeline.Surface.Tr.FragmentScopeRender

/-! # Experimental F0019 / #248, translate in source order after either checker order -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain
open _root_.Surface _root_.Surface.Check Variant TypedTLA

variable {last : St} {h : Header} {s : Schema} {ρ : Env} {Γ : TyEnv} {cx : Cx}
  {o : String} {e l r : SExpr} {sel : Bool} {ps : List Mark} {n k : Nat}

theorem render_return (h last s sel e o) :
    RendersEnd h last (Return s sel e o) e (AsTag last o) 1 := by
  refine ⟨by decide,?_,?_⟩
  · rintro _ _ _ ⟨_,_,_,rfl⟩; decide
  rintro _ _ _ _ _ _ ⟨m,atom,rfl,rfl⟩ seen env ctx fuel
  exact atom.render (seen m (.head _)) env ctx fuel

theorem Operand.root (side : Operand s ρ o sel e ps n)
    (seen : ∀ m ∈ ps, Read last h last m) :
    Root h e.sp (.def_ (eid last o)) last := by
  exact side.scoped.root seen

theorem Operand.render (side : Operand s ρ o sel e ps n)
    (seen : ∀ m ∈ ps, Read last h last m)
    (env : Visible last ρ Γ cx) (ctx : AtHeader h last cx) (fuel : n+2 ≤ k) :
    bvAt cx e.sp = none ∧ ∃ τ, AsTag last o τ ∧
      ∃ t : Tm .empty Γ τ, tr k .empty Γ cx e = .ok ⟨τ,t⟩ := by
  exact (side.atDepth 0).render seen env ctx fuel

/-- Both target types come from the very same nominal declaration.
The source CtorDecls can differ in information erased by tagLayout. -/
theorem AsTag.unique {τ υ} (x : AsTag last o τ) (y : AsTag last o υ) : τ = υ := by
  obtain ⟨_,ds,a,rfl⟩ := x
  obtain ⟨_,cs,b,rfl⟩ := y
  have same : tagLayout ds = tagLayout cs := by simpa using a.symm.trans b
  have sizes := congrArg List.length same
  simp only [tagLayout,List.length_map] at sizes
  simp [payloads,List.map_const',sizes]

/-- trAt charges the right side one more unit, even when the checker
visited it first. Both operands start in precisely the outer environment. -/
theorem render_pair (d : Nat) (h last s l r o sp) :
    RendersEnd h last (Scoped.Pair d s l r o) (.mk (.binary .eq l r) sp) (· = .bool) (d+2) := by
  refine ⟨by omega,fun _ => by omega,?_⟩
  rintro ρ ps n Γ cx k ⟨xs,ys,a,b,left,right,rfl,rfl⟩ seen env ctx fuel
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  obtain ⟨ll,rr⟩ := List.forall_mem_append.mp seen
  obtain ⟨x,τ,u,i,lhs⟩ := left.render ll env ctx (k := j+1) (by omega)
  obtain ⟨y,υ,v,t,rhs⟩ := right.render rr env ctx (k := j) (by omega)
  obtain rfl := u.unique v
  obtain ⟨_,ds,_,rfl⟩ := u
  refine ⟨_,rfl,Tm.eq i t,?_⟩
  rw [tr,ctx.plain.want]
  change trBinary (j+2) .empty Γ cx .eq l r = _
  rw [trBinary]
  simp only [x,y,lhs,Bind.bind,Except.bind,at_sum rhs]
  rfl

theorem render_equal (h last s l r o sp) :
    RendersEnd h last (Equal s l r o) (.mk (.binary .eq l r) sp) (· = .bool) 4 := by
  refine ⟨by decide,fun _ => by omega,?_⟩
  rintro _ _ _ _ _ _ ⟨_,_,_,_,left,right,rfl,rfl⟩ seen env ctx fuel
  exact (render_pair 2 h last s l r o sp).render
    ⟨_,_,_,_,left.atDepth 0,right.atDepth 0,rfl,rfl⟩ seen env ctx fuel

theorem render_chain {ss sp K c}
    (chain : Chain s K (Sequential.locals h []) ss ps n)
    (seen : Final h ps last) (plain : NamedLt.Plain last)
    (tail : RendersEnd h last K (.mk (.binary .eq l r) sp) (· = .bool) c) (fuel : n+c+1 ≤ k) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      trBlock k .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) ss
        (.mk (.binary .eq l r) sp) = .ok ⟨.bool,t⟩ := by
  have env : Visible last (Sequential.locals h []) (Pipeline.Model.selfTy .int) (NamedLt.bound h last) := by
    intro x w hit
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    have mem : (x,SortTy.tag w) ∈ Sequential.locals h [] := by rw [eq]; simp
    simp [Sequential.locals] at mem
  have state : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
  have ctx : AtHeader h last (NamedLt.bound h last) :=
    ⟨state,(Witness.Action.context_frame true h last).2,Inventory.context_key true h last,
      by rw [state]; exact plain⟩
  obtain ⟨_,rfl,t,run⟩ := chain.render seen.2 env ctx tail fuel
  exact ⟨t,run⟩

theorem render_body {ss sp o}
    (chain : Chain s (Equal s l r o) (Sequential.locals h []) ss ps n)
    (seen : Final h ps last) (plain : NamedLt.Plain last) (fuel : n+5 ≤ k) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      trBlock k .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) ss
        (.mk (.binary .eq l r) sp) = .ok ⟨.bool,t⟩ := by
  exact render_chain chain seen plain (render_equal _ _ _ _ _ _ sp) fuel

end Pipeline.Surface.Tr.Fragment.TypedChain
