import Pipeline.Surface.Tr.FragmentTypedAdvance

/-! # Experimental F0019 / #248, one typed translation for both binding prefixes -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain
open _root_.Surface _root_.Surface.Check Variant TypedTLA

/-- The declaration ID is fixed by the final name table. Equal payload
widths alone would give no evidence of a common source owner. -/
def AsTag (last : St) (o : String) (τ : TypedTLA.Ty) :=
  last.names.get? o = some (.def_ (eid last o)) ∧
  ∃ ds, last.types[eid last o]? = some ⟨o,.variant (tagLayout ds)⟩ ∧
    τ = Front.sumTy (payloads ds)

def Visible (last : St) (ρ : Env) (Γ : TyEnv) (cx : Cx) :=
  ∀ x o, ρ.lookup x = some (.tag o) →
    cx.locals.lookup x = some (cx.name x) ∧
    ∃ τ, Γ (cx.name x) = some τ ∧ AsTag last o τ

structure AtHeader (h : Header) (last : St) (cx : Cx) : Prop where
  state : cx.st = last
  unit : cx.unit = 0
  key : cx.key = headerKey h
  plain : NamedLt.Plain cx.st

variable {last : St} {h : Header} {s : Schema} {ρ : Env} {Γ : TyEnv} {cx : Cx}
  {o : String} {τ : TypedTLA.Ty} {e : SExpr} {sel : Bool} {m : Mark}
  {ps : List Mark} {ss : List SStmt} {n k c : Nat}

theorem Visible.push (env : Visible last ρ Γ cx) (tag : AsTag last o τ) (x : String) :
    Visible last ((x,.tag o) :: ρ) (Γ.extend (cx.name x) τ) (cx.bind x) := by
  intro y w hit
  change ((x,cx.name x) :: cx.locals).lookup y = some (cx.name y) ∧
    ∃ t, Γ.extend (cx.name x) τ (cx.name y) = some t ∧ AsTag last w t
  by_cases eq : y = x
  · subst y
    simp at hit
    subst w
    exact ⟨by simp,τ,by simp [TyEnv.extend],tag⟩
  · have ne := beq_eq_false_iff_ne.mpr eq
    simp only [List.lookup_cons,ne] at hit
    obtain ⟨found,t,ty,owner⟩ := env y w hit
    have diff : cx.name y ≠ cx.name x := fun bad => eq ((String.append_right_inj _).mp bad)
    exact ⟨by simp [List.lookup_cons,ne,found],t,by simp [TyEnv.extend,diff,ty],owner⟩

theorem local_term {r : LocalRef} (read : TagLet.ReadsLocal h last (eid last o) r)
    (ctx : AtHeader h last cx) (found : cx.locals.lookup r.use.text = some (cx.name r.use.text))
    (ty : Γ (cx.name r.use.text) = some τ) (d : Nat) :
    tr (d+2) .empty Γ cx r.name = .ok ⟨τ,⟨.var (cx.name r.use.text),.var ty⟩⟩ := by
  have res : cx.res r.path = .ok (.local_ r.use.text) := by
    have a := (read cx ctx.key).1
    rw [← ctx.state] at a
    rw [Cx.res,ctx.unit]
    change cx.resAtRec 0 r.path = some (.local_ r.use.text) at a
    rw [a]
    rfl
  rw [LocalRef.name,tr,ctx.plain.want]
  simp only [trPath,Bind.bind,Except.bind,res,found]
  unfold Tm.var
  split <;> rename_i he <;> rw [ty] at he
  · cases he; rfl
  · contradiction

theorem Atom.render (a : Atom s ρ sel e o m) (seen : Read last h last m)
    (env : Visible last ρ Γ cx) (ctx : AtHeader h last cx) (fuel : 2 ≤ k) :
    ∃ τ, AsTag last o τ ∧ ∃ t : Tm .empty Γ τ, tr k .empty Γ cx e = .ok ⟨τ,t⟩ := by
  obtain ⟨d,rfl⟩ : ∃ d, k = d+2 := ⟨k-2,by omega⟩
  cases a with
  | use r hit =>
    obtain ⟨found,_,ty,tag⟩ := env _ _ hit
    exact ⟨_,tag,_,local_term seen.2 ctx found ty d⟩
  | @ctor o path sp tree =>
    have read := seen.2
    rw [← ctx.state,← ctx.key] at read
    obtain ⟨ds,slot,_,tm,_,_,run⟩ := read.translate ctx.unit (ctx.plain.want _) .empty Γ d
    rw [ctx.state] at slot
    exact ⟨_,⟨seen.1.1,ds,slot,rfl⟩,tm,run⟩

/-- The same statement proof ends in a returned variant or in a comparison.
The terminal lower bound also pays for the preceding initializer. -/
structure RendersEnd (h : Header) (last : St) (K : End) (e : SExpr)
    (Q : TypedTLA.Ty → Prop) (c : Nat) : Prop where
  positive : 1 ≤ c
  enough : ∀ {ρ ps n}, K ρ ps n → 2 ≤ n+c
  render : ∀ {ρ ps n Γ cx k}, K ρ ps n → (∀ m ∈ ps, Read last h last m) →
    Visible last ρ Γ cx → AtHeader h last cx → n + c ≤ k →
    ∃ τ, Q τ ∧ ∃ t : Tm .empty Γ τ, tr k .empty Γ cx e = .ok ⟨τ,t⟩

theorem Chain.render {K : End} {Q : TypedTLA.Ty → Prop}
    (chain : Chain s K ρ ss ps n) (seen : ∀ m ∈ ps, Read last h last m)
    (env : Visible last ρ Γ cx) (ctx : AtHeader h last cx)
    (tail : RendersEnd h last K e Q c) (fuel : n+c+1 ≤ k) :
    ∃ τ, Q τ ∧ ∃ t : Tm .empty Γ τ, trBlock k .empty Γ cx ss e = .ok ⟨τ,t⟩ := by
  induction chain generalizing Γ cx k with
  | done endpoint =>
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    rw [trBlock.eq_def]
    exact tail.render endpoint seen env ctx (by omega)
  | @step b ρ n w m ps ss name init rest ih =>
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp seen
    have enough : 2 ≤ n+c := by
      cases rest with
      | done endpt => exact tail.enough endpt
      | step => have := tail.positive; omega
    obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    obtain ⟨_,tag,v,value⟩ := init.render here env ctx (k := j) (by omega)
    obtain ⟨_,sort,t,run⟩ := ih later (env.push tag b.binder.text)
      ⟨ctx.state,ctx.unit,ctx.key,ctx.plain⟩ (k := j+1) (by omega)
    refine ⟨_,sort,Tm.letIn (cx.name b.binder.text) v t,?_⟩
    rw [trBlock.eq_def]
    simp only [Sequential.Binding.stmt,trLetValue,value,Bind.bind,Except.bind,run]
    rfl

end Pipeline.Surface.Tr.Fragment.TypedChain
