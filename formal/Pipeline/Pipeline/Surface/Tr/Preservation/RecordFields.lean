import Pipeline.Surface.Tr.Preservation.RecordSource

/-! Experimental #249. Traverse the translator's actual zip of declarations,
types and positions. Missing fields project from the same base tuple. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.IntLayout
open _root_.Surface TypedTLA Std.Do

variable {ks : Keys} {cx : Cx} {id d k : Nat} {Δ : TyEnv} {η : ValEnv}
  {s : Schema} {ρ : Locals} {a old : Assignment}

variable {gs : Entries}

set_option linter.deprecated.syntax false in
theorem okOfWp {α : Type} {p : Except String α} {x : α}
    (h : ∀ Q : PostCond α (.except String .pure), Triple p (Q.1 x) Q) :
    p = .ok x := by
  have eq : ⦃⌜True⌝⦄ p ⦃⇓ y => ⌜y = x⌝⦄ := by
    mvcgen [h] <;> trivial
  cases p with
  | ok y =>
    change True → y = x at eq
    rw [eq trivial]
  | error _ =>
    change True → False at eq
    exact False.elim (eq trivial)

theorem variable_term {v : Var} {τ : Ty} (hit : Δ v = some τ) :
    Tm.var (Φ := .empty) (Γ := Δ) v = .ok ⟨τ,⟨.var v,.var hit⟩⟩ := by
  unfold Tm.var
  split
  · rename_i t ht
    rw [hit] at ht
    cases ht
    rfl
  · rename_i h
    rw [hit] at h
    contradiction

theorem variable_at {v : Var} {τ : Ty} (hit : Δ v = some τ) :
    varAt (Φ := .empty) (Γ := Δ) v τ = .ok ⟨.var v,.var hit⟩ := by
  rw [varAt,variable_term hit]
  simp [STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

private theorem ordered
    (f : (Check.Field × Ty) × Nat → E (STm .empty Δ))
    (start : Nat)
    (one : ∀ j x, ks[j]? = some x → ∃ t : Tm .empty Δ .int,
      f ((⟨x,.int⟩,.int),start+j) = .ok ⟨.int,t⟩ ∧
      evalM elabCfg .empty η t.e = .ok (.int (a x))) :
    ∃ ts, (((fields ks).zip (types ks)).zipIdx start).mapM f = .ok ts ∧
      ts.map (·.ty) = types ks ∧
      Lowering.Evals elabCfg .empty η (ts.map (·.tm.e)) (values ks a) := by
  induction ks generalizing start with
  | nil => exact ⟨[],rfl,rfl,trivial⟩
  | cons x xs ih =>
    obtain ⟨t,run,ev⟩ := one 0 x rfl
    obtain ⟨ts,rest,tys,evals⟩ := ih (start+1) (fun j y h => by
      rw [Nat.add_right_comm]
      exact one (j+1) y h)
    change ∃ ts, (((⟨x,.int⟩ :: fields xs).zip (.int :: types xs)).zipIdx start).mapM f =
        .ok ts ∧ _ ∧ _
    rw [List.zip_cons_cons,List.zipIdx_cons,List.mapM_cons,rest]
    simp only [Nat.add_zero] at run
    rw [run]
    refine ⟨⟨.int,t⟩ :: ts,rfl,?_,?_⟩
    · exact congrArg (List.cons Ty.int) tys
    · exact ⟨ev,evals⟩

/-- A missing label requires an old tuple and agreement at that label. -/
def Fallback (ks : Keys) (gs : Entries) (a : Assignment) (η : ValEnv)
    (base : Option (Tm .empty Δ (shape ks))) : Prop :=
  ∀ x ∈ ks, x ∉ names gs → ∃ b old, base = some b ∧
    evalM elabCfg .empty η b.e = .ok (tuple ks old) ∧ old x = a x

theorem fields_run (h : Written ks s d k ρ cx Δ η a gs)
    {base : Option (Tm .empty Δ (shape ks))} (fill : Fallback ks gs a η base) :
    ∃ ts, trFields (k+1) .empty Δ cx (fields ks) (types ks) gs base = .ok ts ∧
      ts.map (·.ty) = types ks ∧
      Lowering.Evals elabCfg .empty η (ts.map (·.tm.e)) (values ks a) := by
  rw [trFields]
  apply ordered
  intro j x key
  simp only [Nat.zero_add]
  cases hit : gs.find? (·.1.text == x) with
  | none =>
    have missing : x ∉ names gs := by
      intro mem
      obtain ⟨pair,hp,eq⟩ := List.mem_map.mp mem
      exact List.find?_eq_none.mp hit pair hp (beq_iff_eq.mpr eq)
    obtain ⟨b,old,rfl,ev,eq⟩ := fill _ (List.mem_of_getElem? key) missing
    rw [← eq]
    exact field_value key ev
  | some pair =>
    have name : pair.1.text = x := by simpa using List.find?_some hit
    have supplied := h.ready pair (List.mem_of_find?_eq_some hit)
    subst x
    cases supplied with
    | expression x e t src wp ev =>
      refine ⟨t,?_,ev⟩
      simp only [okOfWp wp]
      rfl
    | shorthand x v src localName typed run =>
      refine ⟨⟨.var v,.var typed⟩,?_,by simp [evalM,run]⟩
      simp only [localName]
      change (do let u ← varAt (Φ := .empty) (Γ := Δ) v .int; pure (⟨.int,u⟩ : STm .empty Δ)) = _
      rw [variable_at typed]
      rfl

theorem packaged (h : Written ks s d k ρ cx Δ η a gs)
    {base : Option (Tm .empty Δ (shape ks))} (fill : Fallback ks gs a η base) :
    ∃ ts t, trFields (k+1) .empty Δ cx (fields ks) (types ks) gs base = .ok ts ∧
      tupOf (types ks) ts = .ok t ∧ evalM elabCfg .empty η t.e = .ok (tuple ks a) := by
  obtain ⟨ts,run,tys,evals⟩ := fields_run h fill
  refine ⟨ts,Tm.tup _ _ tys,run,?_,?_⟩
  · unfold tupOf
    rw [dite_eq_left tys]
    rfl
  · rw [Tm.tup_e]
    exact Lowering.eval_tup evals

end Pipeline.Surface.Tr.Fragment.Preservation.IntLayout
