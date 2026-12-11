import Pipeline.Surface.Tr.Fx
import Pipeline.Surface.Tr.Alpha

/-!
# Renaming keeps the typing of models with effects (F0019 S4e)

`alphaEqF` is `alphaEqA` for actions with operations (`FAct`), and `FxModel.alpha` relates two
models with effects part by part, as `pipeline trdiff` compares `elab`'s effect form with the
translator's. `FxModel.Typed.of_alpha`: a model with effects related to a well-typed one is
well typed, so `elab`'s effect form is well typed wherever `trdiff` reports it the same
(`elabFx_typed_of_tr`).
-/

namespace Pipeline.Surface.Tr

open TypedTLA

mutual
/-- `alphaEqA`, with `op n arg x k` related to `op n arg' y k'` where the arguments are and
the rests are under `x ↦ y`. -/
def alphaEqF : Nat → List (Var × Var) → List (Var × Var) → FAct → FAct → Bool
  | 0, _, _, _, _ => false
  | n + 1, fenv, env, a, b =>
    match a with
    | .ret a1 => match b with
      | .ret b1 => alphaEq n fenv env a1 b1
      | _ => false
    | .letAct x a1 p => match b with
      | .letAct y b1 q => alphaEq n fenv env a1 b1 && alphaEqF n fenv ((x, y) :: env) p q
      | _ => false
    | .req a1 p => match b with
      | .req b1 q => alphaEq n fenv env a1 b1 && alphaEqF n fenv env p q
      | _ => false
    | .oneOf x a1 p => match b with
      | .oneOf y b1 q => alphaEq n fenv env a1 b1 && alphaEqF n fenv ((x, y) :: env) p q
      | _ => false
    | .any ps => match b with
      | .any qs => alphasF n fenv env ps qs
      | _ => false
    | .op o a1 x p => match b with
      | .op o' b1 y q => o == o' && alphaEq n fenv env a1 b1 && alphaEqF n fenv ((x, y) :: env) p q
      | _ => false
  termination_by n _ _ a => (n, 0)

def alphasF : Nat → List (Var × Var) → List (Var × Var) → List FAct → List FAct → Bool
  | _, _, _, [], [] => true
  | n, fenv, env, p :: ps, q :: qs => alphaEqF n fenv env p q && alphasF n fenv env ps qs
  | _, _, _, _, _ => false
  termination_by n _ _ ps => (n, ps.length + 1)
end

/-- **`alphaEqF` keeps typing.** -/
theorem alphaEqF_typed {O : OpTys} {Φ : FnTyEnv} {Γ : TyEnv} {a : FAct} {τ : Ty}
    (ht : FActTyped O Φ Γ a τ) :
    ∀ (n : Nat) (fenv env : List (Var × Var)) (Φ' : FnTyEnv) (Γ' : TyEnv) (b : FAct),
      Rel fenv Φ Φ' → Rel env Γ Γ' → alphaEqF n fenv env a b = true →
      FActTyped O Φ' Γ' b τ := by
  induction ht with
  | ret he =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqF.eq_1] at h
    cases b <;> simp [alphaEqF] at h
    exact .ret (alphaEq_typed he n fenv env Φ' Γ' _ hF hE h)
  | letAct he _ ih =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqF.eq_1] at h
    cases b <;> simp [alphaEqF] at h
    exact .letAct (alphaEq_typed he n fenv env Φ' Γ' _ hF hE h.1)
      (ih n fenv _ Φ' _ _ hF (hE.extend _ _ _) h.2)
  | req he _ ih =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqF.eq_1] at h
    cases b <;> simp [alphaEqF] at h
    exact .req (alphaEq_typed he n fenv env Φ' Γ' _ hF hE h.1) (ih n fenv env Φ' Γ' _ hF hE h.2)
  | oneOf he _ ih =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqF.eq_1] at h
    cases b <;> simp [alphaEqF] at h
    exact .oneOf (alphaEq_typed he n fenv env Φ' Γ' _ hF hE h.1)
      (ih n fenv _ Φ' _ _ hF (hE.extend _ _ _) h.2)
  | op hO he _ ih =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqF.eq_1] at h
    cases b <;> simp [alphaEqF] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact .op hO (alphaEq_typed he n fenv env Φ' Γ' _ hF hE h1)
      (ih n fenv _ Φ' _ _ hF (hE.extend _ _ _) h2)
  | anyNil =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqF.eq_1] at h
    cases b <;> simp [alphaEqF] at h
    rename_i qs
    cases qs with
    | nil => exact .anyNil
    | cons q qs => simp [alphasF] at h
  | @anyCons _ a rest _ _ _ iha ihr =>
    intro n fenv env Φ' Γ' b hF hE h
    rcases n with _ | n
    · simp [alphaEqF.eq_1] at h
    cases b <;> simp [alphaEqF] at h
    rename_i qs
    cases qs with
    | nil => simp [alphasF] at h
    | cons q qs =>
      simp only [alphasF, Bool.and_eq_true] at h
      have hr : alphaEqF (n + 1) fenv env (.any rest) (.any qs) = true := by
        simp [alphaEqF]; exact h.2
      exact .anyCons (iha n fenv env Φ' Γ' q hF hE h.1) (ihr (n + 1) fenv env Φ' Γ' _ hF hE hr)

/-- Two handlers, operation by operation: the same names, the actions `alphaEqA`. -/
def alphaOps : Ops → Ops → Bool
  | [], [] => true
  | p :: ps, q :: qs => p.1 == q.1 && alphaEqA alphaFuel [] [] p.2 q.2 && alphaOps ps qs
  | _, _ => false

theorem alphaOps_typed {O : OpTys} {H : Ty} :
    ∀ {ps qs : Ops}, (∀ p ∈ ps, ∃ a r, O p.1 = some (a, r) ∧
        HasActionTypeM .empty (opTy H a) p.2 (.pair H r)) → alphaOps ps qs = true →
      ∀ q ∈ qs, ∃ a r, O q.1 = some (a, r) ∧ HasActionTypeM .empty (opTy H a) q.2 (.pair H r)
  | [], [], _, _ => by simp
  | p :: ps, q :: qs, hp, h => by
    simp only [alphaOps, Bool.and_eq_true, beq_iff_eq] at h
    intro q' hq
    rcases List.mem_cons.1 hq with rfl | hq
    · obtain ⟨a, r, hO, ht⟩ := hp p (by simp)
      exact ⟨a, r, h.1.1 ▸ hO,
        alphaEqA_typed ht _ _ _ _ _ _ (Rel.nil _) (Rel.nil _) h.1.2⟩
    · exact alphaOps_typed (fun p' hp' => hp p' (by simp [hp'])) h.2 q' hq
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [alphaOps] at h

/-- Two lists of fairness conditions of the effect form, pairwise. -/
def alphaFairF : List (Bool × FAct) → List (Bool × FAct) → Bool
  | [], [] => true
  | f :: fs, g :: gs => f.1 == g.1 && alphaEqF alphaFuel [] [] f.2 g.2 && alphaFairF fs gs
  | _, _ => false

theorem alphaFairF_typed {O : OpTys} {Γ : TyEnv} {W : Ty} :
    ∀ {fs gs : List (Bool × FAct)}, (∀ f ∈ fs, FActTyped O .empty Γ f.2 W) →
      alphaFairF fs gs = true → ∀ g ∈ gs, FActTyped O .empty Γ g.2 W
  | [], [], _, _ => by simp
  | f :: fs, g :: gs, hf, h => by
    simp only [alphaFairF, Bool.and_eq_true] at h
    intro g' hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact alphaEqF_typed (hf f (by simp)) _ _ _ _ _ _ (Rel.nil _) (Rel.nil _) h.1.2
    · exact alphaFairF_typed (fun f' hf' => hf f' (by simp [hf'])) h.2 g' hg
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [alphaFairF] at h

/-- Two models with effects, part by part: what `trdiff` checks of `elab`'s effect form
against the translator's. -/
def _root_.Pipeline.FxModel.alpha (F G : FxModel) : Bool :=
  alphaOps F.ops G.ops && alphaList F.assumes G.assumes &&
  alphaEqF alphaFuel [] [] F.init G.init && alphaEqF alphaFuel [] [] F.next G.next &&
  alphaList F.invs G.invs && alphaList F.hinvs G.hinvs && alphaFairF F.fairness G.fairness &&
  F.deadlock == G.deadlock

/-- **A model with effects related part by part to a well-typed one is well typed.** -/
theorem _root_.Pipeline.FxModel.Typed.of_alpha {F G : FxModel} {W H : Ty} {O : OpTys}
    (ht : F.Typed W H O) (h : F.alpha G = true) : G.Typed W H O := by
  simp only [Pipeline.FxModel.alpha, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hO, hA⟩, hI⟩, hN⟩, hV⟩, hH⟩, hF⟩, _⟩ := h
  exact {
    ops := alphaOps_typed ht.ops hO
    init := alphaEqF_typed ht.init _ _ _ _ _ _ (Rel.nil _) (Rel.nil _) hI
    next := alphaEqF_typed ht.next _ _ _ _ _ _ (Rel.nil _) (Rel.nil _) hN
    invs := alphaList_typed ht.invs hV
    hinvs := alphaList_typed ht.hinvs hH
    fairness := alphaFairF_typed ht.fairness hF
    assumes := alphaList_typed ht.assumes hA }

/-- **`elab`'s effect form is well typed wherever `trdiff` reports it the same**: if the
translator gives `t` and `elab`'s effect form `G` is `t.F` up to bound names, `G` is well
typed at the translator's types. -/
theorem elabFx_typed_of_tr {st : _root_.Surface.Check.St} {file : File} {m : String} {t : TFx}
    {G : FxModel} (ht : trFx st file m = .ok t) (h : t.F.alpha G = true) : G.Typed t.W t.H t.O :=
  (trFx_typed ht).of_alpha h

end Pipeline.Surface.Tr
