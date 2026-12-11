import Pipeline.FxVerify
import Pipeline.Props
import Composed.EffectSubstHidden

/-!
# Liveness across handlers (F0019 S4c)

A liveness verdict about a model with effects is a statement about `F.subst`, the model with
its own handler. This file says what it gives for another handler: for a driver behaviour
that **serves** every fairness action of the model.

* `Temp.sat_stutter`, `Temp.sat_guarded`, `Temp.sat_stutterRefines`: `Temp.Sat` is invariant
  under stuttering, for formulas whose step predicates all stand under a temporal operator
  (`Temp.guarded`). A step predicate at the top of a formula is not invariant: it reads the
  behaviour's first step.
* `Temp.fx`, `fx_sat`: a property of the workload's state, as a property of the substituted
  model's paired states. A step predicate is guarded by a change of the workload's state, so
  that a step of the handler alone counts as a stutter, as it does for the driver.
* `FxModel.Served`: the assumption on the driver. For each fairness action `i` of the model:
  if from some point on (weak; infinitely often, strong) the *model's* handler could take
  `fair i` from a related world (`ModelCan`), the driver takes a step of `fair i` that its
  view `v` sees. `FxModel.Sees` is what is asked of the view; the workload's state
  (`Prod.fst`) always qualifies (`sees_fst`).
* `FxModel.served_subst`, the lockstep instance of `Composed`'s
  `EModel.hidden_served_subst_seg` (no hidden steps): a served behaviour under a conforming
  handler has a fair behaviour of `F.subst` with the same workload states up to stuttering.
* `FxRefines.transfers_fair`, `FxProps.transfers`: so the whole image of a served behaviour
  is, up to stuttering, a fair behaviour of the spec, and every checked property holds of
  its workload states.
* `idle_starves`: `Served` cannot be dropped. The behaviour that idles after `init` is a
  behaviour under the model's own handler, which conforms; where a fairness action is
  enabled it is not served, and where a fairness action of the spec is enabled at its image
  no fair behaviour of the spec matches it.

**The sub-action hypothesis** `Model.FairSub`: at the reachable states of `F.subst` every step
of a fairness action is a step of `next` (decided by `fairSubOn`). It is needed because the
matched behaviour takes, where the driver took a step of `fair i`, a step of the model's
`fair i`, and a simulation matches each run on its own: without it that step need not be a
step of `next`.

Not here: handlers with steps of their own (`FxModel` has none), liveness under constraints
or on symmetry representatives, and any means to establish `Served` of a driver.
-/

namespace Pipeline

open TypedTLA Composed

/-! ## `Temp.Sat` under stuttering -/

/-- Every step predicate stands under a temporal operator. -/
def Temp.guarded : Temp → Bool
  | .state _ => true
  | .step _ => false
  | .not φ => φ.guarded
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.guarded && ψ.guarded
  | .always _ | .eventually _ | .leadsTo _ _ => true
  | .all _ _ φ | .any _ _ φ => φ.guarded

/-- A position at or after `f m` is the image of one at or after `m` whose step is real. -/
theorem _root_.TypedTLA.StutterMap.last_ge {f : Nat → Nat} (hf : StutterMap f) {m n : Nat} (h : f m ≤ n) :
    ∃ i, m ≤ i ∧ f i = n ∧ f (i + 1) = n + 1 := by
  obtain ⟨i, hi, hi1⟩ := hf.last n
  refine ⟨i, ?_, hi, hi1⟩
  apply Classical.byContradiction
  intro hlt
  have := hf.mono (show i + 1 ≤ m by omega)
  omega

/-- **`Temp.Sat` and stuttering**, position by position. `σ₁` is `σ₂` with stutters added
(`σ₁ i = σ₂ (f i)`). Where `σ₁`'s step is `σ₂`'s, a formula holds of both or of neither. Where
`σ₁` stutters, a formula read as `[A]` holds of `σ₁` if of `σ₂`, and one read as `<<A>>` holds
of `σ₂` if of `σ₁`. -/
theorem Temp.sat_stutter {M : Model} {σ₁ σ₂ : Behavior Val} {f : Nat → Nat} (hf : StutterMap f)
    (h : ∀ i, σ₁ i = σ₂ (f i)) : ∀ (φ : Temp) (ρ : ValEnv) (m : Nat),
    (f (m + 1) = f m + 1 → ∀ b, φ.Sat M σ₁ ρ b m ↔ φ.Sat M σ₂ ρ b (f m)) ∧
      (φ.Sat M σ₂ ρ true (f m) → φ.Sat M σ₁ ρ true m) ∧
      (φ.Sat M σ₁ ρ false m → φ.Sat M σ₂ ρ false (f m)) := by
  intro φ
  induction φ with
  | state e =>
    intro ρ m
    simp [Temp.Sat, h m]
  | step e =>
    intro ρ m
    refine ⟨fun hs b => ?_, fun hh => ?_, fun hh => ?_⟩
    · simp only [Temp.Sat, h m, h (m + 1), hs]
    · simp only [Temp.Sat, ↓reduceIte] at hh ⊢
      rcases hf.step m with e' | e'
      · exact Or.inl (by rw [h, h, e'])
      · rw [h m, h (m + 1), e']; exact hh
    · simp only [Temp.Sat, Bool.false_eq_true, ↓reduceIte] at hh ⊢
      rcases hf.step m with e' | e'
      · exact absurd (by rw [h, h, e']) hh.1
      · rw [h m, h (m + 1), e'] at hh; exact hh
  | not φ ih =>
    intro ρ m
    obtain ⟨h1, h2, h3⟩ := ih ρ m
    simp only [Temp.Sat, Bool.not_true, Bool.not_false]
    exact ⟨fun hs b => not_congr (h1 hs _), fun hn hs => hn (h3 hs), fun hn hs => hn (h2 hs)⟩
  | and φ ψ ih₁ ih₂ =>
    intro ρ m
    obtain ⟨a1, a2, a3⟩ := ih₁ ρ m
    obtain ⟨b1, b2, b3⟩ := ih₂ ρ m
    simp only [Temp.Sat]
    exact ⟨fun hs b => and_congr (a1 hs b) (b1 hs b), fun hh => ⟨a2 hh.1, b2 hh.2⟩,
      fun hh => ⟨a3 hh.1, b3 hh.2⟩⟩
  | or φ ψ ih₁ ih₂ =>
    intro ρ m
    obtain ⟨a1, a2, a3⟩ := ih₁ ρ m
    obtain ⟨b1, b2, b3⟩ := ih₂ ρ m
    simp only [Temp.Sat]
    exact ⟨fun hs b => or_congr (a1 hs b) (b1 hs b), fun hh => hh.imp a2 b2,
      fun hh => hh.imp a3 b3⟩
  | imp φ ψ ih₁ ih₂ =>
    intro ρ m
    obtain ⟨a1, a2, a3⟩ := ih₁ ρ m
    obtain ⟨b1, b2, b3⟩ := ih₂ ρ m
    simp only [Temp.Sat, Bool.not_true, Bool.not_false]
    exact ⟨fun hs b => or_congr (not_congr (a1 hs _)) (b1 hs b),
      fun hh => hh.imp (fun hn hs => hn (a3 hs)) b2,
      fun hh => hh.imp (fun hn hs => hn (a2 hs)) b3⟩
  | always φ ih =>
    intro ρ m
    have key : (∀ k, m ≤ k → φ.Sat M σ₁ ρ true k) ↔ ∀ n, f m ≤ n → φ.Sat M σ₂ ρ true n := by
      constructor
      · intro hh n hn
        obtain ⟨i, hi, rfl, hi1⟩ := hf.last_ge hn
        exact ((ih ρ i).1 hi1 true).1 (hh i hi)
      · intro hh k hk
        exact (ih ρ k).2.1 (hh _ (hf.mono hk))
    simp only [Temp.Sat]
    exact ⟨fun _ _ => key, key.2, key.1⟩
  | eventually φ ih =>
    intro ρ m
    have key : (∃ k, m ≤ k ∧ φ.Sat M σ₁ ρ false k) ↔ ∃ n, f m ≤ n ∧ φ.Sat M σ₂ ρ false n := by
      constructor
      · rintro ⟨k, hk, hh⟩
        exact ⟨f k, hf.mono hk, (ih ρ k).2.2 hh⟩
      · rintro ⟨n, hn, hh⟩
        obtain ⟨i, hi, rfl, hi1⟩ := hf.last_ge hn
        exact ⟨i, hi, ((ih ρ i).1 hi1 false).2 hh⟩
    simp only [Temp.Sat]
    exact ⟨fun _ _ => key, key.2, key.1⟩
  | leadsTo φ ψ ih₁ ih₂ =>
    intro ρ m
    have key : (∀ k, m ≤ k → ¬ φ.Sat M σ₁ ρ false k ∨ ∃ n, k ≤ n ∧ ψ.Sat M σ₁ ρ false n) ↔
        ∀ k, f m ≤ k → ¬ φ.Sat M σ₂ ρ false k ∨ ∃ n, k ≤ n ∧ ψ.Sat M σ₂ ρ false n := by
      constructor
      · intro hh n hn
        obtain ⟨i, hi, rfl, hi1⟩ := hf.last_ge hn
        refine (hh i hi).imp (fun hn hs => hn (((ih₁ ρ i).1 hi1 false).2 hs)) ?_
        rintro ⟨j, hj, hs⟩
        exact ⟨f j, hf.mono hj, (ih₂ ρ j).2.2 hs⟩
      · intro hh k hk
        refine (hh (f k) (hf.mono hk)).imp (fun hn hs => hn ((ih₁ ρ k).2.2 hs)) ?_
        rintro ⟨n, hn, hs⟩
        obtain ⟨i, hi, rfl, hi1⟩ := hf.last_ge hn
        exact ⟨i, hi, ((ih₂ ρ i).1 hi1 false).2 hs⟩
    simp only [Temp.Sat]
    exact ⟨fun _ _ => key, key.2, key.1⟩
  | all x d φ ih =>
    intro ρ m
    simp only [Temp.Sat]
    refine ⟨fun hs b => exists_congr fun vs => and_congr Iff.rfl
        (forall_congr' fun v => imp_congr Iff.rfl ((ih (ρ.extend x v) m).1 hs b)), ?_, ?_⟩
    · rintro ⟨vs, hd, hh⟩
      exact ⟨vs, hd, fun v hv => (ih (ρ.extend x v) m).2.1 (hh v hv)⟩
    · rintro ⟨vs, hd, hh⟩
      exact ⟨vs, hd, fun v hv => (ih (ρ.extend x v) m).2.2 (hh v hv)⟩
  | any x d φ ih =>
    intro ρ m
    simp only [Temp.Sat]
    refine ⟨fun hs b => exists_congr fun vs => and_congr Iff.rfl
        (exists_congr fun v => and_congr Iff.rfl ((ih (ρ.extend x v) m).1 hs b)), ?_, ?_⟩
    · rintro ⟨vs, hd, v, hv, hh⟩
      exact ⟨vs, hd, v, hv, (ih (ρ.extend x v) m).2.1 hh⟩
    · rintro ⟨vs, hd, v, hv, hh⟩
      exact ⟨vs, hd, v, hv, (ih (ρ.extend x v) m).2.2 hh⟩

/-- A guarded formula holds at a position of `σ₁` exactly if it holds at its image in `σ₂`,
whatever the reading of step predicates. -/
theorem Temp.sat_guarded {M : Model} {σ₁ σ₂ : Behavior Val} {f : Nat → Nat} (hf : StutterMap f)
    (h : ∀ i, σ₁ i = σ₂ (f i)) : ∀ (φ : Temp), φ.guarded = true → ∀ (ρ : ValEnv) (m : Nat)
      (b b' : Bool), φ.Sat M σ₁ ρ b m ↔ φ.Sat M σ₂ ρ b' (f m) := by
  intro φ
  induction φ with
  | state e => intro _ ρ m b b'; simp only [Temp.Sat, h m]
  | step e => intro hg; cases hg
  | not φ ih =>
    intro hg ρ m b b'
    simp only [Temp.Sat]
    exact not_congr (ih hg ρ m _ _)
  | and φ ψ ih₁ ih₂ =>
    intro hg ρ m b b'
    simp only [Temp.guarded, Bool.and_eq_true] at hg
    simp only [Temp.Sat]
    exact and_congr (ih₁ hg.1 ρ m b b') (ih₂ hg.2 ρ m b b')
  | or φ ψ ih₁ ih₂ =>
    intro hg ρ m b b'
    simp only [Temp.guarded, Bool.and_eq_true] at hg
    simp only [Temp.Sat]
    exact or_congr (ih₁ hg.1 ρ m b b') (ih₂ hg.2 ρ m b b')
  | imp φ ψ ih₁ ih₂ =>
    intro hg ρ m b b'
    simp only [Temp.guarded, Bool.and_eq_true] at hg
    simp only [Temp.Sat]
    exact or_congr (not_congr (ih₁ hg.1 ρ m _ _)) (ih₂ hg.2 ρ m b b')
  | always φ _ =>
    intro _ ρ m b b'
    have := Temp.sat_stutter (M := M) hf h (.always φ) ρ m
    simp only [Temp.Sat] at this ⊢
    exact ⟨this.2.2, this.2.1⟩
  | eventually φ _ =>
    intro _ ρ m b b'
    have := Temp.sat_stutter (M := M) hf h (.eventually φ) ρ m
    simp only [Temp.Sat] at this ⊢
    exact ⟨this.2.2, this.2.1⟩
  | leadsTo φ ψ _ _ =>
    intro _ ρ m b b'
    have := Temp.sat_stutter (M := M) hf h (.leadsTo φ ψ) ρ m
    simp only [Temp.Sat] at this ⊢
    exact ⟨this.2.2, this.2.1⟩
  | all x d φ ih =>
    intro hg ρ m b b'
    simp only [Temp.Sat]
    exact exists_congr fun vs => and_congr Iff.rfl
      (forall_congr' fun v => imp_congr Iff.rfl (ih hg (ρ.extend x v) m b b'))
  | any x d φ ih =>
    intro hg ρ m b b'
    simp only [Temp.Sat]
    exact exists_congr fun vs => and_congr Iff.rfl
      (exists_congr fun v => and_congr Iff.rfl (ih hg (ρ.extend x v) m b b'))

/-- **A guarded formula does not tell a behaviour from a stuttering expansion of it.** -/
theorem Temp.sat_stutterRefines {M : Model} {σ₁ σ₂ : Behavior Val} (hr : StutterRefines σ₁ σ₂)
    {φ : Temp} (hg : φ.guarded = true) (ρ : ValEnv) (b : Bool) :
    φ.Sat M σ₁ ρ b 0 ↔ φ.Sat M σ₂ ρ b 0 := by
  obtain ⟨f, hf, h⟩ := hr
  have := Temp.sat_guarded (M := M) hf h φ hg ρ 0 b b
  rwa [hf.zero] at this

/-! ## A property of the workload, on the substituted model -/

/-- A step predicate of the workload's state on paired states: `b` where the workload's
state does not change. -/
def fxStep (b : Bool) (e : Expr) : Expr :=
  .ite (.eq (.fst (.var "self")) (.fst (.var "next"))) (.boolLit b)
    (.letIn "self" (.fst (.var "self")) (.letIn "next" (.fst (.var "next")) e))

/-- **A property of the workload's state, as a property of the substituted model.** `box` is
the reading of the step predicates at this point (`Temp.Sat`): a step that leaves the
workload's state alone is a stutter of the property, though the handler's state changes. -/
def Temp.fx : Bool → Temp → Temp
  | _, .state e => .state (fxMap e)
  | b, .step e => .step (fxStep b e)
  | b, .not φ => .not (φ.fx (!b))
  | b, .and φ ψ => .and (φ.fx b) (ψ.fx b)
  | b, .or φ ψ => .or (φ.fx b) (ψ.fx b)
  | b, .imp φ ψ => .imp (φ.fx (!b)) (ψ.fx b)
  | _, .always φ => .always (φ.fx true)
  | _, .eventually φ => .eventually (φ.fx false)
  | _, .leadsTo φ ψ => .leadsTo (φ.fx false) (ψ.fx false)
  | b, .all x d φ => .all x d (φ.fx b)
  | b, .any x d φ => .any x d (φ.fx b)

theorem fxMap_st {M : Model} (ρ : ValEnv) (e : Expr) (d c : Val) :
    M.ev (stEnv ρ (.pair d c)) (fxMap e) = M.ev (stEnv ρ d) e := by
  have : ((stEnv ρ (.pair d c)).extend "self" d) = stEnv ρ d := by
    funext y; simp only [stEnv, ValEnv.extend]; split <;> rfl
  simp only [Model.ev, fxMap, evalM, stEnv, ValEnv.extend, ↓reduceIte]
  exact congrArg (fun ρ => evalM M.cfg .empty ρ e) this

theorem fxStep_sp {M : Model} (ρ : ValEnv) (b : Bool) (e : Expr) (d c d' c' : Val) :
    M.ev (spEnv ρ (.pair d c) (.pair d' c')) (fxStep b e) =
      if d = d' then .ok (.bool b) else M.ev (spEnv ρ d d') e := by
  have : ((((spEnv ρ (.pair d c) (.pair d' c')).extend "self" d).extend "next" d')) =
      spEnv ρ d d' := by
    funext y; simp only [spEnv, ValEnv.extend]
    by_cases h1 : y = "next" <;> by_cases h2 : y = "self" <;> simp [h1, h2]
  have hn : ("self" : Var) ≠ "next" := by decide
  simp only [Model.ev, fxStep, evalM, spEnv, ValEnv.extend, ↓reduceIte, hn]
  by_cases hd : d = d'
  · simp [hd]
  · simp only [hd, ↓reduceIte, decide_false]
    exact congrArg (fun ρ => evalM M.cfg .empty ρ e) this

/-- **The lifted property on paired states is the property on the workload's states.** -/
theorem fx_sat {M : Model} {σ : Behavior Val} {ds cs : Behavior Val}
    (hσ : ∀ k, σ k = .pair (ds k) (cs k)) : ∀ (φ : Temp) (ρ : ValEnv) (b : Bool) (k : Nat),
    (φ.fx b).Sat M σ ρ b k ↔ φ.Sat M ds ρ b k := by
  intro φ
  induction φ with
  | state e => intro ρ b k; simp only [Temp.fx, Temp.Sat, hσ k, fxMap_st]
  | step e =>
    intro ρ b k
    have hp : σ (k + 1) = σ k → ds (k + 1) = ds k := fun h => by
      rw [hσ, hσ] at h; injection h
    cases b with
    | true =>
      simp only [Temp.fx, Temp.Sat, ↓reduceIte]
      rw [hσ k, hσ (k + 1), fxStep_sp, ← hσ k, ← hσ (k + 1)]
      by_cases hd : ds k = ds (k + 1)
      · simp only [hd, ↓reduceIte, or_true, true_or]
      · simp only [hd, ↓reduceIte]
        exact or_congr ⟨fun h => absurd (hp h).symm hd, fun h => absurd h.symm hd⟩ Iff.rfl
    | false =>
      simp only [Temp.fx, Temp.Sat, Bool.false_eq_true, ↓reduceIte]
      rw [hσ k, hσ (k + 1), fxStep_sp, ← hσ k, ← hσ (k + 1)]
      by_cases hd : ds k = ds (k + 1)
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        exact and_congr ⟨fun _ h => hd h.symm, fun _ h => hd (hp h).symm⟩ Iff.rfl
  | not φ ih => intro ρ b k; simp only [Temp.fx, Temp.Sat]; exact not_congr (ih ρ _ k)
  | and φ ψ ih₁ ih₂ =>
    intro ρ b k; simp only [Temp.fx, Temp.Sat]; exact and_congr (ih₁ ρ b k) (ih₂ ρ b k)
  | or φ ψ ih₁ ih₂ =>
    intro ρ b k; simp only [Temp.fx, Temp.Sat]; exact or_congr (ih₁ ρ b k) (ih₂ ρ b k)
  | imp φ ψ ih₁ ih₂ =>
    intro ρ b k; simp only [Temp.fx, Temp.Sat]
    exact or_congr (not_congr (ih₁ ρ _ k)) (ih₂ ρ b k)
  | always φ ih =>
    intro ρ b k; simp only [Temp.fx, Temp.Sat]
    exact forall_congr' fun m => imp_congr Iff.rfl (ih ρ true m)
  | eventually φ ih =>
    intro ρ b k; simp only [Temp.fx, Temp.Sat]
    exact exists_congr fun m => and_congr Iff.rfl (ih ρ false m)
  | leadsTo φ ψ ih₁ ih₂ =>
    intro ρ b k; simp only [Temp.fx, Temp.Sat]
    exact forall_congr' fun m => imp_congr Iff.rfl (or_congr (not_congr (ih₁ ρ false m))
      (exists_congr fun n => and_congr Iff.rfl (ih₂ ρ false n)))
  | all x d φ ih =>
    intro ρ b k; simp only [Temp.fx, Temp.Sat]
    exact exists_congr fun vs => and_congr Iff.rfl
      (forall_congr' fun v => imp_congr Iff.rfl (ih (ρ.extend x v) b k))
  | any x d φ ih =>
    intro ρ b k; simp only [Temp.fx, Temp.Sat]
    exact exists_congr fun vs => and_congr Iff.rfl
      (exists_congr fun v => and_congr Iff.rfl (ih (ρ.extend x v) b k))

/-! ## The driver's assumption, and the matched fair behaviour -/

/-- **The sub-action hypothesis**: at the reachable states, every step of a fairness action
is a step of `next`. Stronger than `Model.SubAction`, which asks for one such step. -/
def Model.FairSub (M : Model) : Prop :=
  ∀ s, Reachable M.Init M.Next s → ∀ a ∈ M.fairness, ∀ s', M.Act a.act s s' → M.Next s s'

/-- `Model.FairSub` at the states of `t`. -/
def fairSubOn (M : Model) (t : VTree) : Bool :=
  t.all fun x =>
    let nx := succs M M.next x
    M.fairness.all fun a => (succs M a.act x).all (memB · nx)

theorem fairSubOn_sound {M : Model} {t : VTree}
    (ht : ∀ s, Reachable M.Init M.Next s → s ∈ t.toList) (h : fairSubOn M t = true) :
    M.FairSub := by
  intro s hs a ha s' hact
  have hx := VTree.all_sound h s (ht s hs)
  simp only [List.all_eq_true] at hx
  exact memB_iff.1 (hx a ha s' (mem_succs.2 hact))

namespace FxModel

variable {τ V : Type}

/-- The model's own handler can take `fair i`, by a step that changes the world, from a world
related to `w` (`Composed`'s `ModelCan`). -/
def Can (F : FxModel) (R : τ → Val → Prop) (i : Nat) : Val × τ → Prop :=
  F.emodel.ModelCan R (hdOf F.cfg F.ops) id (.fair i)

/-- What is asked of the driver's view `v`: two worlds with the same workload state whose
handler states are related to one handler state of the model look the same. A step that `v`
sees is then matched by a step of the model that changes its world. -/
def Sees (R : τ → Val → Prop) (v : Val × τ → V) : Prop :=
  ∀ (w w' : Val × τ) (c : Val), R w.2 c → R w'.2 c → w'.1 = w.1 → v w' = v w

/-- The workload's state is such a view, for every relation. -/
theorem sees_fst (R : τ → Val → Prop) : Sees R (Prod.fst : Val × τ → Val) :=
  fun _ _ _ _ _ h => h

/-- The whole world is such a view when the handler's state determines the model's. -/
theorem sees_id {R : τ → Val → Prop} (hR : ∀ t t' c, R t c → R t' c → t' = t) :
    Sees R (id : Val × τ → Val × τ) :=
  fun _ _ c h h' hd => Prod.ext hd (hR _ _ c h h')

/-- **The driver serves the model's fairness actions** on the behaviour `b`: for each
fairness action `i`, if the model's handler could take `fair i` from a related world from
some point on (weak fairness; infinitely often, strong fairness), a step of `fair i` that
the view `v` sees follows. An assumption about the driver and its scheduler; no finite log
refutes it. -/
def Served (F : FxModel) (R : τ → Val → Prop) (h : Handler FxOp τ Unit) (v : Val × τ → V)
    (b : TypedTLA.Behavior (Val × τ)) : Prop :=
  ∀ i p, F.fairness[i]? = some p →
    if p.1 = true then F.emodel.SServed h v (F.Can R i) (.fair i) b
    else F.emodel.Served h v (F.Can R i) (.fair i) b

theorem fairLabels_mem (F : FxModel) {i : Nat} {p : Bool × FAct}
    (hp : F.fairness[i]? = some p) : FxLab.fair i ∈ F.emodel.labels := by
  have hi : i < F.fairness.length := (List.getElem?_eq_some_iff.1 hp).1
  exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

/-- **A served behaviour is matched by a fair behaviour of the substituted model** (the
lockstep instance of `EModel.hidden_served_subst_seg`: neither handler has hidden steps). The
match is up to stuttering on the workload's states, and relates the handlers' states at the
matched positions. -/
theorem served_subst (F : FxModel) (hw : F.wfB = true) (hf : F.fwfB = true)
    (hsub : F.subst.FairSub) {R : τ → Val → Prop} {h : Handler FxOp τ Unit} {t₀ : τ}
    (hc : F.Conforms R h t₀) {v : Val × τ → V} (hv : Sees R v)
    {b : TypedTLA.Behavior (Val × τ)} (hb : F.Behavior h t₀ b) (hS : F.Served R h v b) :
    ∃ b₂ : TypedTLA.Behavior (Val × Val), F.subst.FairBehavior (fun n => pairOf (b₂ n)) ∧
      ∃ g, Leslie.StutterExpands g (fun n => (b₂ n).1) (fun k => (b k).1) ∧
        ∀ k, R (b k).2 (b₂ (g k)).2 := by
  let hd := hdOf F.cfg F.ops
  -- the model's `init`, matched; the rest starts from the two worlds after it
  obtain ⟨w0, hs0, hR0⟩ :=
    EModel.step_sim F.emodel hc.sim .init (w₂ := (pre, pre)) ⟨rfl, hc.init⟩ hb.1
  let M : EModel FxOp Val Unit FxLab := { F.emodel with init := fun d => d = (b 0).1 }
  let wf : FxLab → Prop := fun l => ∃ i p, l = .fair i ∧ F.fairness[i]? = some p ∧ p.1 = false
  let sf : FxLab → Prop := fun l => ∃ i p, l = .fair i ∧ F.fairness[i]? = some p ∧ p.1 = true
  have hl : ∀ l, wf l ∨ sf l → l ∈ M.labels := by
    rintro l (⟨i, p, rfl, hp, -⟩ | ⟨i, p, rfl, hp, -⟩) <;> exact F.fairLabels_mem hp
  have hbM : M.HBehavior h (fun t => t = (b 0).2) (fun _ _ => False) b :=
    (EModel.hbehavior_iff M h _ _ b).2 ⟨⟨rfl, rfl⟩, fun k => (hb.2 k).elim
      (fun hn => .inl (.inl ⟨.next, List.mem_cons_self, hn⟩)) (fun he => .inr he.symm)⟩
  obtain ⟨b₂, ⟨hb₂, hwf, hsf⟩, g, hx, hRg⟩ := EModel.hidden_served_subst_seg
    (v₁ := v) (v₂ := (id : Val × Val → Val × Val)) (wf := wf) (sf := sf)
    (I₁ := fun t => t = (b 0).2) (I₂ := fun c => c = w0.2) (H₂ := fun _ _ => False)
    (Q := fun l => M.ModelCan R hd id l) M hc.sim hl
    (fun t₁ (ht : t₁ = (b 0).2) => ⟨w0.2, rfl, ht ▸ hR0.2⟩)
    (fun w₁ w₁' w₂ w₂' hR hR' hne heq => by
      have heq' : w₂' = w₂ := heq
      exact hne (hv w₁ w₁' w₂.2 hR.2 (heq' ▸ hR'.2) (by rw [hR'.1, heq', ← hR.1])))
    (fun l _ => EModel.reflectsInto_modelCan M R hd id l)
    (fun _ _ _ _ hh => hh.2.elim) hbM
    (fun l ⟨i, p, hl, hp, hp1⟩ => by
      subst hl
      have := hS i p hp
      simp only [hp1, Bool.false_eq_true, ↓reduceIte] at this
      exact this)
    (fun l ⟨i, p, hl, hp, hp1⟩ => by
      subst hl
      have := hS i p hp
      simp only [hp1, ↓reduceIte] at this
      exact this)
  obtain ⟨⟨hi1, hi2⟩, hst⟩ := (EModel.hbehavior_iff M hd _ _ b₂).1 hb₂
  have h0 : F.subst.Init (pairOf (b₂ 0)) := by
    have : b₂ 0 = w0 := Prod.ext ((show (b₂ 0).1 = (b 0).1 from hi1).trans hR0.1) hi2
    rw [this]
    exact (F.init_iff hw w0.1 w0.2).1 hs0
  have hstep : ∀ k, Reachable F.subst.Init F.subst.Next (pairOf (b₂ k)) →
      F.subst.Next (pairOf (b₂ k)) (pairOf (b₂ (k + 1))) ∨
        pairOf (b₂ (k + 1)) = pairOf (b₂ k) := by
    intro k hr
    rcases hst k with (⟨l, hlm, hs⟩ | hh) | he
    · rcases List.mem_cons.1 hlm with rfl | hlm
      · exact .inl ((F.step_next_iff hw _ _ _ _).1 hs)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hlm
        have hi' : i < F.fairness.length := List.mem_range.1 hi
        have hact := (F.step_fair_iff hw hf i _ _ _ _).1 hs
        refine .inl (hsub _ hr ⟨F.fairness[i].1, F.fairSubst i⟩ ?_ _ hact)
        refine List.mem_map.2 ⟨F.fairness[i], List.getElem_mem hi', ?_⟩
        simp [fairSubst, fairAct, List.getElem?_eq_getElem hi']
    · exact hh.2.elim
    · exact .inr (by rw [← he])
  have hreach : ∀ k, Reachable F.subst.Init F.subst.Next (pairOf (b₂ k)) := by
    intro k
    induction k with
    | zero => exact .init h0
    | succ k ih => exact .step ih (hstep k ih)
  refine ⟨b₂, ⟨h0, fun k => hstep k (hreach k), fun a ha => ?_⟩, g, hx, fun k => (hRg k).2⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hi' : i < F.fairness.length := by simpa [Model.Fairness, subst] using hi
  have hp : F.fairness[i]? = some F.fairness[i] := List.getElem?_eq_getElem hi'
  obtain ⟨a', ha', hiff⟩ := F.fairOn_iff hw hf hp b₂
  have : F.subst.Fairness[i] = a' :=
    Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans ha')
  rw [this, hiff]
  by_cases hs : F.fairness[i].1 = true
  · simp only [hs, ↓reduceIte]; exact hsf _ ⟨i, _, rfl, hp, hs⟩
  · simp only [hs]; exact hwf _ ⟨i, _, rfl, hp, by simpa using hs⟩

end FxModel

end Pipeline
