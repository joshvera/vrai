import Composed.Effects

/-!
# Running a step program inside a bigger state

`liftAct F x` runs `x : Act σ ε α` inside a state `ρ`: each step reads its part of the state with
`F.get`, puts a good result back with `F.ok`, and puts an error back with `F.err`, which may also
drop it. One theorem, `run_liftAct`, says what a lifted run is: a run of `x` on the part, with
its outcome put back.

Two instances use it:

* a lawful **lens** (`Lens`, `zoom`): a handler written over its own state `τ` runs inside the
  model's state (`Handler.at`), and its contracts move with it (`refines_at`, `within_at`,
  `covers_at`);
* the **world** `ρ × τ` of a workload over its own state `ρ` and a handler over `τ`
  (`Prog.lift` with `Lens.fst`, `Handler.at` with `Lens.snd`). The workload cannot read or write
  the handler's state, by construction, and that is the frame: `psim_world` and `hsim_world`
  give the simulation the driver theorem needs (`Prog.verdict_accepts`);
* the **log replay** of `EffectReplay.lean`, whose state carries the log still to be matched.
-/

namespace Composed

/-- Keep the elements `g` maps to `some`. -/
def Dom.filterMap {τ τ' : Type} (g : τ → Option τ') : Dom τ → Dom τ'
  | .list xs => .list (xs.filterMap g)
  | .pred p => .pred fun y => ∃ x, p x ∧ g x = some y

theorem Dom.mem_filterMap {τ τ' : Type} {g : τ → Option τ'} {d : Dom τ} {y : τ'} :
    (d.filterMap g).Mem y ↔ ∃ x, d.Mem x ∧ g x = some y := by
  cases d with
  | list xs =>
    show y ∈ xs.filterMap g ↔ _
    rw [List.mem_filterMap]
    rfl
  | pred p => exact Iff.rfl

/-- How a part `σ` sits in a whole `ρ`. -/
structure Lift (ρ σ ε : Type) where
  get : ρ → σ
  ok : ρ → σ → ρ
  err : ρ → ε → σ → Option ρ
  get_ok : ∀ r s, get (ok r s) = s
  ok_ok : ∀ r s s', ok (ok r s) s' = ok r s'
  ok_get : ∀ r, ok r (get r) = r
  err_ok : ∀ r s, err (ok r s) = err r

namespace Lift

variable {ρ σ ε α : Type}

/-- Put an outcome of the part back into the whole, from `r`. -/
def out (F : Lift ρ σ ε) (r : ρ) : Out σ ε α → Option (Out ρ ε α)
  | .ok a s => some (.ok a (F.ok r s))
  | .err e s => (F.err r e s).map (Out.err e)

theorem out_ok (F : Lift ρ σ ε) (r : ρ) (s : σ) :
    (F.out (F.ok r s) : Out σ ε α → Option (Out ρ ε α)) = F.out r := by
  funext o
  cases o with
  | ok a s' => simp only [out, F.ok_ok]
  | err e s' => simp only [out, F.err_ok]

end Lift

namespace Act

variable {ρ σ ε α β : Type}

/-- Run `x` on the part of the state that `F` picks out. -/
def liftAct (F : Lift ρ σ ε) : {α : Type} → Act σ ε α → Act ρ ε α
  | _, .step f => .step fun r => (f (F.get r)).filterMap (F.out r)
  | _, .bind x g => .bind (liftAct F x) (fun a => liftAct F (g a))
  | _, .loop k a => .loop (fun a => liftAct F (k a)) a

theorem run_bind_congr {x : Act σ ε α} {f g : α → Act σ ε β}
    (hfg : ∀ a s o, (f a).Run s o ↔ (g a).Run s o) {s : σ} {o : Out σ ε β} :
    (Act.bind x f).Run s o ↔ (Act.bind x g).Run s o := by
  rw [run_bind, run_bind]
  constructor
  · rintro (⟨a, s', hx, hf⟩ | h)
    · exact Or.inl ⟨a, s', hx, (hfg a s' o).1 hf⟩
    · exact Or.inr h
  · rintro (⟨a, s', hx, hf⟩ | h)
    · exact Or.inl ⟨a, s', hx, (hfg a s' o).2 hf⟩
    · exact Or.inr h

/-- Lifted runs, from the part to the whole. -/
theorem liftAct_of_run (F : Lift ρ σ ε) {α : Type} {x : Act σ ε α} {s : σ} {o : Out σ ε α}
    (hr : x.Run s o) : ∀ (r : ρ) (o' : Out ρ ε α), F.get r = s → F.out r o = some o' →
      (liftAct F x).Run r o' := by
  induction hr with
  | step hm =>
    intro r o' hs ho
    subst hs
    exact Run.step (Dom.mem_filterMap.2 ⟨_, hm, ho⟩)
  | @bindOk _ _ x f s s₁ a o hx hf ihx ihf =>
    intro r o' hs ho
    refine Run.bindOk (ihx r (.ok a (F.ok r s₁)) hs rfl) ?_
    exact ihf (F.ok r s₁) o' (F.get_ok r s₁) (by rw [F.out_ok]; exact ho)
  | @bindErr _ _ x f s s₁ e hx ihx =>
    intro r o' hs ho
    cases hev : F.err r e s₁ with
    | none => simp [Lift.out, hev] at ho
    | some r' =>
      simp only [Lift.out, hev, Option.map_some, Option.some.injEq] at ho
      subst ho
      exact Run.bindErr (ihx r (.err e r') hs (by simp [Lift.out, hev]))
  | @loop _ _ k a s o hl ih =>
    intro r o' hs ho
    refine Run.loop ?_
    have h₁ := ih r o' hs ho
    simp only [liftAct] at h₁
    refine (run_bind_congr (fun r' t o'' => ?_)).1 h₁
    cases r' with
    | inl a' => exact Iff.rfl
    | inr b =>
      show (liftAct F (Act.pure b)).Run t o'' ↔ (Act.pure b : Act ρ ε _).Run t o''
      unfold Act.pure
      rw [run_det]
      simp only [det, liftAct, run_step]
      rw [Dom.mem_filterMap]
      constructor
      · rintro ⟨o₀, hm, he⟩
        have : o₀ = Out.ok b (F.get t) := List.mem_singleton.1 hm
        subst this
        simp only [Lift.out, F.ok_get, Option.some.injEq] at he
        exact he.symm
      · intro he
        exact ⟨_, List.mem_singleton.2 rfl, by simp only [Lift.out, F.ok_get, he]⟩

/-- Lifted runs, from the whole to the part. -/
theorem run_of_liftAct (F : Lift ρ σ ε) {α : Type} {y : Act ρ ε α} {r : ρ} {o' : Out ρ ε α}
    (hr : y.Run r o') : ∀ (x : Act σ ε α),
      (liftAct F x = y ∨
        ∃ (γ : Type) (k : γ → Act σ ε (γ ⊕ α)) (a : γ),
          x = Act.bind (k a) (Act.again k) ∧
          y = Act.bind (liftAct F (k a)) (Act.again fun a => liftAct F (k a))) →
      ∃ o, x.Run (F.get r) o ∧ F.out r o = some o' := by
  induction hr with
  | @step _ f r o' hm =>
    intro x hx
    rcases hx with hx | ⟨γ, k, a, rfl, hy⟩
    · cases x with
      | step g =>
        simp only [liftAct] at hx
        cases hx
        obtain ⟨o, ho, he⟩ := Dom.mem_filterMap.1 hm
        exact ⟨o, Run.step ho, he⟩
      | bind => simp only [liftAct] at hx; cases hx
      | loop => simp only [liftAct] at hx; cases hx
    · cases hy
  | @bindOk _ _ y g r r₁ b o' hy hg ihy ihg =>
    intro x hx
    rcases hx with hx | ⟨γ, k, a, rfl, hy'⟩
    · cases x with
      | step => simp only [liftAct] at hx; cases hx
      | loop => simp only [liftAct] at hx; cases hx
      | bind x₁ g₁ =>
        simp only [liftAct] at hx
        cases hx
        obtain ⟨o₁, h₁, he₁⟩ := ihy x₁ (Or.inl rfl)
        cases o₁ with
        | err e s => cases hev : F.err r e s <;> simp [Lift.out, hev] at he₁
        | ok a₁ s₁ =>
          simp only [Lift.out, Option.some.injEq, Out.ok.injEq] at he₁
          obtain ⟨rfl, rfl⟩ := he₁
          obtain ⟨o₂, h₂, he₂⟩ := ihg (g₁ a₁) (Or.inl rfl)
          rw [F.get_ok, F.out_ok] at *
          exact ⟨o₂, Run.bindOk h₁ h₂, he₂⟩
    · cases hy'
      obtain ⟨o₁, h₁, he₁⟩ := ihy (k a) (Or.inl rfl)
      cases o₁ with
      | err e s => cases hev : F.err r e s <;> simp [Lift.out, hev] at he₁
      | ok a₁ s₁ =>
        simp only [Lift.out, Option.some.injEq, Out.ok.injEq] at he₁
        obtain ⟨rfl, rfl⟩ := he₁
        cases a₁ with
        | inl a' =>
          obtain ⟨o₂, h₂, he₂⟩ := ihg (Act.loop k a') (Or.inl rfl)
          rw [F.get_ok, F.out_ok] at *
          exact ⟨o₂, Run.bindOk h₁ h₂, he₂⟩
        | inr b' =>
          have hg' : (Act.pure b' : Act ρ ε _).Run (F.ok r s₁) o' := hg
          rw [run_pure] at hg'
          subst hg'
          refine ⟨.ok b' s₁, Run.bindOk h₁ ((run_pure).2 rfl), ?_⟩
          simp only [Lift.out]
  | @bindErr _ _ y g r r₁ e hy ihy =>
    intro x hx
    rcases hx with hx | ⟨γ, k, a, rfl, hy'⟩
    · cases x with
      | step => simp only [liftAct] at hx; cases hx
      | loop => simp only [liftAct] at hx; cases hx
      | bind x₁ g₁ =>
        simp only [liftAct] at hx
        cases hx
        obtain ⟨o₁, h₁, he₁⟩ := ihy x₁ (Or.inl rfl)
        cases o₁ with
        | ok a₁ s₁ => simp [Lift.out] at he₁
        | err e' s₁ =>
          refine ⟨.err e' s₁, Run.bindErr h₁, ?_⟩
          cases hev : F.err r e' s₁ <;> simp [Lift.out, hev] at he₁ ⊢
          exact he₁
    · cases hy'
      obtain ⟨o₁, h₁, he₁⟩ := ihy (k a) (Or.inl rfl)
      cases o₁ with
      | ok a₁ s₁ => simp [Lift.out] at he₁
      | err e' s₁ =>
        refine ⟨.err e' s₁, Run.bindErr h₁, ?_⟩
        cases hev : F.err r e' s₁ <;> simp [Lift.out, hev] at he₁ ⊢
        exact he₁
  | @loop _ _ k a r o' hl ih =>
    intro x hx
    rcases hx with hx | ⟨γ, k', a', rfl, hy'⟩
    · cases x with
      | step => simp only [liftAct] at hx; cases hx
      | bind => simp only [liftAct] at hx; cases hx
      | loop k₁ a₁ =>
        simp only [liftAct] at hx
        cases hx
        obtain ⟨o, ho, he⟩ := ih (Act.bind (k₁ _) (Act.again k₁)) (Or.inr ⟨_, k₁, _, rfl, rfl⟩)
        exact ⟨o, Run.loop ho, he⟩
    · cases hy'

/-- **What a lifted run is**: a run on the part, with its outcome put back. -/
theorem run_liftAct (F : Lift ρ σ ε) (x : Act σ ε α) (r : ρ) (o' : Out ρ ε α) :
    (liftAct F x).Run r o' ↔ ∃ o, x.Run (F.get r) o ∧ F.out r o = some o' :=
  ⟨fun h => run_of_liftAct F h x (Or.inl rfl),
   fun ⟨_, ho, he⟩ => liftAct_of_run F ho r o' rfl he⟩

/-- Lifting keeps a program listed, so the evaluator stays complete. -/
theorem listed_liftAct (F : Lift ρ σ ε) : ∀ {α : Type} (x : Act σ ε α), x.Listed →
    (liftAct F x).Listed := by
  intro α x
  induction x with
  | step f =>
    intro hl r
    obtain ⟨xs, hxs⟩ := hl (F.get r)
    exact ⟨xs.filterMap (F.out r), by simp only [hxs, Dom.filterMap]⟩
  | bind x g ihx ihg => intro hl; exact ⟨ihx hl.1, fun a => ihg a (hl.2 a)⟩
  | loop k a ih => intro hl a'; exact ih a' (hl a')

end Act

/-! ## Lenses -/

/-- A lawful lens from a whole state `σ` to a part `τ`. -/
structure Lens (σ τ : Type) where
  get : σ → τ
  set : σ → τ → σ
  get_set : ∀ s t, get (set s t) = t
  set_get : ∀ s, set s (get s) = s
  set_set : ∀ s t t', set (set s t) t' = set s t'

/-- A lens as a lift that keeps every outcome. -/
def Lens.lift {σ τ : Type} (ε : Type) (L : Lens σ τ) : Lift σ τ ε where
  get := L.get
  ok := L.set
  err r _ t := some (L.set r t)
  get_ok := L.get_set
  ok_ok := L.set_set
  ok_get := L.set_get
  err_ok r s := by funext e t; simp only [L.set_set]

/-- Map the state of an outcome. -/
def Out.mapState {σ σ' ε α : Type} (f : σ → σ') : Out σ ε α → Out σ' ε α
  | .ok a s => .ok a (f s)
  | .err e s => .err e (f s)

namespace Act

variable {σ τ ε α : Type}

/-- Run a program over the part `τ` inside the whole state `σ`. -/
def zoom (L : Lens σ τ) (x : Act τ ε α) : Act σ ε α := liftAct (L.lift ε) x

/-- Lifting through a lens is zooming. -/
@[simp] theorem liftAct_lens (L : Lens σ τ) (x : Act τ ε α) : liftAct (L.lift ε) x = zoom L x :=
  rfl

/-- **A zoomed run is a run on the part, with the rest of the state untouched.** -/
theorem run_zoom (L : Lens σ τ) (x : Act τ ε α) (s : σ) (o : Out σ ε α) :
    (zoom L x).Run s o ↔ ∃ o', x.Run (L.get s) o' ∧ o = o'.mapState (L.set s) := by
  unfold zoom
  rw [run_liftAct]
  constructor
  · rintro ⟨o', ho, he⟩
    refine ⟨o', ho, ?_⟩
    cases o' <;> simp [Lift.out, Lens.lift, Out.mapState] at he ⊢ <;> exact he.symm
  · rintro ⟨o', ho, rfl⟩
    refine ⟨o', ho, ?_⟩
    cases o' <;> simp [Lift.out, Lens.lift, Out.mapState]

/-- The precondition of a zoomed program is the part's, with the rest of the state fixed. -/
theorem wlp_zoom (L : Lens σ τ) (x : Act τ ε α) (Q : α → σ → Prop) (Er : ε → σ → Prop)
    (s : σ) :
    (zoom L x).wlp Q Er s ↔
      x.wlp (fun a t => Q a (L.set s t)) (fun e t => Er e (L.set s t)) (L.get s) := by
  constructor
  · intro h o ho
    have := h (o.mapState (L.set s)) ((run_zoom L x s _).2 ⟨o, ho, rfl⟩)
    cases o <;> exact this
  · intro h o ho
    obtain ⟨o', ho', rfl⟩ := (run_zoom L x s o).1 ho
    have := h o' ho'
    cases o' <;> exact this

end Act

/-- A handler written over its own state `τ`, run inside the model's state through `L`. -/
def Handler.at {E : Type → Type} {σ τ ε : Type} (L : Lens σ τ) (h : Handler E τ ε) :
    Handler E σ ε := fun _ c => Act.zoom L (h _ c)

namespace Handler

variable {E : Type → Type} {σ τ ε : Type}

/-- A specification over the handler's own state, read in the model's state. -/
def _root_.Composed.OpSpec.at (L : Lens σ τ) (sp : OpSpec E τ ε) : OpSpec E σ ε :=
  fun β c Q Er s => sp β c (fun b t => Q b (L.set s t)) (fun e t => Er e (L.set s t)) (L.get s)

/-- Refinement moves from the handler's state to the model's. -/
theorem refines_at (L : Lens σ τ) {h : Handler E τ ε} {sp : OpSpec E τ ε}
    (hr : Prog.Refines h sp) : Prog.Refines (Handler.at L h) (OpSpec.at L sp) := by
  intro β c Q Er s hs
  show (Act.zoom L (h β c)).wlp Q Er s
  rw [Act.wlp_zoom]
  exact hr β c _ _ _ hs

/-- Outcome inclusion moves from the handler's state to the model's. -/
theorem within_at (L : Lens σ τ) {h₁ h₂ : Handler E τ ε} (hw : Prog.Within h₁ h₂) :
    Prog.Within (Handler.at L h₁) (Handler.at L h₂) := by
  intro β c s o ho
  obtain ⟨o', ho', rfl⟩ := (Act.run_zoom L (h₁ β c) s o).1 ho
  exact (Act.run_zoom L (h₂ β c) s _).2 ⟨o', hw β c _ o' ho', rfl⟩

/-- So does coverage. -/
theorem covers_at (L : Lens σ τ) {h₁ h₂ : Handler E τ ε} (hc : Prog.Covers h₁ h₂) :
    Prog.Covers (Handler.at L h₁) (Handler.at L h₂) := by
  intro β c s b s' ho
  obtain ⟨o', ho', he⟩ := (Act.run_zoom L (h₂ β c) s _).1 ho
  cases o' with
  | ok b' t =>
    simp only [Out.mapState, Out.ok.injEq] at he
    obtain ⟨h1, h2⟩ := he
    subst h1 h2
    exact (Act.run_zoom L (h₁ β c) s _).2 ⟨.ok _ t, hc β c _ _ t ho', rfl⟩
  | err e t => simp [Out.mapState] at he

end Handler

/-! ## Worlds: a workload and a handler, each over its own state -/

/-- The first component of a pair. -/
def Lens.fst (ρ τ : Type) : Lens (ρ × τ) ρ where
  get := Prod.fst
  set r s := (s, r.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The second component of a pair. -/
def Lens.snd (ρ τ : Type) : Lens (ρ × τ) τ where
  get := Prod.snd
  set r t := (r.1, t)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

namespace Prog

variable {E : Type → Type} {ε : Type}

/-- Run every step-layer part of a program through `F`; operations are unchanged. -/
def lift {ρ' ρ : Type} (F : Lift ρ' ρ ε) : {α : Type} → Prog E ρ ε α → Prog E ρ' ε α
  | _, .act x => .act (Act.liftAct F x)
  | _, .op c => .op c
  | _, .bind x f => .bind (lift F x) (fun a => lift F (f a))
  | _, .loop k a => .loop (fun a => lift F (k a)) a

/-- A workload over `ρ`, placed in the world `ρ × τ`: it sees only its own part. -/
abbrev inWorld (τ : Type) {ρ α : Type} (x : Prog E ρ ε α) : Prog E (ρ × τ) ε α :=
  lift ((Lens.fst ρ τ).lift ε) x

variable {ρ τ₁ τ₂ : Type}

/-- Related worlds: the same workload state, related handler states. -/
def World (R : τ₁ → τ₂ → Prop) (w₁ : ρ × τ₁) (w₂ : ρ × τ₂) : Prop := w₁.1 = w₂.1 ∧ R w₁.2 w₂.2

/-- **The frame, by construction**: a workload simulates itself across worlds whose handler
parts are related by any `R`. -/
theorem psim_world (R : τ₁ → τ₂ → Prop) : ∀ {α : Type} (x : Prog E ρ ε α),
    PSim (World R) (inWorld τ₁ x) (inWorld τ₂ x)
  | _, .act x => .act fun w₁ w₂ o₁ hR ho => by
      obtain ⟨o, ho', rfl⟩ := (Act.run_zoom (Lens.fst ρ τ₁) x w₁ o₁).1 ho
      refine ⟨o.mapState ((Lens.fst ρ τ₂).set w₂),
        (Act.run_zoom (Lens.fst ρ τ₂) x w₂ _).2 ⟨o, ?_, rfl⟩, ?_⟩
      · have : (Lens.fst ρ τ₂).get w₂ = (Lens.fst ρ τ₁).get w₁ := hR.1.symm
        rw [this]; exact ho'
      · cases o <;> exact ⟨rfl, rfl, hR.2⟩
  | _, .op c => .op c
  | _, .bind x f => .bind (psim_world R x) (fun a => psim_world R (f a))
  | _, .loop k a => .loop (fun a => psim_world R (k a)) a

/-- **The frame for a handler in a product state**: handlers over their own states that
simulate each other do so in any product, whatever relates the other components. -/
theorem hsim_snd {ρ₁ ρ₂ : Type} {S : ρ₁ → ρ₂ → Prop} {R : τ₁ → τ₂ → Prop}
    {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε} (hh : HSim R h₁ h₂) :
    HSim (fun (w₁ : ρ₁ × τ₁) (w₂ : ρ₂ × τ₂) => S w₁.1 w₂.1 ∧ R w₁.2 w₂.2)
      (Handler.at (Lens.snd ρ₁ τ₁) h₁) (Handler.at (Lens.snd ρ₂ τ₂) h₂) := by
  intro β c w₁ w₂ b w₁' hR ho
  obtain ⟨o, ho', he⟩ := (Act.run_zoom (Lens.snd ρ₁ τ₁) (h₁ β c) w₁ _).1 ho
  cases o with
  | err _ _ => cases he
  | ok b' t =>
    cases he
    obtain ⟨t₂, ho₂, hR'⟩ := hh β c _ _ _ _ hR.2 ho'
    exact ⟨(Lens.snd ρ₂ τ₂).set w₂ t₂, (Act.run_zoom _ _ _ _).2 ⟨.ok b t₂, ho₂, rfl⟩, hR.1, hR'⟩

/-- The mirror of `hsim_snd`, for a handler in the first component. -/
theorem hsim_fst {ρ₁ ρ₂ : Type} {S : ρ₁ → ρ₂ → Prop} {R : τ₁ → τ₂ → Prop}
    {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε} (hh : HSim R h₁ h₂) :
    HSim (fun (w₁ : τ₁ × ρ₁) (w₂ : τ₂ × ρ₂) => R w₁.1 w₂.1 ∧ S w₁.2 w₂.2)
      (Handler.at (Lens.fst τ₁ ρ₁) h₁) (Handler.at (Lens.fst τ₂ ρ₂) h₂) := by
  intro β c w₁ w₂ b w₁' hR ho
  obtain ⟨o, ho', he⟩ := (Act.run_zoom (Lens.fst τ₁ ρ₁) (h₁ β c) w₁ _).1 ho
  cases o with
  | err _ _ => cases he
  | ok b' t =>
    cases he
    obtain ⟨t₂, ho₂, hR'⟩ := hh β c _ _ _ _ hR.1 ho'
    exact ⟨(Lens.fst τ₂ ρ₂).set w₂ t₂, (Act.run_zoom _ _ _ _).2 ⟨.ok b t₂, ho₂, rfl⟩, hR', hR.2⟩

/-- Handlers over their own states that simulate each other do so in any world. -/
theorem hsim_world {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    (hh : HSim R h₁ h₂) :
    HSim (World (ρ := ρ) R) (Handler.at (Lens.snd ρ τ₁) h₁) (Handler.at (Lens.snd ρ τ₂) h₂) :=
  hsim_snd (S := Eq) hh

end Prog

/-! ## Several effects at once (Velvet's `EffSum`) -/

/-- The sum of two signatures. -/
def ESum (E F : Type → Type) : Type → Type := fun α => E α ⊕ F α

/-- Two specifications over one state, one per signature. -/
def OpSpec.sum {E F : Type → Type} {σ ε : Type} (p : OpSpec E σ ε) (q : OpSpec F σ ε) :
    OpSpec (ESum E F) σ ε
  | _, .inl c => p _ c
  | _, .inr c => q _ c

namespace Handler

variable {E F : Type → Type} {σ ε : Type}

/-- Two handlers over one state, one per signature. Handlers over their own states combine in a
product state: `sum (h.at L₁) (k.at L₂)`. -/
def sum (h : Handler E σ ε) (k : Handler F σ ε) : Handler (ESum E F) σ ε
  | _, .inl c => h _ c
  | _, .inr c => k _ c

theorem refines_sum {h : Handler E σ ε} {k : Handler F σ ε} {p : OpSpec E σ ε}
    {q : OpSpec F σ ε} (hp : Prog.Refines h p) (hq : Prog.Refines k q) :
    Prog.Refines (sum h k) (OpSpec.sum p q) := by
  intro β c
  cases c with
  | inl c => exact hp β c
  | inr c => exact hq β c

theorem hsim_sum {σ₁ σ₂ : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} {k₁ : Handler F σ₁ ε} {k₂ : Handler F σ₂ ε}
    (hh : Prog.HSim R h₁ h₂) (hk : Prog.HSim R k₁ k₂) : Prog.HSim R (sum h₁ k₁) (sum h₂ k₂) := by
  intro β c
  cases c with
  | inl c => exact hh β c
  | inr c => exact hk β c

/-- **Two drivers, two relations, one sum**: each driver simulates its model handler over its own
state, and together they simulate the sum over the product. -/
theorem hsim_pair {τ₁ τ₂ σ₁ σ₂ : Type} {R : τ₁ → τ₂ → Prop} {S : σ₁ → σ₂ → Prop}
    {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε} {k₁ : Handler F σ₁ ε} {k₂ : Handler F σ₂ ε}
    (hh : Prog.HSim R h₁ h₂) (hk : Prog.HSim S k₁ k₂) :
    Prog.HSim (fun (w₁ : τ₁ × σ₁) (w₂ : τ₂ × σ₂) => R w₁.1 w₂.1 ∧ S w₁.2 w₂.2)
      (sum (Handler.at (Lens.fst τ₁ σ₁) h₁) (Handler.at (Lens.snd τ₁ σ₁) k₁))
      (sum (Handler.at (Lens.fst τ₂ σ₂) h₂) (Handler.at (Lens.snd τ₂ σ₂) k₂)) :=
  hsim_sum (Prog.hsim_fst hh) (Prog.hsim_snd hk)

end Handler

end Composed
