import Composed.EffectReplay

/-!
# Logged runs by cases, and the frame read on logs

Three facts about `RunL` that `EffectSource.lean` uses, for any signature:

* `runL_act_iff`, `runL_op_iff`, `runL_bind_iff`: a logged run, by the shape of the program.
* `loopRun_of_runL`: a logged run of a loop is a sequence of rounds (`LoopRun`), which gives
  induction on the rounds in place of induction on the unfolding.
* `frame_runL`: in a good run of a `Framed` program over a world `ρ × τ`, under a handler placed
  at the second component, the handler's final state is its initial state after the logged
  operations, in order (`Replay`). Every workload in a world is framed (`framed_inWorld`), by
  `Act.run_zoom`. This is the frame of `psim_world` as a statement about one run and its log:
  nothing but a logged operation moves the handler, and none is undone.
-/

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α β γ : Type}

/-! ## Logged runs, by cases -/

theorem runL_act_iff {h : Handler E σ ε} {x : Act σ ε α} {s : σ} {tr : List (Event E)}
    {o : Out σ ε α} : RunL h (.act x) s tr o ↔ tr = [] ∧ x.Run s o := by
  constructor
  · intro hr
    cases hr with
    | act hx => exact ⟨rfl, hx⟩
  · rintro ⟨rfl, hx⟩
    exact .act hx

theorem runL_op_iff {h : Handler E σ ε} {c : E α} {s : σ} {tr : List (Event E)}
    {o : Out σ ε α} : RunL h (.op c) s tr o ↔ tr = o.log c ∧ (h α c).Run s o := by
  constructor
  · intro hr
    cases hr with
    | op hc => exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    exact .op hc

theorem runL_bind_iff {h : Handler E σ ε} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s : σ}
    {tr : List (Event E)} {o : Out σ ε β} :
    RunL h (.bind x f) s tr o ↔
      (∃ a s' tr₁ tr₂, RunL h x s tr₁ (.ok a s') ∧ RunL h (f a) s' tr₂ o ∧ tr = tr₁ ++ tr₂) ∨
      (∃ e s', RunL h x s tr (.err e s') ∧ o = .err e s') := by
  constructor
  · intro hr
    cases hr with
    | bindOk hx hf => exact Or.inl ⟨_, _, _, _, hx, hf, rfl⟩
    | bindErr hx => exact Or.inr ⟨_, _, hx, rfl⟩
  · rintro (⟨a, s', tr₁, tr₂, hx, hf, rfl⟩ | ⟨e, s', hx, rfl⟩)
    · exact .bindOk hx hf
    · exact .bindErr hx

/-- The logged runs of a loop, round by round. -/
inductive LoopRun (h : Handler E σ ε) {γ β : Type} (k : γ → Prog E σ ε (γ ⊕ β)) :
    γ → σ → List (Event E) → Out σ ε β → Prop where
  | again {a a' : γ} {s s' : σ} {tr₁ tr₂ : List (Event E)} {o : Out σ ε β}
      (hk : RunL h (k a) s tr₁ (.ok (.inl a') s')) (hl : LoopRun h k a' s' tr₂ o) :
      LoopRun h k a s (tr₁ ++ tr₂) o
  | done {a : γ} {b : β} {s s' : σ} {tr : List (Event E)}
      (hk : RunL h (k a) s tr (.ok (.inr b) s')) : LoopRun h k a s tr (.ok b s')
  | err {a : γ} {e : ε} {s s' : σ} {tr : List (Event E)}
      (hk : RunL h (k a) s tr (.err e s')) : LoopRun h k a s tr (.err e s')

theorem loopRun_of_runL_aux {h : Handler E σ ε} {α : Type} {x : Prog E σ ε α} {s : σ}
    {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h x s tr o) :
    ∀ {γ : Type} (k : γ → Prog E σ ε (γ ⊕ α)) (a : γ),
      (x = .loop k a ∨ x = .bind (k a) (again k)) → LoopRun h k a s tr o := by
  induction hr with
  | act hx => intro γ k a heq; rcases heq with heq | heq <;> cases heq
  | op hc => intro γ k a heq; rcases heq with heq | heq <;> cases heq
  | @bindOk _ _ x f s s' a₀ tr₁ tr₂ o hx hf _ ihf =>
    intro γ k a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      cases a₀ with
      | inl a' => exact .again hx (ihf k a' (Or.inl rfl))
      | inr b =>
        have hf' : RunL h (.act (Act.pure b)) s' tr₂ o := hf
        obtain ⟨rfl, hp⟩ := runL_act_iff.1 hf'
        rw [Act.run_pure] at hp
        subst hp
        rw [List.append_nil]
        exact .done hx
  | bindErr hx _ =>
    intro γ k a heq
    rcases heq with heq | heq
    · cases heq
    · cases heq
      exact .err hx
  | loop _ ih =>
    intro γ k a heq
    rcases heq with heq | heq
    · cases heq
      exact ih _ _ (Or.inr rfl)
    · cases heq

/-- A logged run of a loop is a sequence of rounds. -/
theorem loopRun_of_runL {h : Handler E σ ε} {k : γ → Prog E σ ε (γ ⊕ β)} {a : γ} {s : σ}
    {tr : List (Event E)} {o : Out σ ε β} (hr : RunL h (.loop k a) s tr o) :
    LoopRun h k a s tr o :=
  loopRun_of_runL_aux hr k a (Or.inl rfl)

/-! ## The frame, read on logs -/

/-- `Replay h tr t t'`: performing the logged operations `tr`, with their logged results, in
order, takes the handler from `t` to `t'`. -/
inductive Replay {τ : Type} (h : Handler E τ ε) : List (Event E) → τ → τ → Prop where
  | nil (t : τ) : Replay h [] t t
  | cons {β : Type} {c : E β} {r : β} {t t₁ t' : τ} {tr : List (Event E)}
      (hc : (h β c).Run t (.ok r t₁)) (hr : Replay h tr t₁ t') : Replay h (⟨c, r⟩ :: tr) t t'

theorem Replay.append {τ : Type} {h : Handler E τ ε} {tr₁ tr₂ : List (Event E)} {t t₁ t' : τ}
    (h₁ : Replay h tr₁ t t₁) (h₂ : Replay h tr₂ t₁ t') : Replay h (tr₁ ++ tr₂) t t' := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hc _ ih => exact .cons hc (ih h₂)

/-- A log that performs nothing leaves the handler where it was. -/
theorem Replay.nil_eq {τ : Type} {h : Handler E τ ε} {t t' : τ} (hr : Replay h [] t t') :
    t' = t := by
  cases hr
  rfl

variable {ρ τ : Type}

/-- A program over a world whose step-layer parts leave the handler's component alone. -/
def Framed : {α : Type} → Prog E (ρ × τ) ε α → Prop
  | _, .act y => ∀ w o, y.Run w o → o.state.2 = w.2
  | _, .op _ => True
  | _, .bind x f => Framed x ∧ ∀ a, Framed (f a)
  | _, .loop k _ => ∀ a, Framed (k a)

/-- Every workload placed in a world is framed: its steps run through `Lens.fst`. -/
theorem framed_inWorld : ∀ {α : Type} (x : Prog E ρ ε α), Framed (inWorld τ x)
  | _, .act y => fun w o ho => by
      obtain ⟨o', _, rfl⟩ := (Act.run_zoom (Lens.fst ρ τ) y w o).1 ho
      cases o' <;> rfl
  | _, .op _ => trivial
  | _, .bind x f => ⟨framed_inWorld x, fun a => framed_inWorld (f a)⟩
  | _, .loop k _ => fun a => framed_inWorld (k a)

/-- **The frame, on logs.** In a good run of a framed program the handler's final state is its
initial state after the logged operations, in order: nothing else moves it. -/
theorem frame_runL {hd : Handler E τ ε} {α : Type} {x : Prog E (ρ × τ) ε α} {w : ρ × τ}
    {tr : List (Event E)} {o : Out (ρ × τ) ε α}
    (hr : RunL (Handler.at (Lens.snd ρ τ) hd) x w tr o) :
    Framed x → o.IsOk → Replay hd tr w.2 o.state.2 := by
  induction hr with
  | act hx =>
    intro hf _
    rw [hf _ _ hx]
    exact .nil _
  | @op _ c s o hc =>
    intro _ hok
    obtain ⟨o', ho', rfl⟩ := (Act.run_zoom (Lens.snd ρ τ) (hd _ c) s o).1 hc
    cases o' with
    | err _ _ => exact hok.elim
    | ok b t' => exact .cons ho' (.nil _)
  | bindOk _ _ ih₁ ih₂ =>
    intro hf hok
    exact (ih₁ hf.1 trivial).append (ih₂ (hf.2 _) hok)
  | bindErr _ _ => intro _ hok; exact hok.elim
  | @loop _ _ k a s tr o _ ih =>
    intro hf hok
    refine ih ⟨hf a, fun r => ?_⟩ hok
    cases r with
    | inl a' => exact hf
    | inr b =>
      intro w o ho
      have ho' : (Act.pure b : Act (ρ × τ) ε _).Run w o := ho
      rw [Act.run_pure] at ho'
      subst ho'
      rfl

end Prog

end Composed
