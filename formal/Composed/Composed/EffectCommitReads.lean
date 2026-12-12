import Composed.EffectCommit

/-!
# Commit with reads: operations that do not commit

`EffectCommit.lean` counts every operation as a commit point: after the first, the action's own
code may not block. The surface also has **reads** (`fn r(&self) -> T`, F0014 rev 2.14): a
read gives a value of the handler's state and leaves the handler as it was. A read is not a
step of the implementation, so a guard that follows it is allowed (`require self.net.ready()`
before the first operation). This file states commit with a set `Rd` of operations that do
not commit, and proves what commit still buys.

* `OpFreeR Rd x`: every operation of `x` is in `Rd`. `OpFree` is the case of no operation.
* `CommittedR Rd x`: `Committed` with `OpFreeR Rd` in place of `OpFree`: code that runs after
  operations of `Rd` only may block. `committedR_of_committed`: a committed program is
  committed with any `Rd`.
* `committedR_completes`: the prefix of a run of a program committed with `Rd` goes on to a
  finished run, **or every operation the prefix performed is in `Rd`**. With `Rd` empty the
  second case is impossible (`committed_completes`). A run may stop after reads only, never
  after an operation outside `Rd`.
* `driver_commitR`: the driver form. A driver that also leaves its state as it was on every
  operation of `Rd` (`PureOn`) stands, at such a prefix, where it started
  (`prefixL_pure_state`), if the program's own code changes no state (`StateFree`): a run that
  stops there has changed nothing on the implementation's side.

Nothing here says that an operation of `Rd` is a read: it is the theorem's hypothesis on the
driver (`PureOn`), and the model's handler meets it by construction (`Discipline.hd_read`).
-/

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α β : Type}

section Reads

variable (Rd : ∀ {γ : Type}, E γ → Prop)

/-- Every operation of the program is in `Rd`. -/
def OpFreeR : {α : Type} → Prog E σ ε α → Prop
  | _, .act _ => True
  | _, .op c => Rd c
  | _, .bind x f => OpFreeR x ∧ ∀ a, OpFreeR (f a)
  | _, .loop k _ => ∀ a, OpFreeR (k a)

/-- **The commit rule with reads.** As `Committed`, but code that runs after operations of `Rd`
only is unrestricted: after `bind x f`, `f` runs after a commit point unless every operation of
`x` is in `Rd`. -/
def CommittedR : {α : Type} → Prog E σ ε α → Prop
  | _, .act _ => True
  | _, .op _ => True
  | _, .bind x f => (OpFreeR Rd x ∧ ∀ a, CommittedR (f a)) ∨ (CommittedR x ∧ ∀ a, NoGuard (f a))
  | _, .loop k _ => (∀ a, OpFreeR Rd (k a)) ∨ ∀ a, NoGuard (k a)

/-- An event of an operation in `Rd`. -/
def RdEv (ev : Event E) : Prop := Rd ev.op

end Reads

variable {Rd : ∀ {γ : Type}, E γ → Prop}

theorem opFreeR_of_opFree : ∀ {α : Type} {x : Prog E σ ε α}, x.OpFree → OpFreeR Rd x := by
  intro α x
  induction x with
  | act x => intro _; exact True.intro
  | op c => intro h; exact h.elim
  | bind x f ihx ihf => intro h; exact ⟨ihx h.1, fun a => ihf a (h.2 a)⟩
  | loop k a ih => intro h a'; exact ih a' (h a')

/-- A committed program is committed with any set of reads. -/
theorem committedR_of_committed : ∀ {α : Type} {x : Prog E σ ε α}, x.Committed →
    CommittedR Rd x := by
  intro α x
  induction x with
  | act x => intro _; exact True.intro
  | op c => intro _; exact True.intro
  | bind x f ihx ihf =>
    rintro (h | h)
    · exact Or.inl ⟨opFreeR_of_opFree h.1, fun a => ihf a (h.2 a)⟩
    · exact Or.inr ⟨ihx h.1, h.2⟩
  | loop k a _ =>
    rintro (h | h)
    · exact Or.inl fun a' => opFreeR_of_opFree (h a')
    · exact Or.inr h

theorem opFreeR_again {k : α → Prog E σ ε (α ⊕ β)} (hk : ∀ a, OpFreeR Rd (k a)) :
    ∀ r, OpFreeR Rd (again k r)
  | .inl _ => hk
  | .inr _ => True.intro

section Lift

variable {ρ : Type} (F : Lens ρ σ)

theorem opFreeR_lift : ∀ {α : Type} (x : Prog E σ ε α), OpFreeR Rd x → OpFreeR Rd (lift F x) := by
  intro α x
  induction x with
  | act x => intro _; exact True.intro
  | op c => intro h; exact h
  | bind x f ihx ihf => intro h; exact ⟨ihx h.1, fun a => ihf a (h.2 a)⟩
  | loop k a ih => intro h a'; exact ih a' (h a')

/-- The commit rule with reads does not depend on the state the program is placed in. -/
theorem committedR_lift : ∀ {α : Type} (x : Prog E σ ε α), CommittedR Rd x →
    CommittedR Rd (lift F x) := by
  intro α x
  induction x with
  | act x => intro _; exact True.intro
  | op c => intro _; exact True.intro
  | bind x f ihx ihf =>
    rintro (h | h)
    · exact Or.inl ⟨opFreeR_lift F x h.1, fun a => ihf a (h.2 a)⟩
    · exact Or.inr ⟨ihx h.1, fun a => noGuard_lift F (f a) (h.2 a)⟩
  | loop k a _ =>
    rintro (h | h)
    · exact Or.inl fun a' => opFreeR_lift F (k a') (h a')
    · exact Or.inr fun a' => noGuard_lift F (k a') (h a')

end Lift

/-- A run of a program whose operations are all in `Rd` logs only events of `Rd`. -/
theorem log_of_opFreeR {h : Handler E σ ε} {x : Prog E σ ε α} {s : σ} {tr : List (Event E)}
    {o : Out σ ε α} (hr : RunL h x s tr o) : OpFreeR Rd x → ∀ ev ∈ tr, RdEv Rd ev := by
  induction hr with
  | act _ => intro _ ev hev; cases hev
  | @op _ c _ o _ =>
    intro hf ev hev
    cases o with
    | ok b _ =>
      simp only [Out.log, List.mem_singleton] at hev
      subst hev; exact hf
    | err _ _ => cases hev
  | bindOk _ _ ih₁ ih₂ =>
    intro hf ev hev
    rcases List.mem_append.1 hev with hev | hev
    · exact ih₁ hf.1 ev hev
    · exact ih₂ (hf.2 _) ev hev
  | bindErr _ ih => intro hf; exact ih hf.1
  | loop _ ih => intro hf; exact ih ⟨hf _, opFreeR_again hf⟩

/-- A prefix of a program whose operations are all in `Rd` performed only events of `Rd`. -/
theorem prefixL_opFreeR {h : Handler E σ ε} {x y : Prog E σ ε α} {s t : σ}
    {tr : List (Event E)} (hp : PrefixL h x s tr t y) : OpFreeR Rd x → ∀ ev ∈ tr, RdEv Rd ev := by
  induction hp with
  | op _ =>
    intro hf ev hev
    simp only [List.mem_singleton] at hev
    subst hev; exact hf
  | bindL _ ih => intro hf; exact ih hf.1
  | bindR hx _ ih =>
    intro hf ev hev
    rcases List.mem_append.1 hev with hev | hev
    · exact log_of_opFreeR hx hf.1 ev hev
    · exact ih (hf.2 _) ev hev
  | loop _ ih => intro hf; exact ih ⟨hf _, opFreeR_again hf⟩

/-- **A prefix of an action committed with reads extends to a finished run, or it performed
reads only.** The action's own code after its first operation outside `Rd` has no guard
(`CommittedR`), no later operation blocks where it is reached (`OpsLive`), and the action
halts. Then the rest of the action has a run from where the prefix stands, unless every
operation the prefix performed is in `Rd`. -/
theorem committedR_completes {h : Handler E σ ε} {x y : Prog E σ ε α} {s t : σ}
    {tr : List (Event E)} (hp : PrefixL h x s tr t y) :
    ∀ {tr₀ : List (Event E)}, CommittedR Rd x → OpsLive h x s tr₀ → (handle h x).Halts s →
      (∃ tr' o, RunL h y t tr' o) ∨ ∀ ev ∈ tr, RdEv Rd ev := by
  induction hp with
  | op hc =>
    intro _ _ _ _
    exact Or.inl ⟨[], _, .act (Act.run_pure.2 rfl)⟩
  | @bindL _ _ x y f s t tr hx ih =>
    intro tr₀ hc hl hh
    have hh' := Act.halts_bind.1 (show (Act.bind (handle h x) fun a => handle h (f a)).Halts s
      from hh)
    rcases hc with hc | hc
    · exact Or.inr (prefixL_opFreeR hx hc.1)
    · rcases ih hc.1 hl.bindL hh'.1 with ⟨tr', o, hr⟩ | hrd
      · left
        have hr' := hx.resume hr
        cases o with
        | err e s' => exact ⟨tr', .err e s', .bindErr hr⟩
        | ok a s' =>
          obtain ⟨tr₂, o₂, h₂⟩ := runs_of_noGuard (hh'.2 a s' (run_of_runL hr')) (f a) rfl
            (hc.2 a)
            (fun tr₃ γ c t' hp' => hl _ γ c t' (.bindR hr' hp') (fun he =>
              prefixL_ne_nil hx (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1
                (List.append_eq_nil_iff.1 he).2).1).1))
          exact ⟨tr' ++ tr₂, o₂, .bindOk hr h₂⟩
      · exact Or.inr hrd
  | @bindR _ _ x f y s s' t a tr₁ tr₂ hx hf ih =>
    intro tr₀ hc hl hh
    have hh' := Act.halts_bind.1 (show (Act.bind (handle h x) fun a => handle h (f a)).Halts s
      from hh)
    rcases hc with hc | hc
    · rcases ih (hc.2 a) (hl.bindR hx) (hh'.2 a s' (run_of_runL hx)) with hr | hrd
      · exact Or.inl hr
      · right
        intro ev hev
        rcases List.mem_append.1 hev with hev | hev
        · exact log_of_opFreeR hx hc.1 ev hev
        · exact hrd ev hev
    · exact Or.inl (committed_completes hf (committed_of_noGuard (hc.2 a)) (hl.bindR hx)
        (hh'.2 a s' (run_of_runL hx)))
  | @loop _ _ k a y s t tr hl' ih =>
    intro tr₀ hc hl hh
    rcases hc with hc | hc
    · exact Or.inr (prefixL_opFreeR hl' ⟨hc a, opFreeR_again hc⟩)
    · have hh' : (handle h (Prog.bind (k a) (again k))).Halts s := by
        simp only [handle]; rw [handle_again]
        exact Act.halts_loop.1 hh
      exact Or.inl (committed_completes hl' (Or.inr ⟨committed_of_noGuard (hc a),
        noGuard_again hc⟩) hl.loop hh')

/-! ## What reads cost a driver -/

/-- The handler leaves the part `g` of its state as it was on every operation of `Rd` that
returns (`g := id`: the whole state). -/
def PureOn {τ : Type} (Rd : ∀ {γ : Type}, E γ → Prop) (g : σ → τ) (h : Handler E σ ε) : Prop :=
  ∀ γ (c : E γ) s b t, Rd c → (h γ c).Run s (.ok b t) → g t = g s

/-- The program's own code changes no part `g` of the state: each step-layer program that
returns leaves it as it was. A workload placed in a world changes no handler state
(`stateFree_inWorld`). -/
def StateFree {τ : Type} (g : σ → τ) : {α : Type} → Prog E σ ε α → Prop
  | _, .act x => ∀ s a t, x.Run s (.ok a t) → g t = g s
  | _, .op _ => True
  | _, .bind x f => StateFree g x ∧ ∀ a, StateFree g (f a)
  | _, .loop k _ => ∀ a, StateFree g (k a)

section Pure

variable {τ : Type} {g : σ → τ}

theorem stateFree_again {k : α → Prog E σ ε (α ⊕ β)} (hk : ∀ a, StateFree g (k a)) :
    ∀ r, StateFree g (again k r)
  | .inl _ => hk
  | .inr _ => fun s a t hr => by
      simp only [Act.run_pure] at hr
      cases hr; rfl

/-- A good run that logged events of `Rd` only, under a handler pure on `Rd`, of a program
whose own code changes no state, ends where it started (on `g`). -/
theorem runL_pure_state {h : Handler E σ ε} (hpure : PureOn Rd g h) {x : Prog E σ ε α} {s : σ}
    {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h x s tr o) :
    StateFree g x → (∀ ev ∈ tr, RdEv Rd ev) → ∀ a t, o = .ok a t → g t = g s := by
  induction hr with
  | act hx => intro hs _ a t ho; subst ho; exact hs _ _ _ hx
  | @op _ c _ o hc =>
    intro _ hrd a t ho
    subst ho
    exact hpure _ c _ _ _ (hrd ⟨c, a⟩ (by simp [Out.log])) hc
  | bindOk hx hf ih₁ ih₂ =>
    intro hs hrd a t ho
    rw [ih₂ (hs.2 _) (fun ev hev => hrd ev (List.mem_append_right _ hev)) a t ho,
      ih₁ hs.1 (fun ev hev => hrd ev (List.mem_append_left _ hev)) _ _ rfl]
  | bindErr _ _ => intro _ _ a t ho; cases ho
  | loop _ ih => intro hs hrd; exact ih ⟨hs _, stateFree_again hs⟩ hrd

/-- **A prefix of reads stands where the run started** (on `g`), under a handler pure on `Rd`,
for a program whose own code changes no state. So a driver run that stops after reads only
(the second case of `committedR_completes`) has changed nothing. -/
theorem prefixL_pure_state {h : Handler E σ ε} (hpure : PureOn Rd g h) {x y : Prog E σ ε α}
    {s t : σ} {tr : List (Event E)} (hp : PrefixL h x s tr t y) :
    StateFree g x → (∀ ev ∈ tr, RdEv Rd ev) → g t = g s := by
  induction hp with
  | @op _ c _ _ b hc =>
    intro _ hrd
    exact hpure _ c _ _ _ (hrd ⟨c, b⟩ (List.mem_singleton.2 rfl)) hc
  | bindL _ ih => intro hs hrd; exact ih hs.1 hrd
  | bindR hx _ ih =>
    intro hs hrd
    rw [ih (hs.2 _) (fun ev hev => hrd ev (List.mem_append_right _ hev)),
      runL_pure_state hpure hx hs.1 (fun ev hev => hrd ev (List.mem_append_left _ hev)) _ _ rfl]
  | loop _ ih => intro hs hrd; exact ih ⟨hs _, stateFree_again hs⟩ hrd

end Pure

section World

variable {ρ τ : Type}

/-- A workload placed in a world changes no handler state. -/
theorem stateFree_inWorld : ∀ {α : Type} (x : Prog E ρ ε α),
    StateFree (Prod.snd : ρ × τ → τ) (inWorld τ x) := by
  intro α x
  induction x with
  | act x =>
    intro w a w' hr
    obtain ⟨o, _, he⟩ := (Act.run_zoom (Lens.fst ρ τ) x w _).1 hr
    cases o with
    | ok a' s' => cases he; rfl
    | err _ _ => cases he
  | op c => exact True.intro
  | bind x f ihx ihf => exact ⟨ihx, fun a => ihf a⟩
  | loop k a ih => exact fun a' => ih a'

/-- A handler pure on `Rd` placed in a world leaves the world's handler state as it was. -/
theorem pureOn_world {h : Handler E τ ε} (hp : PureOn Rd id h) :
    PureOn Rd (Prod.snd : ρ × τ → τ) (Handler.at (Lens.snd ρ τ) h) := by
  intro γ c w b w' hc hr
  obtain ⟨o, ho, he⟩ := (Act.run_zoom (Lens.snd ρ τ) (h γ c) w _).1 hr
  cases o with
  | ok b' t' =>
    cases he
    exact hp γ c _ _ _ hc ho
  | err _ _ => cases he

end World

variable {σ₁ σ₂ : Type}

/-- **Commit with reads, for a driver.** As `driver_commit`, for an action committed with
reads: the run that performed a prefix goes on to a finished run of the driver, whose good end
the model has, or every operation of the prefix is in `Rd`. -/
theorem driver_commitR {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (ht : Total h₁) {x₁ y₁ : Prog E σ₁ ε α} {x₂ : Prog E σ₂ ε α}
    (hps : PSim R x₁ x₂) (hc : CommittedR Rd x₁) {s₁ t₁ : σ₁} {s₂ : σ₂} (hR : R s₁ s₂)
    (hhalt : (handle h₁ x₁).Halts s₁) {tr : List (Event E)} (hp : PrefixL h₁ x₁ s₁ tr t₁ y₁) :
    (∃ tr' o₁, RunL h₁ y₁ t₁ tr' o₁ ∧ RunL h₁ x₁ s₁ (tr ++ tr') o₁ ∧
      (o₁.IsOk → ∃ o₂, RunL h₂ x₂ s₂ (tr ++ tr') o₂ ∧ ORel R o₁ o₂)) ∨
    ∀ ev ∈ tr, RdEv Rd ev := by
  rcases committedR_completes hp hc (opsLive_of_total ht x₁ s₁ []) hhalt with
    ⟨tr', o₁, hr⟩ | hrd
  · have hr' := hp.resume hr
    exact Or.inl ⟨tr', o₁, hr, hr', fun hok => runL_sim hh hr' hok x₂ s₂ hps hR⟩
  · exact Or.inr hrd

end Prog

end Composed
