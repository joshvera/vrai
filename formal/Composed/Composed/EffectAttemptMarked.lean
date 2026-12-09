import Composed.EffectAttemptOps

/-!
# A log that marks the failed attempts: the closure runs at the marks only

A harness that goes on after a failed attempt writes nothing (`Attempt.entry`), so the
validator of `acheck_attempts_world_opsK` cannot see where an attempt failed. It closes the
frontier under hidden steps before every entry, with a bound `m * k` that has to be chosen
ahead for the most failed attempts in a row. The price: the model is checked with up to `m * k`
hidden steps at every gap, also where nothing failed, and a log with no failure that the model
does not explain can be accepted (`Examples/NetAttemptMarked.lean`, `phantom_accepted_churn`).

Here the harness writes a mark for each failed attempt it goes on after (`Attempt.mark`,
`mlogOf`), and the validator closes the frontier at the marks and nowhere else (`mcheck`).

* `mcheck C S` is the validator of a marked log over any searches `S` (`Search`,
  `EffectAbort.lean`): at a mark it closes the frontier under the gap of `C`, once; at a line
  or a partial line it makes the search, with no closure.
* **Its verdict is exact** (`mcheck_exact`): against `Steps (MStep G ...)`, where a mark is one
  gap `G` and an entry is the model's (`AStep`).
* **The driver theorem** (`marked_sim`, `mcheck_attempts`): the hypotheses of `attempts_sim`
  without `Pre G`, the gap need not be reflexive or transitive, since one failed attempt is
  matched by one gap. No bound on the failed attempts in a row is chosen or assumed.
* **From the operations** (`mcheck_attempts_world_ops`, `mcheck_world_ops_answered`): under the
  hypotheses of `acheck_attempts_world_opsK`, a closer for at most `m` hidden steps, the bound
  for one failed attempt, will do for every execution, and the validator answers.
* The unmarked log is the marked one with the marks erased (`logOf_eq_unmark`), so the marked
  log needs one more kind of entry and the same lines.
* What the mark does not do: it says where an attempt failed, not what the failed attempt did.
  At a mark the model is still checked with every `m` hidden steps, and a log with a mark and
  operations no failed attempt performed can be accepted (`phantom_accepted_marked`).
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob] {A : Type} [DecidableEq A]

/-- An entry of a marked log: an entry of the log, or the mark of a failed attempt the harness
went on after. -/
inductive MLine (Lab W Ob A : Type) where
  | entry (e : ALine Lab W Ob A)
  | failed

/-- The entry, if it is not a mark. -/
def MLine.entry? : MLine Lab W Ob A → Option (ALine Lab W Ob A)
  | .entry e => some e
  | .failed => none

/-- What an attempt writes to the marked log. -/
def Attempt.mark : Attempt Lab W Ob A → MLine Lab W Ob A
  | .line ln => .entry (.line ln)
  | .failed _ => .failed
  | .abort lab ops a => .entry (.abort lab ops a)

/-- The marked log of an execution. -/
def mlogOf (atts : List (Attempt Lab W Ob A)) : List (MLine Lab W Ob A) :=
  atts.map Attempt.mark

/-- **The log is the marked log with the marks erased.** -/
theorem logOf_eq_unmark (atts : List (Attempt Lab W Ob A)) :
    logOf atts = (mlogOf atts).filterMap MLine.entry? := by
  induction atts with
  | nil => rfl
  | cons a atts ih =>
    have ih' : List.filterMap Attempt.entry atts =
        List.filterMap MLine.entry? (List.map Attempt.mark atts) := ih
    cases a <;> simp only [logOf, mlogOf, List.filterMap_cons, List.map_cons, Attempt.entry,
      Attempt.mark, MLine.entry?, ih']

/-- One gap between states; nothing steps from the end of a log. -/
def gapStep (G : σ → σ → Prop) : AState σ → AState σ → Prop
  | .live s, .live s' => G s s'
  | _, _ => False

/-- **One entry of a marked log, in the model**: a mark is one gap `G`, and an entry of the log
is the model's. -/
def MStep (G : σ → σ → Prop) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (o : AState σ) (e : MLine Lab W Ob A)
    (o' : AState σ) : Prop :=
  match e with
  | .failed => gapStep G o o'
  | .entry e => AStep h M N acts view o e o'

/-- **The validator of a marked log**, over any searches: the frontier is closed under the gap
of `C` at each mark, once, and nowhere else. `none` if a closure is not exact or a search gave
up; else how the log ends, exactly when the searches are exact (`mcheck_exact`). -/
def mcheck {G : σ → σ → Prop} (C : Closer σ G) (S : Search σ Lab W Ob A) :
    List σ → List (MLine Lab W Ob A) → Option (AEnd σ)
  | front, [] => some (.states front)
  | front, .failed :: rest => if C.ok front then mcheck C S (C.list front) rest else none
  | front, .entry (.line ln) :: rest =>
    match S.line front ln with
    | some front' => mcheck C S front' rest
    | none => none
  | front, .entry (.abort lab ops a) :: rest =>
    (S.abort front lab ops a).map fun b => if b && rest.isEmpty then .aborted else .states []

section Exact

variable {G : σ → σ → Prop} {C : Closer σ G} {h : Handler E σ ε} {M : Matcher E W}
  {N : OpName E A} {acts : Lab → Prog E σ ε α} {view : σ → Ob}

theorem mstep_live {o o' : AState σ} {e : MLine Lab W Ob A}
    (hs : MStep G h M N acts view o e o') : ∃ s, o = .live s := by
  cases e with
  | failed =>
    cases o with
    | live s => exact ⟨s, rfl⟩
    | aborted => cases o' <;> exact hs.elim
  | entry e => exact astep_live (show AStep h M N acts view o e o' from hs)

/-- **The verdict on a marked log is exact**, for exact searches. -/
theorem mcheck_exact {S : Search σ Lab W Ob A} (hS : S.Exact h M N acts view) :
    ∀ (entries : List (MLine Lab W Ob A)) (front : List σ) (res : AEnd σ),
      mcheck C S front entries = some res → ∀ o',
        res.Has o' ↔ ∃ s ∈ front, Steps (MStep G h M N acts view) (.live s) entries o'
  | [], front, res, hv, o' => by
    cases hv
    constructor
    · intro hh
      cases o' with
      | aborted => exact hh.elim
      | live s' => exact ⟨s', hh, Steps.refl _⟩
    · rintro ⟨s, hs, hst⟩
      cases hst
      exact hs
  | .failed :: rest, front, res, hv, o' => by
    simp only [mcheck] at hv
    split at hv
    · rename_i hok
      rw [mcheck_exact hS rest _ res hv o']
      constructor
      · rintro ⟨t, ht, hst⟩
        obtain ⟨s, hs, hg⟩ := C.sound ht
        exact ⟨s, hs, Steps.step (s₁ := AState.live t)
          (show gapStep G (.live s) (.live t) from hg) hst⟩
      · rintro ⟨s, hs, hst⟩
        cases hst with
        | step h₁ h₂ =>
          rename_i s₁
          cases s₁ with
          | aborted => exact h₁.elim
          | live t => exact ⟨t, C.exact' hok hs h₁, h₂⟩
    · cases hv
  | .entry (.line ln) :: rest, front, res, hv, o' => by
    simp only [mcheck] at hv
    split at hv
    · rename_i front' hl
      rw [mcheck_exact hS rest _ res hv o']
      constructor
      · rintro ⟨s₁, hs₁, hst⟩
        obtain ⟨t, ht, hw⟩ := (hS.line hl s₁).1 hs₁
        exact ⟨t, ht, Steps.step (s₁ := AState.live s₁)
          (show AStep h M N acts view (.live t) (.line ln) (.live s₁) from hw) hst⟩
      · rintro ⟨s, hs, hst⟩
        cases hst with
        | step h₁ h₂ =>
          obtain ⟨t', s₁, ht, rfl, hw⟩ := astep_line h₁
          cases ht
          exact ⟨s₁, (hS.line hl _).2 ⟨_, hs, hw⟩, h₂⟩
    · cases hv
  | .entry (.abort lab ops a) :: rest, front, res, hv, o' => by
    simp only [mcheck] at hv
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hv
    have hex := hS.abort hb
    constructor
    · intro hh
      split at hh
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        cases List.isEmpty_iff.1 hc.2
        cases o' with
        | live _ => exact hh.elim
        | aborted =>
          obtain ⟨t, ht, ha⟩ := hex.1 hc.1
          exact ⟨t, ht, Steps.step (s₁ := AState.aborted)
            (show AStep h M N acts view (.live t) (.abort lab ops a) .aborted from ha)
            (Steps.refl _)⟩
      · cases o' with
        | live _ => exact absurd hh List.not_mem_nil
        | aborted => exact hh.elim
    · rintro ⟨s, hs, hst⟩
      cases hst with
      | step h₁ h₂ =>
        obtain ⟨t, ht, rfl, ha⟩ := astep_abort h₁
        cases ht
        cases h₂ with
        | refl _ =>
          cases hex.2 ⟨_, hs, ha⟩
          trivial
        | step h₃ _ =>
          obtain ⟨_, hl⟩ := mstep_live h₃
          cases hl

/-- **The validator of a marked log answers** when its searches answer and its closer says ok
on every frontier. -/
theorem mcheck_answers {S : Search σ Lab W Ob A} (hA : S.AnswersOn fun _ => True)
    (hok : ∀ front, C.ok front = true) :
    ∀ (entries : List (MLine Lab W Ob A)) (front : List σ),
      ∃ res, mcheck C S front entries = some res
  | [], front => ⟨_, rfl⟩
  | .failed :: rest, front => by
    obtain ⟨res, hres⟩ := mcheck_answers hA hok rest (C.list front)
    exact ⟨res, by rw [mcheck, ite_eq_left (hok front)]; exact hres⟩
  | .entry (.line ln) :: rest, front => by
    obtain ⟨front', hl⟩ := hA.line front ln fun _ _ => trivial
    obtain ⟨res, hres⟩ := mcheck_answers hA hok rest front'
    exact ⟨res, by rw [mcheck, hl]; exact hres⟩
  | .entry (.abort lab ops a) :: rest, front => by
    obtain ⟨b, hb⟩ := hA.abort front lab ops a fun _ _ => trivial
    exact ⟨_, by rw [mcheck, hb]; rfl⟩

end Exact

/-! ## The driver theorem -/

section Driver

variable {σ₁ σ₂ : Type} {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
  {acts₁ : Lab → Prog E σ₁ ε α} {acts₂ : Lab → Prog E σ₂ ε α} {view₁ : σ₁ → Ob}
  {view₂ : σ₂ → Ob} {rc : Recover E σ₁ ε} {G₂ : σ₂ → σ₂ → Prop}

/-- **The driver theorem over attempts, for the marked log.** The handlers simulate on good
outcomes, the actions simulate, the views agree, and every failed attempt the harness goes on
after is matched by one gap `G₂` of the model. Then the model explains the marked log of every
execution, a gap at each mark and nowhere else, and stands where the driver does. Nothing is
asked of `G₂`, and no bound on the failed attempts is assumed. -/
theorem marked_sim (hh : HSim R h₁ h₂) (M : Matcher E W) (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂) (N : OpName E A)
    (hF : GapSim R (Skip rc h₁ acts₁) G₂) :
    ∀ {atts : List (Attempt Lab W Ob A)} {s₁ : σ₁} {s₂ : σ₂} {o₁ : AState σ₁}, R s₁ s₂ →
      Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ →
      ∃ o₂, Steps (MStep G₂ h₂ M N acts₂ view₂) (.live s₂) (mlogOf atts) o₂ ∧ aGap R o₁ o₂
  | [], s₁, s₂, o₁, hR, hs => by
    cases hs
    exact ⟨.live s₂, Steps.refl _, hR⟩
  | att :: atts, s₁, s₂, o₁, hR, hs => by
    cases hs with
    | step hstep hrest =>
      rename_i st
      cases att with
      | line ln =>
        cases st with
        | aborted => exact hstep.elim
        | live s₁' =>
          obtain ⟨t, hw, hR'⟩ := wStep_sim hh M ha hv hstep hR
          obtain ⟨o₂, hst, hg⟩ := marked_sim hh M ha hv N hF hR' hrest
          exact ⟨o₂, Steps.step (s₁ := AState.live t)
            (show AStep h₂ M N acts₂ view₂ (.live s₂) (.line ln) (.live t) from hw) hst, hg⟩
      | failed lab =>
        cases st with
        | aborted => exact hstep.elim
        | live s₁' =>
          obtain ⟨t, hgap, hR'⟩ := hF _ _ _ hR ⟨lab, hstep⟩
          obtain ⟨o₂, hst, hg⟩ := marked_sim hh M ha hv N hF hR' hrest
          exact ⟨o₂, Steps.step (s₁ := AState.live t)
            (show gapStep G₂ (.live s₂) (.live t) from hgap) hst, hg⟩
      | abort lab ops a =>
        cases st with
        | live _ => exact hstep.elim
        | aborted =>
          have hab := died_sim hh M N ha hR hstep
          cases hrest with
          | refl _ =>
            exact ⟨.aborted, Steps.step (s₁ := AState.aborted)
              (show AStep h₂ M N acts₂ view₂ (.live s₂) (.abort lab ops a) .aborted from hab)
              (Steps.refl _), trivial⟩
          | step h₃ _ =>
            obtain ⟨_, hl⟩ := attStep_live h₃
            cases hl

/-- **The validator of the marked log does not reject the log of any execution.** When it
answers, its answer allows an end that stands where the driver does. `C` is a closer for the
gap of one failed attempt. -/
theorem mcheck_attempts (hh : HSim R h₁ h₂) (M : Matcher E W)
    (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    (N : OpName E A) (hF : GapSim R (Skip rc h₁ acts₁) G₂) (C : Closer σ₂ G₂)
    {S : Search σ₂ Lab W Ob A} (hS : S.Exact h₂ M N acts₂ view₂) {s₁ : σ₁} {s₂ : σ₂}
    (hR : R s₁ s₂) {atts : List (Attempt Lab W Ob A)} {o₁ : AState σ₁}
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) {res : AEnd σ₂}
    (hver : mcheck C S [s₂] (mlogOf atts) = some res) :
    ∃ o₂, res.Has o₂ ∧ aGap R o₁ o₂ := by
  obtain ⟨o₂, hst, hR'⟩ := marked_sim hh M ha hv N hF hR hs
  exact ⟨o₂, (mcheck_exact hS _ _ res hver o₂).2 ⟨s₂, List.mem_singleton_self _, hst⟩, hR'⟩

end Driver

/-! ## From the operations, for a harness that goes on after operations returned -/

section Ops

variable {ρ τ₁ τ₂ : Type} {keep : ε → Bool} {R : τ₁ → τ₂ → Prop} {H₂ : τ₂ → τ₂ → Prop}
  {h₁ : Handler E τ₁ ε} {P : (β : Type) → E β → Prop} {acts : Lab → Prog E ρ ε α}
  {a b L m : Nat} {h₂ : Handler E τ₂ ε} {w : ρ × τ₁} {v : ρ × τ₂}
  {atts : List (Attempt Lab W Ob A)} {o₁ : AState (ρ × τ₁)}

/-- **The validator of the marked log does not reject the log of a driver whose harness goes on
after operations returned**, from the hypotheses on the operations of
`acheck_attempts_world_opsK`. A closer for at most `m` hidden steps, the bound for one failed
attempt, will do for every execution: no bound on the failed attempts in a row. -/
theorem mcheck_attempts_world_ops (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A)
    (view : ρ → Ob) (hP : ∀ l, OpsSat P (acts l)) (hL : ∀ l, OpsLe (acts l) L)
    (ho : ∀ β (c : E β), P β c → ∀ s₁ s₂ r s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.ok r s₁') →
      ∃ s₂', ReachK H₂ a s₂ s₂' ∧ R s₁' s₂')
    (hf : ∀ β (c : E β), P β c → ∀ s₁ s₂ e s₁', R s₁ s₂ → keep e = true →
      (h₁ β c).Run s₁ (.err e s₁') → ∃ s₂', ReachK H₂ b s₂ s₂' ∧ R s₁' s₂')
    (hm₁ : a * L ≤ m) (hm₂ : a * (L - 1) + b ≤ m)
    (C : Closer (ρ × τ₂) (ReachK (World (ρ := ρ) H₂) m)) (hR : World R w v)
    (hs : Steps (AttStep (Recover.worldOps keep) (Handler.at (Lens.snd ρ τ₁) h₁) M N
      (fun l => inWorld τ₁ (acts l)) (fun w => view w.1)) (.live w) atts o₁)
    {n : Nat} {res : AEnd (ρ × τ₂)}
    (hver : mcheck C (Search.fuel n (Handler.at (Lens.snd ρ τ₂) h₂) M N
      (fun l => inWorld τ₂ (acts l)) (fun v => view v.1)) [v] (mlogOf atts) = some res) :
    ∃ o₂, res.Has o₂ ∧ aGap (World R) o₁ o₂ :=
  mcheck_attempts (hsim_world hh) M (fun l => psim_world R (acts l))
    (fun _ _ hR => congrArg view hR.1) N (skip_world_opsK hP hL ho hf hm₁ hm₂) C
    Search.fuel_exact hR hs hver

/-- **And it answers**, for a searchable model and a hidden relation `Hd` of the world whose
steps are those of `H₂` on the handler's state and whose search for successors never gives up:
the validator of the marked log with `Hd.closerK q m` answers on the marked log of every
execution, with any fuel, and does not reject. -/
theorem mcheck_world_ops_answered (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A)
    (view : ρ → Ob) (hP : ∀ l, OpsSat P (acts l)) (hL : ∀ l, OpsLe (acts l) L)
    (ho : ∀ β (c : E β), P β c → ∀ s₁ s₂ r s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.ok r s₁') →
      ∃ s₂', ReachK H₂ a s₂ s₂' ∧ R s₁' s₂')
    (hf : ∀ β (c : E β), P β c → ∀ s₁ s₂ e s₁', R s₁ s₂ → keep e = true →
      (h₁ β c).Run s₁ (.err e s₁') → ∃ s₂', ReachK H₂ b s₂ s₂' ∧ R s₁' s₂')
    (hm₁ : a * L ≤ m) (hm₂ : a * (L - 1) + b ≤ m)
    (hS : Searchable (Handler.at (Lens.snd ρ τ₂) h₂) fun l => inWorld τ₂ (acts l))
    {Hd : Hidden (ρ × τ₂)} (hrel : ∀ u u', World (ρ := ρ) H₂ u u' → Hd.rel u u')
    (hg : ∀ q s, Hd.gave q s = false) (hR : World R w v)
    (hs : Steps (AttStep (Recover.worldOps keep) (Handler.at (Lens.snd ρ τ₁) h₁) M N
      (fun l => inWorld τ₁ (acts l)) (fun w => view w.1)) (.live w) atts o₁) (n q : Nat) :
    ∃ res, mcheck (Hd.closerK q m) (Search.fuel n (Handler.at (Lens.snd ρ τ₂) h₂) M N
        (fun l => inWorld τ₂ (acts l)) (fun v => view v.1)) [v] (mlogOf atts) = some res ∧
      ∃ o₂, res.Has o₂ ∧ aGap (World R) o₁ o₂ := by
  obtain ⟨res, hres⟩ := mcheck_answers (C := Hd.closerK q m)
    (fuel_answers (M := M) (N := N) (view := fun v : ρ × τ₂ => view v.1) (n := n) hS _)
    (fun front => by
      show Hd.sure q m front = true
      simp [Hidden.sure, hg]) (mlogOf atts) [v]
  refine ⟨res, hres, ?_⟩
  exact mcheck_attempts (hsim_world hh) M (fun l => psim_world R (acts l))
    (fun _ _ hR => congrArg view hR.1) N
    (fun u₁ u₁' u₂ hRu hsk =>
      let ⟨u₂', hg', hR'⟩ := skip_world_opsK hP hL ho hf hm₁ hm₂ u₁ u₁' u₂ hRu hsk
      ⟨u₂', hg'.mono hrel (Nat.le_refl m), hR'⟩)
    _ Search.fuel_exact hR hs hres

end Ops

end Prog

end Composed
