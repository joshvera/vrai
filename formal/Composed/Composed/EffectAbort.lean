import Composed.EffectHidden
import Composed.EffectKeyed

/-!
# Partial lines

A `Line` is an action that ran to a good end. A **partial line** is the one other kind of log
entry: the action, the operations that returned, no completion, and optionally the operation
that was attempted and did not return. It says that the harness died during the action (a
driver crash, a timeout, a kill, a cancellation at an operation). It is the last entry of a log.
In Lean it is `ALine.abort`.

* `cutP stop x` is the interruptible action: `x`, which may stop before any operation that
  `stop` allows and return `none`, or run to its end and return `some a`. `stopP stop x` keeps
  only the runs that were stopped.
* `Aborts`: when a partial line is accepted. With an attempted operation, the model can perform
  the logged operations and arrive at it (`StopsAt`); with none logged this is the entry for a
  first operation that failed and may have changed the implementation. With no attempted
  operation and at least one logged, the model can perform them and end well. With neither the
  line says nothing and is not accepted.
* `AStep` reads a log of lines and partial lines over `AState`: a state, or `aborted`.
  `abort_ends`: no entry is accepted after a partial line.
* `acheck` is the validator, with a `Closer` for hidden steps between entries. Its verdict has
  two values: the end states of the log or `aborted`, or a rejection. It is exact
  (`acheck_exact`, `acheck_exact_gap`; `acheck_exact_in` with hidden steps inside actions).
  `acheck_after_abort`: a log with an entry after a partial line is rejected.
* The driver theorem, from the driver's run: `acheck_harness` (failed at an operation),
  `acheck_cancel` (stopped before an operation), `acheck_at_end` (ran to its end): the partial
  line is accepted. Each has a form `_in` with hidden steps inside the driver's actions, the
  partial one included. With enough fuel: `adriver_accepted`, `adriverIn_accepted`.
* `ErrL` is a failed logged run with the place it failed: at an operation, named (`Site.op`),
  or in a step-layer part (`Site.part`); there is no third place (`errL_iff`). `errL_sim`,
  `errL_sim_at`: under a simulating driver, a run that failed at an operation is, in the model,
  a run with the same log stopped at that operation; a run that failed in a step-layer part is
  a failure of the model with the same log and error. No hypothesis says that the driver's
  operations do not fail.
* **Failures that are not log entries.** Two failures are errors of the model or of the driver,
  and are reported as such, outside the log. A failure in a step-layer part is a failure of the
  model (`part_fails_sim`): a legal model has none. `NotEnabled` after an operation, from a
  driver that answers `NotEnabled` only where the model has no outcome (`NESim`), is the model
  blocking after an operation (`Blocks`, `blocks_ne_sim`), against the commit rule.
* `rollback_related`: a run that failed with an empty log, at an operation that kept the
  driver's state related to the model's, leaves the driver related to the model's state before
  the action once the workload's own state is restored. No line is written and the log goes on.
  With hidden steps before operations the relation holds after a gap of the model
  (`rollback_related_gap`, `rollback_related_hid`). `rollback_related_gap_on` asks this only of
  the errors in a set, for a harness that goes on after those (`EffectAttempt.lean`).
* `abort_related`: the condition under which a log could resume after a partial line; the
  format does not resume, because the model's state is then one in the middle of an action.
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α : Type}

/-! ## Names of operations -/

/-- How an attempted operation is written on a partial line: a name for each operation, and the
operation a name stands for. -/
structure OpName (E : Type → Type) (A : Type) : Type 1 where
  nm : {β : Type} → E β → A
  dec : A → Option (Σ β : Type, E β)
  dec_nm : ∀ {β : Type} (c : E β), dec (nm c) = some ⟨β, c⟩

/-- Keyed operations are named with their key. -/
def OpName.keyed {K A : Type} (N : OpName E A) : OpName (Keyed K E) (K × A) where
  nm c := (c.1, N.nm c.2)
  dec a := (N.dec a.2).map fun p => ⟨p.1, (a.1, p.2)⟩
  dec_nm c := by
    obtain ⟨k, c⟩ := c
    simp [N.dec_nm]

/-- The operations named `a`. -/
def OpName.is {A : Type} [DecidableEq A] (N : OpName E A) (a : A) : (β : Type) → E β → Bool :=
  fun _ c => decide (N.nm c = a)

/-! ## The interruptible action -/

/-- After a part that may have been stopped: stay stopped, or go on. -/
def cutK {α β : Type} (g : α → Prog E σ ε (Option β)) : Option α → Prog E σ ε (Option β)
  | none => .act (Act.pure none)
  | some a => g a

/-- After a round of a loop that may have been stopped: stop, go round again, or finish. -/
def cutL {α β : Type} : Option (α ⊕ β) → Prog E σ ε (α ⊕ Option β)
  | none => .act (Act.pure (.inr none))
  | some (.inl a') => .act (Act.pure (.inl a'))
  | some (.inr b) => .act (Act.pure (.inr (some b)))

/-- An operation that may be stopped before it runs. -/
def cutOp {β : Type} (c : E β) : Bool → Prog E σ ε (Option β)
  | true => .bind (.op c) fun b => .act (Act.pure (some b))
  | false => .act (Act.pure none)

/-- **The interruptible action.** `cutP stop x` runs `x`, and before each operation that `stop`
allows it may stop instead and return `none`; if it is never stopped it returns `some` of `x`'s
result. A harness failure at an operation is a run that stops there: the operation's own effect,
if any, is not claimed. -/
def cutP (stop : (β : Type) → E β → Bool) : {α : Type} → Prog E σ ε α → Prog E σ ε (Option α)
  | _, .act x => .bind (.act x) fun a => .act (Act.pure (some a))
  | β, .op c => .bind (.act (Act.pick (.list (true :: if stop β c then [false] else []))))
      (cutOp c)
  | _, .bind x f => .bind (cutP stop x) (cutK fun a => cutP stop (f a))
  | _, .loop k a => .loop (fun a => .bind (cutP stop (k a)) cutL) a

/-- **The stopped action**: the good runs of `stopP stop x` are the runs of `cutP stop x` that
were stopped. -/
def stopP (stop : (β : Type) → E β → Bool) (x : Prog E σ ε α) : Prog E σ ε Unit :=
  .bind (cutP stop x) fun r => .act (Act.assume (r.isNone = true))

/-- An outcome, with its result marked as not cut. -/
def _root_.Composed.Out.uncut : Out σ ε α → Out σ ε (Option α)
  | .ok a s => .ok (some a) s
  | .err e s => .err e s

section Cut

variable {h : Handler E σ ε} {stop : (β : Type) → E β → Bool}

/-- The interruptible action can stop before an operation that `stop` allows. -/
theorem runL_cut_op {β : Type} (c : E β) (hs : stop β c = true) (s : σ) :
    RunL h (cutP stop (.op c)) s [] (.ok none s) :=
  .bindOk (tr₁ := []) (.act (Act.run_pick.2 ⟨false, by simp [hs], rfl⟩)) runL_ret

/-- A loop of the interruptible action is its unfolding. -/
theorem runL_cut_loop {α β : Type} {k : α → Prog E σ ε (α ⊕ β)} {a : α} {s : σ}
    {tr : List (Event E)} {o : Out σ ε (Option β)}
    (hr : RunL h (cutP stop (.bind (k a) (again k))) s tr o) :
    RunL h (cutP stop (.loop k a)) s tr o := by
  refine RunL.loop ?_
  rcases runL_bind_iff.1 hr with ⟨r, s', tr₁, tr₂, hx, hf, rfl⟩ | ⟨e, s', hx, rfl⟩
  · cases r with
    | none =>
      obtain ⟨rfl, rfl⟩ := runL_ret_iff.1 hf
      exact .bindOk (runL_then_ret hx rfl) runL_ret
    | some r =>
      cases r with
      | inl a' => exact .bindOk (runL_then_ret hx rfl) hf
      | inr b =>
        rcases runL_bind_iff.1 hf with ⟨b', s'', tr₃, tr₄, h₃, h₄, rfl⟩ | ⟨e, s'', h₃, rfl⟩
        · obtain ⟨rfl, he⟩ := runL_ret_iff.1 h₃
          cases he
          obtain ⟨rfl, rfl⟩ := runL_ret_iff.1 h₄
          exact .bindOk (runL_then_ret hx rfl) runL_ret
        · obtain ⟨-, he⟩ := runL_ret_iff.1 h₃
          cases he
  · exact .bindErr (.bindErr hx)

/-- **Every run of an action is a run of the interruptible action that is not cut.** -/
theorem runL_cut_some {α : Type} {x : Prog E σ ε α} {s : σ} {tr : List (Event E)}
    {o : Out σ ε α} (hr : RunL h x s tr o) : RunL h (cutP stop x) s tr o.uncut := by
  induction hr with
  | @act _ _ _ o hx =>
    cases o with
    | ok a s' => exact .bindOk (tr₁ := []) (.act hx) runL_ret
    | err e s' => exact .bindErr (.act hx)
  | @op _ c s o hc =>
    refine .bindOk (tr₁ := []) (a := true)
      (.act (Act.run_pick.2 ⟨true, by simp, rfl⟩)) ?_
    cases o with
    | ok b s' => exact runL_then_ret (.op hc) rfl
    | err e s' => exact .bindErr (.op hc)
  | bindOk _ _ ih₁ ih₂ => exact .bindOk ih₁ ih₂
  | bindErr _ ih => exact .bindErr ih
  | loop _ ih => exact runL_cut_loop ih

/-- The good runs of the stopped action are the stopped runs of the interruptible action. -/
theorem runL_stopP {x : Prog E σ ε α} {s s' : σ} {tr : List (Event E)} {u : Unit} :
    RunL h (stopP stop x) s tr (.ok u s') ↔ RunL h (cutP stop x) s tr (.ok none s') := by
  unfold stopP
  rw [runL_bind_iff]
  constructor
  · rintro (⟨r, s₁, tr₁, tr₂, hx, hf, rfl⟩ | ⟨e, s₁, -, he⟩)
    · obtain ⟨rfl, hrun⟩ := runL_act_iff.1 hf
      obtain ⟨hn, he⟩ := Act.run_assume.1 hrun
      cases he
      cases r with
      | some _ => cases hn
      | none => rw [List.append_nil]; exact hx
    · cases he
  · intro hx
    exact Or.inl ⟨none, s', tr, [], hx, .act (Act.run_assume.2 ⟨rfl, rfl⟩), (List.append_nil _).symm⟩

end Cut

/-! ## Failed runs, by where they failed -/

/-- Where a failed run failed: at an operation, which is named, or in a step-layer part. A
failure at an operation is the harness's; a failure in a step-layer part is the workload's. -/
inductive Site (A : Type) where
  | op (a : A)
  | part
  deriving DecidableEq

/-- A failed logged run, with the place it failed. -/
inductive ErrL {A : Type} (N : OpName E A) (h : Handler E σ ε) :
    {α : Type} → Prog E σ ε α → σ → List (Event E) → Site A → ε → σ → Prop where
  | act {α : Type} {x : Act σ ε α} {s s' : σ} {e : ε} (hx : x.Run s (.err e s')) :
      ErrL N h (.act x) s [] .part e s'
  | op {α : Type} {c : E α} {s s' : σ} {e : ε} (hc : (h α c).Run s (.err e s')) :
      ErrL N h (.op c) s [] (.op (N.nm c)) e s'
  | bindOk {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s s' s'' : σ} {a : α}
      {tr₁ tr₂ : List (Event E)} {st : Site A} {e : ε}
      (hx : RunL h x s tr₁ (.ok a s')) (hf : ErrL N h (f a) s' tr₂ st e s'') :
      ErrL N h (.bind x f) s (tr₁ ++ tr₂) st e s''
  | bindErr {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s s' : σ} {e : ε}
      {tr : List (Event E)} {st : Site A} (hx : ErrL N h x s tr st e s') :
      ErrL N h (.bind x f) s tr st e s'
  | loop {α β : Type} {k : α → Prog E σ ε (α ⊕ β)} {a : α} {s s' : σ} {tr : List (Event E)}
      {st : Site A} {e : ε} (hl : ErrL N h (.bind (k a) (again k)) s tr st e s') :
      ErrL N h (.loop k a) s tr st e s'

section Sites

variable {A : Type} {N : OpName E A} {h : Handler E σ ε}

theorem ErrL.runL {x : Prog E σ ε α} {s s' : σ} {tr : List (Event E)} {st : Site A} {e : ε}
    (hr : ErrL N h x s tr st e s') : RunL h x s tr (.err e s') := by
  induction hr with
  | act hx => exact .act hx
  | op hc => exact .op (o := .err _ _) hc
  | bindOk hx _ ih => exact .bindOk hx ih
  | bindErr _ ih => exact .bindErr ih
  | loop _ ih => exact .loop ih

theorem errL_of_runL (N : OpName E A) {x : Prog E σ ε α} {s : σ} {tr : List (Event E)}
    {o : Out σ ε α} (hr : RunL h x s tr o) :
    ∀ e s', o = .err e s' → ∃ st, ErrL N h x s tr st e s' := by
  induction hr with
  | act hx => rintro e s' rfl; exact ⟨_, .act hx⟩
  | op hc => rintro e s' rfl; exact ⟨_, .op hc⟩
  | bindOk hx _ _ ih₂ =>
    intro e s' he
    obtain ⟨st, hst⟩ := ih₂ e s' he
    exact ⟨st, .bindOk hx hst⟩
  | bindErr _ ih =>
    intro e s' he
    cases he
    obtain ⟨st, hst⟩ := ih _ _ rfl
    exact ⟨st, .bindErr hst⟩
  | loop _ ih =>
    intro e s' he
    obtain ⟨st, hst⟩ := ih e s' he
    exact ⟨st, .loop hst⟩

/-- **Every failed run failed somewhere**: at an operation, or in a step-layer part. -/
theorem errL_iff {x : Prog E σ ε α} {s s' : σ} {tr : List (Event E)} {e : ε} :
    RunL h x s tr (.err e s') ↔ ∃ st, ErrL N h x s tr st e s' :=
  ⟨fun hr => errL_of_runL N hr e s' rfl, fun ⟨_, hr⟩ => hr.runL⟩

end Sites

/-! ## Simulation of cut and failed runs -/

section Sim

variable {σ₁ σ₂ : Type}

theorem psim_again {R : σ₁ → σ₂ → Prop} {β : Type} {k₁ : α → Prog E σ₁ ε (α ⊕ β)}
    {k₂ : α → Prog E σ₂ ε (α ⊕ β)} (hk : ∀ a, PSim R (k₁ a) (k₂ a)) (r : α ⊕ β) :
    PSim R (again k₁ r) (again k₂ r) := by
  cases r with
  | inl a => exact PSim.loop hk a
  | inr b => exact psim_ret b

/-- Interruptible actions simulate when the actions do. -/
theorem psim_cut {R : σ₁ → σ₂ → Prop} (stop : (β : Type) → E β → Bool) {α : Type}
    {x₁ : Prog E σ₁ ε α} {x₂ : Prog E σ₂ ε α} (hs : PSim R x₁ x₂) :
    PSim R (cutP stop x₁) (cutP stop x₂) := by
  induction hs with
  | act h => exact .bind (.act h) fun a => psim_ret _
  | op c =>
    refine .bind (.act fun s₁ s₂ o₁ hR ho => ?_) fun go => ?_
    · obtain ⟨x, hx, rfl⟩ := Act.run_pick.1 ho
      exact ⟨.ok x s₂, Act.run_pick.2 ⟨x, hx, rfl⟩, rfl, hR⟩
    · cases go with
      | true => exact .bind (.op c) fun b => psim_ret _
      | false => exact psim_ret _
  | bind _ _ ihx ihf =>
    refine .bind ihx fun r => ?_
    cases r with
    | none => exact psim_ret _
    | some a => exact ihf a
  | loop _ a ihk =>
    refine .loop (fun a => .bind (ihk a) fun r => ?_) a
    cases r with
    | none => exact psim_ret _
    | some r => cases r <;> exact psim_ret _

variable {A : Type} [DecidableEq A]

/-- What a failed run of the driver is in the model, by where it failed. At an operation named
`a`, with error `e`: a run with the same log that stops at an operation named `a`, in a state
`F a e` relates the driver's to. In a step-layer part: a failure with the same log and error, in
a related state. -/
def FailsLike (N : OpName E A) (R : σ₁ → σ₂ → Prop) (F : A → ε → σ₁ → σ₂ → Prop)
    (h₂ : Handler E σ₂ ε) (x₂ : Prog E σ₂ ε α) (s₂ : σ₂) (tr : List (Event E)) (e : ε)
    (s₁' : σ₁) : Site A → Prop
  | .op a => ∃ t₂, RunL h₂ (cutP (N.is a) x₂) s₂ tr (.ok none t₂) ∧ F a e s₁' t₂
  | .part => ∃ t₂, RunL h₂ x₂ s₂ tr (.err e t₂) ∧ R s₁' t₂

/-- **A failed run of a simulating driver, in the model, from where it failed.** If the run
failed at an operation, the model has a run with the same log that stops at that operation; if
it failed in a step-layer part, the model's run fails there with the same error. The driver's
failed operation needs no counterpart in the model, and nothing is assumed about which of the
driver's operations can fail. `F` says what a failed operation of the driver tells about the
model's state before the operation, given the operation's name and the error (`hf`): nothing in
general (`errL_sim`), that the state is still related (`abort_related`), or that the model's
operation has no outcome there (`NESim`, `blocks_ne_sim`). -/
theorem errL_sim_at {R : σ₁ → σ₂ → Prop} {F : A → ε → σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε}
    {h₂ : Handler E σ₂ ε} (hh : HSim R h₁ h₂) (N : OpName E A)
    (hf : ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') →
      F (N.nm c) e s₁' s₂)
    {α : Type} {x₁ : Prog E σ₁ ε α} {s₁ s₁' : σ₁} {tr : List (Event E)}
    {st : Site A} {e : ε} (hr : ErrL N h₁ x₁ s₁ tr st e s₁') :
    ∀ (x₂ : Prog E σ₂ ε α) (s₂ : σ₂), PSim R x₁ x₂ → R s₁ s₂ →
      FailsLike N R F h₂ x₂ s₂ tr e s₁' st := by
  induction hr with
  | act hx =>
    intro x₂ s₂ hs hR
    cases hs with
    | act h =>
      obtain ⟨o₂, ho₂, he, hR'⟩ := h _ _ _ hR hx
      cases o₂ with
      | ok _ _ => cases he
      | err e₂ t₂ =>
        cases he
        exact ⟨t₂, .act ho₂, hR'⟩
  | @op _ c s s' e hc =>
    intro x₂ s₂ hs hR
    cases hs
    exact ⟨s₂, runL_cut_op c (by simp [OpName.is]) s₂, hf _ c _ _ _ _ hR hc⟩
  | @bindOk _ _ _ _ _ _ _ _ _ _ st _ hx _ ih₂ =>
    intro x₂ s₂ hs hR
    cases hs with
    | bind hx' hf' =>
      obtain ⟨o₂, ho₂, he, hR'⟩ := runL_sim hh hx trivial _ _ hx' hR
      cases o₂ with
      | err _ _ => cases he
      | ok a₂ t₂ =>
        cases he
        have := ih₂ _ _ (hf' _) hR'
        cases st with
        | op a =>
          obtain ⟨t, hc, hF⟩ := this
          exact ⟨t, .bindOk (runL_cut_some ho₂) hc, hF⟩
        | part =>
          obtain ⟨t, hc, hR''⟩ := this
          exact ⟨t, .bindOk ho₂ hc, hR''⟩
  | @bindErr _ _ _ _ _ _ _ _ st _ ih =>
    intro x₂ s₂ hs hR
    cases hs with
    | bind hx' hf' =>
      have := ih _ _ hx' hR
      cases st with
      | op a =>
        obtain ⟨t, hc, hF⟩ := this
        exact ⟨t, runL_then_ret hc rfl, hF⟩
      | part =>
        obtain ⟨t, hc, hR''⟩ := this
        exact ⟨t, .bindErr hc, hR''⟩
  | @loop _ _ _ _ _ _ _ st _ _ ih =>
    intro x₂ s₂ hs hR
    cases hs with
    | loop hk =>
      have := ih _ _ (PSim.bind (hk _) (psim_again hk)) hR
      cases st with
      | op a =>
        obtain ⟨t, hc, hF⟩ := this
        exact ⟨t, runL_cut_loop hc, hF⟩
      | part =>
        obtain ⟨t, hc, hR''⟩ := this
        exact ⟨t, .loop hc, hR''⟩

/-- `errL_sim_at` with a condition `F` that does not look at the operation or the error. -/
theorem errL_sim {R F : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂)
    (hf : ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') → F s₁' s₂)
    (N : OpName E A) {α : Type} {x₁ : Prog E σ₁ ε α} {s₁ s₁' : σ₁} {tr : List (Event E)}
    {st : Site A} {e : ε} (hr : ErrL N h₁ x₁ s₁ tr st e s₁') :
    ∀ (x₂ : Prog E σ₂ ε α) (s₂ : σ₂), PSim R x₁ x₂ → R s₁ s₂ →
      FailsLike N R (fun _ _ => F) h₂ x₂ s₂ tr e s₁' st :=
  errL_sim_at (F := fun _ _ => F) hh N hf hr

/-- **Resumption, and its condition.** If a failed operation of the driver leaves its state
related to the model's state before the operation (the failure is atomic up to `R`), the
driver's state at the failure is related to the model's state where it stopped, or at the
model's own failure. -/
theorem abort_related {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂)
    (hf : ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') → R s₁' s₂)
    (N : OpName E A) {x₁ : Prog E σ₁ ε α} {x₂ : Prog E σ₂ ε α} (hx : PSim R x₁ x₂)
    {s₁ s₁' : σ₁} {s₂ : σ₂} (hR : R s₁ s₂) {tr : List (Event E)} {e : ε}
    (hr : RunL h₁ x₁ s₁ tr (.err e s₁')) :
    ∃ t₂, R s₁' t₂ ∧
      ((∃ a, RunL h₂ (cutP (N.is a) x₂) s₂ tr (.ok none t₂)) ∨ RunL h₂ x₂ s₂ tr (.err e t₂)) := by
  obtain ⟨st, hst⟩ := errL_iff (N := N).1 hr
  have := errL_sim hh hf N hst x₂ s₂ hx hR
  cases st with
  | op a =>
    obtain ⟨t, hc, hF⟩ := this
    exact ⟨t, hF, Or.inl ⟨a, hc⟩⟩
  | part =>
    obtain ⟨t, hc, hR'⟩ := this
    exact ⟨t, hR', Or.inr hc⟩

/-! ## Failures that are not log entries

A failure in a step-layer part, and `NotEnabled` after an operation, are not harness failures.
The driver or the model checker reports them as errors; no log entry carries them. What each is,
in the model, is below. -/

/-- **A failure of the driver's run in a step-layer part is a failure of the model**, with the
same operations and the same error. A legal model has no failing run, so this is an error of
the model, or a failure the model does not have and `PSim` does not hold. Nothing is assumed
about the driver's operations. -/
theorem part_fails_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (N : OpName E A) {x₁ : Prog E σ₁ ε α} {x₂ : Prog E σ₂ ε α}
    (hx : PSim R x₁ x₂) {s₁ s₁' : σ₁} {s₂ : σ₂} (hR : R s₁ s₂) {tr : List (Event E)} {e : ε}
    (hr : ErrL N h₁ x₁ s₁ tr .part e s₁') : ∃ t₂, RunL h₂ x₂ s₂ tr (.err e t₂) ∧ R s₁' t₂ :=
  errL_sim (F := fun _ _ => True) hh (fun _ _ _ _ _ _ _ _ => trivial) N hr x₂ s₂ hx hR

/-- The model can perform the operations `tr` of `x` from `s` and arrive at the operation named
`a` in a state where that operation has no outcome. With `tr ≠ []` the model blocks after an
operation, against the commit rule. -/
def Blocks (h : Handler E σ ε) (N : OpName E A) (x : Prog E σ ε α) (s : σ) (a : A)
    (tr : List (Event E)) : Prop :=
  ∃ β c, N.dec a = some ⟨β, c⟩ ∧ ∃ t, RunL h (cutP (N.is a) x) s tr (.ok none t) ∧
    ∀ o, ¬ (h β c).Run t o

/-- **The driver obligation for `NotEnabled`.** `ne : ε → Bool` says which of the driver's
errors are `NotEnabled`. An operation of the driver returns `NotEnabled` only where the model's
operation has no outcome, from every related state. With hidden steps inside actions the two
handlers are `Handler.hid G₁ h₁` and `Handler.hid G₂ h₂`, and the obligation reads: the driver
returns `NotEnabled` only where no hidden steps of the model make the operation enabled. So a
driver waits for its background work before it answers `NotEnabled`, and a wait that times out
is a harness failure. -/
def NESim (ne : ε → Bool) (R : σ₁ → σ₂ → Prop) (h₁ : Handler E σ₁ ε) (h₂ : Handler E σ₂ ε) :
    Prop :=
  ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') → ne e = true →
    ∀ o, ¬ (h₂ β c).Run s₂ o

/-- **`NotEnabled` from a driver that meets `NESim` is the model blocking.** The driver's run
failed at the operation named `a` with a `NotEnabled` error. Then the model has a run with the
same operations that stops at `a` in a state where `a` has no outcome. After an operation
(`tr ≠ []`) that is a violation of the commit rule by the model. With `tr = []` it is the
action's first operation: the action did not happen, and no line is written. -/
theorem blocks_ne_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) {ne : ε → Bool} (hne : NESim ne R h₁ h₂) (N : OpName E A)
    {x₁ : Prog E σ₁ ε α} {x₂ : Prog E σ₂ ε α} (hx : PSim R x₁ x₂) {s₁ s₁' : σ₁} {s₂ : σ₂}
    (hR : R s₁ s₂) {tr : List (Event E)} {a : A} {e : ε}
    (hr : ErrL N h₁ x₁ s₁ tr (.op a) e s₁') (he : ne e = true) : Blocks h₂ N x₂ s₂ a tr := by
  obtain ⟨t, hc, hF⟩ := errL_sim_at
    (F := fun a e _ t₂ => ne e = true →
      ∃ β, ∃ c : E β, N.dec a = some ⟨β, c⟩ ∧ ∀ o, ¬ (h₂ β c).Run t₂ o)
    hh N (fun β c s₁ s₂ e s₁' hR ho he => ⟨β, c, N.dec_nm c, hne β c s₁ s₂ e s₁' hR ho he⟩)
    hr x₂ s₂ hx hR
  obtain ⟨β, c, hd, hno⟩ := hF he
  exact ⟨β, c, hd, t, hc, hno⟩

/-- The obligation moves to worlds: a driver that meets it on its own state meets it in any
world. -/
theorem nesim_world {ρ τ₁ τ₂ : Type} {ne : ε → Bool} {R : τ₁ → τ₂ → Prop}
    {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε} (hne : NESim ne R h₁ h₂) :
    NESim ne (World (ρ := ρ) R) (Handler.at (Lens.snd ρ τ₁) h₁)
      (Handler.at (Lens.snd ρ τ₂) h₂) := by
  intro β c w v e w' hR ho he o ho₂
  obtain ⟨o₁, ho₁, heq⟩ := (Act.run_zoom (Lens.snd ρ τ₁) (h₁ β c) w _).1 ho
  obtain ⟨o₂, ho₂', -⟩ := (Act.run_zoom (Lens.snd ρ τ₂) (h₂ β c) v _).1 ho₂
  cases o₁ with
  | ok _ _ => cases heq
  | err e' t' =>
    cases heq
    exact hne β c _ _ _ _ hR.2 ho₁ he o₂ ho₂'

end Sim

/-! ## A failed first operation: the log goes on -/

/-- Every step-layer part of the program keeps `I`, however it ends. -/
def PartsKeep (I : σ → Prop) : {α : Type} → Prog E σ ε α → Prop
  | _, .act x => ∀ s o, I s → x.Run s o → I o.state
  | _, .op _ => True
  | _, .bind x f => PartsKeep I x ∧ ∀ a, PartsKeep I (f a)
  | _, .loop k _ => ∀ a, PartsKeep I (k a)

/-- Every operation of the program is in `P`. -/
def OpsSat (P : (β : Type) → E β → Prop) : {α : Type} → Prog E σ ε α → Prop
  | _, .act _ => True
  | β, .op c => P β c
  | _, .bind x f => OpsSat P x ∧ ∀ a, OpsSat P (f a)
  | _, .loop k _ => ∀ a, OpsSat P (k a)

theorem opsSat_true : ∀ {α : Type} (x : Prog E σ ε α), OpsSat (fun _ _ => True) x
  | _, .act _ => trivial
  | _, .op _ => trivial
  | _, .bind x f => ⟨opsSat_true x, fun a => opsSat_true (f a)⟩
  | _, .loop k _ => fun a => opsSat_true (k a)

theorem opsSat_lift {ρ : Type} (F : Lens ρ σ) {P : (β : Type) → E β → Prop} :
    ∀ {α : Type} (x : Prog E σ ε α), OpsSat P x → OpsSat P (lift F x)
  | _, .act _, _ => trivial
  | _, .op _, h => h
  | _, .bind x f, h => ⟨opsSat_lift F x h.1, fun a => opsSat_lift F (f a) (h.2 a)⟩
  | _, .loop k _, h => fun a => opsSat_lift F (k a) (h a)

/-- **A run with an empty log performed no operation that returned.** If its step-layer parts
keep `I`, the run ends in a state of `I`, or it failed at an operation of the program, run from
a state of `I`: the first operation it reached. -/
theorem runL_nil_site {h : Handler E σ ε} {I : σ → Prop} {P : (β : Type) → E β → Prop}
    {x : Prog E σ ε α} {s : σ} {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h x s tr o) :
    tr = [] → OpsSat P x → PartsKeep I x → I s →
      I o.state ∨ ∃ e s' s₀ β, ∃ c : E β, o = .err e s' ∧ P β c ∧ I s₀ ∧
        (h β c).Run s₀ (.err e s') := by
  induction hr with
  | act hx => intro _ _ hk hI; exact Or.inl (hk _ _ hI hx)
  | @op _ c s o hc =>
    intro htr hp _ hI
    cases o with
    | ok b s' => cases htr
    | err e s' => exact Or.inr ⟨e, s', s, _, c, rfl, hp, hI, hc⟩
  | bindOk _ _ ih₁ ih₂ =>
    intro htr hp hk hI
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 htr
    rcases ih₁ h₁ hp.1 hk.1 hI with hI' | ⟨_, _, _, _, _, he, _⟩
    · exact ih₂ h₂ (hp.2 _) (hk.2 _) hI'
    · cases he
  | bindErr _ ih =>
    intro htr hp hk hI
    rcases ih htr hp.1 hk.1 hI with hI' | ⟨e, s', s₀, β, c, he, hpc, hI₀, hc⟩
    · exact Or.inl hI'
    · cases he
      exact Or.inr ⟨_, _, s₀, β, c, rfl, hpc, hI₀, hc⟩
  | loop _ ih =>
    intro htr hp hk hI
    refine ih htr ⟨hp _, fun r => ?_⟩ ⟨hk _, fun r => ?_⟩ hI
    · cases r with
      | inl a => exact hp
      | inr b => exact trivial
    · cases r with
      | inl a => exact hk
      | inr b =>
        intro s o hI' ho
        rw [Act.run_pure] at ho
        subst ho
        exact hI'

/-- If the step-layer parts of a run with an empty log keep `I`, and so does an operation that
fails with an error in `K`, a run that ends well, or fails with an error in `K`, keeps `I`. -/
theorem runL_nil_keeps_on {h : Handler E σ ε} {I : σ → Prop} {K : ε → Prop}
    (hop : ∀ β (c : E β) s e s', I s → K e → (h β c).Run s (.err e s') → I s')
    {x : Prog E σ ε α} {s : σ} {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h x s tr o)
    (htr : tr = []) (hk : PartsKeep I x) (hI : I s) (hK : ∀ e s', o = .err e s' → K e) :
    I o.state := by
  rcases runL_nil_site hr htr (opsSat_true x) hk hI with hI' | ⟨e, s', s₀, β, c, rfl, -, hI₀, hc⟩
  · exact hI'
  · exact hop β c s₀ e s' hI₀ (hK e s' rfl) hc

/-- `runL_nil_keeps_on` for a handler whose every failed operation keeps `I`. -/
theorem runL_nil_keeps {h : Handler E σ ε} {I : σ → Prop}
    (hop : ∀ β (c : E β) s e s', I s → (h β c).Run s (.err e s') → I s') {x : Prog E σ ε α}
    {s : σ} {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h x s tr o) (htr : tr = [])
    (hk : PartsKeep I x) (hI : I s) : I o.state :=
  runL_nil_keeps_on (K := fun _ => True) (fun β c s e s' hI _ ho => hop β c s e s' hI ho) hr htr
    hk hI fun _ _ _ => trivial

theorem partsKeep_inWorld {ρ τ : Type} (P : τ → Prop) :
    ∀ {α : Type} (x : Prog E ρ ε α), PartsKeep (fun w : ρ × τ => P w.2) (inWorld τ x)
  | _, .act x => by
    intro w o hI ho
    obtain ⟨o', -, rfl⟩ := (Act.run_zoom (Lens.fst ρ τ) x w o).1 ho
    rw [state_mapState]
    exact hI
  | _, .op _ => trivial
  | _, .bind x f => ⟨partsKeep_inWorld P x, fun a => partsKeep_inWorld P (f a)⟩
  | _, .loop k _ => fun a => partsKeep_inWorld P (k a)

/-- **A failed first operation, up to a gap of the model.** A run of an action in a world
ended, well or not, with an empty log: no operation returned. If an operation of the driver that
fails leaves its state related to a state the model's gap `G₂` reaches (`hf`), then once the
workload's own state is put back, the driver's world is related to the model's world before the
action, after a gap. `G₂` is reflexive and transitive. The workload's state must be put back:
the step-layer parts before the first operation may have written it. A run with no operation at
all, which ended well before the harness wrote its line, is the case where `hf` is not used.
`hf` is asked only of the errors in `K`, and the run, if it failed, failed with one (`hK`). -/
theorem rollback_related_gap_on {ρ τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {G₂ : τ₂ → τ₂ → Prop} {K : ε → Prop} (hG : Pre G₂)
    (hf : ∀ β (c : E β) t₁ t₂ e t₁', R t₁ t₂ → K e → (h₁ β c).Run t₁ (.err e t₁') →
      ∃ t₂', G₂ t₂ t₂' ∧ R t₁' t₂')
    {x : Prog E ρ ε α} {w : ρ × τ₁} {v : ρ × τ₂} (hR : World R w v) {o : Out (ρ × τ₁) ε α}
    (hr : RunL (Handler.at (Lens.snd ρ τ₁) h₁) (inWorld τ₁ x) w [] o)
    (hK : ∀ e w', o = .err e w' → K e) :
    ∃ t₂, G₂ v.2 t₂ ∧ World R (w.1, o.state.2) (v.1, t₂) := by
  have hI := runL_nil_keeps_on (I := fun w' : ρ × τ₁ => ∃ t₂, G₂ v.2 t₂ ∧ R w'.2 t₂) (K := K) ?_
    hr rfl (partsKeep_inWorld (fun t => ∃ t₂, G₂ v.2 t₂ ∧ R t t₂) x) ⟨v.2, hG.refl _, hR.2⟩ hK
  · obtain ⟨t₂, hg, hR'⟩ := hI
    exact ⟨t₂, hg, hR.1, hR'⟩
  · rintro β c s e s' ⟨t₂, hg, hI⟩ hKe ho
    obtain ⟨o', ho', he⟩ := (Act.run_zoom (Lens.snd ρ τ₁) (h₁ β c) s _).1 ho
    cases o' with
    | ok _ _ => cases he
    | err e' t' =>
      cases he
      obtain ⟨t₂', hg', hR'⟩ := hf β c _ _ _ _ hI hKe ho'
      exact ⟨t₂', hG.trans hg hg', hR'⟩

/-- `rollback_related_gap_on` for a driver whose every failed operation is matched by a gap. -/
theorem rollback_related_gap {ρ τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {G₂ : τ₂ → τ₂ → Prop} (hG : Pre G₂)
    (hf : ∀ β (c : E β) t₁ t₂ e t₁', R t₁ t₂ → (h₁ β c).Run t₁ (.err e t₁') →
      ∃ t₂', G₂ t₂ t₂' ∧ R t₁' t₂')
    {x : Prog E ρ ε α} {w : ρ × τ₁} {v : ρ × τ₂} (hR : World R w v) {o : Out (ρ × τ₁) ε α}
    (hr : RunL (Handler.at (Lens.snd ρ τ₁) h₁) (inWorld τ₁ x) w [] o) :
    ∃ t₂, G₂ v.2 t₂ ∧ World R (w.1, o.state.2) (v.1, t₂) :=
  rollback_related_gap_on (K := fun _ => True) hG
    (fun β c t₁ t₂ e t₁' hR _ ho => hf β c t₁ t₂ e t₁' hR ho) hR hr fun _ _ _ => trivial

/-- **A failed first operation that changed nothing: the log goes on.** With no hidden steps:
if an operation of the driver that fails keeps its state related to the model's state (`hf`:
`NotEnabled`, or a harness failure that changed nothing), then once the workload's own state is
put back, the driver's world is related to the model's world before the action. So no line is
written, and every driver theorem applies to the log that follows. -/
theorem rollback_related {ρ τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    (hf : ∀ β (c : E β) t₁ t₂ e t₁', R t₁ t₂ → (h₁ β c).Run t₁ (.err e t₁') → R t₁' t₂)
    {x : Prog E ρ ε α} {w : ρ × τ₁} {v : ρ × τ₂} (hR : World R w v) {o : Out (ρ × τ₁) ε α}
    (hr : RunL (Handler.at (Lens.snd ρ τ₁) h₁) (inWorld τ₁ x) w [] o) :
    World R (w.1, o.state.2) v := by
  obtain ⟨t₂, hg, h⟩ := rollback_related_gap Pre.eq
    (fun β c t₁ t₂ e t₁' hR ho => ⟨t₂, rfl, hf β c t₁ t₂ e t₁' hR ho⟩) hR hr
  subst hg
  exact ⟨h.1, h.2⟩

/-- **A failed first operation with hidden steps before it.** The driver's handler has the gap
`G₁` before every operation, on the handler's state. A failed operation that itself changes
nothing (`hf`) still leaves the driver one gap away (`rollback_needs_gap` in `NetEffect.lean`),
so the driver's world is related to the model's world after a gap of the model. The log goes on
because the model's gap is transitive: the gap before the next line absorbs this one
(`HSteps.gap_trans`). For at most `k` hidden steps per gap it is not, and the failed attempt's
hidden steps count against the gap before the next line. -/
theorem rollback_related_hid {ρ τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {G₁ : τ₁ → τ₁ → Prop} {G₂ : τ₂ → τ₂ → Prop} (hP : Pre G₂) (hG : GapSim R G₁ G₂)
    (hf : ∀ β (c : E β) t₁ t₂ e t₁', R t₁ t₂ → (h₁ β c).Run t₁ (.err e t₁') → R t₁' t₂)
    {x : Prog E ρ ε α} {w : ρ × τ₁} {v : ρ × τ₂} (hR : World R w v) {o : Out (ρ × τ₁) ε α}
    (hr : RunL (Handler.at (Lens.snd ρ τ₁) (Handler.hid G₁ h₁)) (inWorld τ₁ x) w [] o) :
    ∃ t₂, G₂ v.2 t₂ ∧ World R (w.1, o.state.2) (v.1, t₂) :=
  rollback_related_gap hP (fun β c t₁ t₂ e t₁' hR ho => by
    obtain ⟨u, hg, ho⟩ := run_hid.1 ho
    obtain ⟨u₂, hg₂, hR'⟩ := hG _ _ _ hR hg
    exact ⟨u₂, hg₂, hf β c _ _ _ _ hR' ho⟩) hR hr

/-! ## What a partial line means -/

variable {W : Type} [DecidableEq W] {Lab Ob : Type} [DecidableEq Ob] {A : Type} [DecidableEq A]

/-- The model can perform the operations `ops` of action `lab` from `s` and arrive at an
operation named `a`. -/
def StopsAt (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A) (acts : Lab → Prog E σ ε α)
    (s : σ) (lab : Lab) (a : A) (ops : List W) : Prop :=
  ∃ tr t, ops = tr.map M.enc ∧ RunL h (cutP (N.is a) (acts lab)) s tr (.ok none t)

/-- **When a partial line is accepted.** The model can perform the logged operations and then:
arrive at the operation the harness died at (`tried = some a`), or, after at least one
operation, end well (`tried = none`: the harness died after the last operation). With
`tried = some a` and no operation the line says that the action's first operation failed and
may have changed the implementation: the model must still arrive at `a` with no operation, so
the action's own guards before it held. With no operation and no attempted operation the line
says nothing, and is not accepted. -/
def Aborts (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A) (acts : Lab → Prog E σ ε α)
    (s : σ) (lab : Lab) : List W → Option A → Prop
  | ops, some a => StopsAt h M N acts s lab a ops
  | ops, none => ops ≠ [] ∧ ∃ tr r s', ops = tr.map M.enc ∧ RunL h (acts lab) s tr (.ok r s')

/-- A log entry: a line, or a partial line (the action, the operations that returned, and the
operation that was attempted and did not return, if any; no observation, since the state after
is not known). -/
inductive ALine (Lab W Ob A : Type) where
  | line (ln : Line Lab W Ob)
  | abort (lab : Lab) (ops : List W) (tried : Option A)

/-- Where a log stands: in a state, or after an accepted partial line, where the
implementation's state is not known. -/
inductive AState (σ : Type) where
  | live (s : σ)
  | aborted

/-- One log entry, from the meaning of a line and of a partial line. A line steps between
states; a partial line ends the log; nothing steps from the end. -/
def AStepOf (line : σ → Line Lab W Ob → σ → Prop) (ab : σ → Lab → List W → Option A → Prop) :
    AState σ → ALine Lab W Ob A → AState σ → Prop
  | .live s, .line ln, .live s' => line s ln s'
  | .live s, .abort lab ops a, .aborted => ab s lab ops a
  | _, _, _ => False

/-- One log entry. -/
def AStep (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A) (acts : Lab → Prog E σ ε α)
    (view : σ → Ob) : AState σ → ALine Lab W Ob A → AState σ → Prop :=
  AStepOf (WStep h M acts view) (Aborts h M N acts)

/-- One log entry of an implementation with hidden steps `G` inside its actions: before every
operation, and before a line's observation. -/
def AStepIn (G : σ → σ → Prop) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) :
    AState σ → ALine Lab W Ob A → AState σ → Prop :=
  AStepOf (WStepIn G h M acts view) (Aborts (Handler.hid G h) M N acts)

/-- A relation on states, on the two ways a log stands: between states it is `G`, and the end
is related to the end only. For a gap `G` this is a gap between entries; for a simulation
relation it relates the ends of two logs. -/
def aGap {σ₁ σ₂ : Type} (G : σ₁ → σ₂ → Prop) : AState σ₁ → AState σ₂ → Prop
  | .live s, .live t => G s t
  | .aborted, .aborted => True
  | _, _ => False

section Ends

variable {line line' : σ → Line Lab W Ob → σ → Prop}
  {ab ab' : σ → Lab → List W → Option A → Prop} {G : σ → σ → Prop}

theorem AStepOf.congr (hl : ∀ s ln s', line s ln s' → line' s ln s')
    (ha : ∀ s lab ops a, ab s lab ops a → ab' s lab ops a)
    {o o' : AState σ} {e : ALine Lab W Ob A} (hs : AStepOf line ab o e o') :
    AStepOf line' ab' o e o' := by
  cases o <;> cases e <;> cases o' <;>
    first | exact hl _ _ _ hs | exact ha _ _ _ _ hs | exact hs

theorem astep_live {o o' : AState σ} {e : ALine Lab W Ob A} (hs : AStepOf line ab o e o') :
    ∃ s, o = .live s := by
  cases o with
  | live s => exact ⟨s, rfl⟩
  | aborted => cases e <;> cases o' <;> exact hs.elim

theorem astep_line {o o' : AState σ} {ln : Line Lab W Ob}
    (hs : AStepOf line ab o (.line ln) o') :
    ∃ s s', o = .live s ∧ o' = .live s' ∧ line s ln s' := by
  obtain ⟨s, rfl⟩ := astep_live hs
  cases o' with
  | live s' => exact ⟨s, s', rfl, rfl, hs⟩
  | aborted => exact hs.elim

theorem astep_abort {o o' : AState σ} {lab : Lab} {ops : List W} {a : Option A}
    (hs : AStepOf line ab o (.abort lab ops a) o') :
    ∃ s, o = .live s ∧ o' = .aborted ∧ ab s lab ops a := by
  obtain ⟨s, rfl⟩ := astep_live hs
  cases o' with
  | live s' => exact hs.elim
  | aborted => exact ⟨s, rfl, rfl, hs⟩

theorem aGap_live {s : σ} {o : AState σ} (hg : aGap G (.live s) o) :
    ∃ t, o = .live t ∧ G s t := by
  cases o with
  | live t => exact ⟨t, rfl, hg⟩
  | aborted => exact hg.elim

theorem aGap_aborted {o : AState σ} (hg : aGap G .aborted o) : o = .aborted := by
  cases o with
  | live t => exact hg.elim
  | aborted => rfl

theorem aGap_eq {o o' : AState σ} : aGap Eq o o' ↔ o = o' := by
  cases o <;> cases o' <;> simp [aGap]

/-- With no gap, a behaviour of entries with gaps is a behaviour of entries. -/
theorem hsteps_aGap_eq {r : AState σ → ALine Lab W Ob A → AState σ → Prop} {o o' : AState σ}
    {entries : List (ALine Lab W Ob A)} :
    HSteps (aGap Eq) r o entries o' ↔ Steps r o entries o' :=
  ⟨fun hs => hsteps_eq.1 (hs.mono (fun _ _ => aGap_eq.1) fun _ _ _ h => h),
   fun hs => (hsteps_eq.2 hs).mono (fun _ _ => aGap_eq.2) fun _ _ _ h => h⟩

/-- **The log ends at a partial line**, with hidden steps between entries or without: whatever
comes before it, nothing is accepted after it. -/
theorem abort_ends_gap {o o' : AState σ} {pre rest : List (ALine Lab W Ob A)} {lab : Lab}
    {ops : List W} {a : Option A}
    (hs : HSteps (aGap G) (AStepOf line ab) o (pre ++ .abort lab ops a :: rest) o') :
    rest = [] ∧ o' = .aborted := by
  induction pre generalizing o with
  | cons ln pre ih =>
    cases hs with
    | step _ _ h₂ => exact ih h₂
  | nil =>
    cases hs with
    | step _ h₁ h₂ =>
      obtain ⟨s, -, rfl, -⟩ := astep_abort h₁
      cases h₂ with
      | done hg => exact ⟨rfl, aGap_aborted hg⟩
      | step hg h₃ _ =>
        cases aGap_aborted hg
        obtain ⟨s, hs⟩ := astep_live h₃
        cases hs

theorem abort_ends {o o' : AState σ} {pre rest : List (ALine Lab W Ob A)} {lab : Lab}
    {ops : List W} {a : Option A}
    (hs : Steps (AStepOf line ab) o (pre ++ .abort lab ops a :: rest) o') :
    rest = [] ∧ o' = .aborted :=
  abort_ends_gap (hsteps_aGap_eq.2 hs)

/-- A log of lines only is a logged behaviour, as before. -/
theorem asteps_lines {s : σ} {lines : List (Line Lab W Ob)} {o' : AState σ} :
    Steps (AStepOf line ab) (.live s) (lines.map .line) o' ↔
      ∃ s', o' = .live s' ∧ Steps line s lines s' := by
  induction lines generalizing s with
  | nil =>
    constructor
    · intro hs; cases hs; exact ⟨s, rfl, Steps.refl _⟩
    · rintro ⟨s', rfl, hs⟩; cases hs; exact Steps.refl _
  | cons ln lines ih =>
    constructor
    · intro hs
      cases hs with
      | step h₁ h₂ =>
        obtain ⟨t, s₁, ht, rfl, hw⟩ := astep_line h₁
        cases ht
        obtain ⟨s', rfl, hst⟩ := ih.1 h₂
        exact ⟨s', rfl, Steps.step hw hst⟩
    · rintro ⟨s', rfl, hs⟩
      cases hs with
      | step h₁ h₂ =>
        exact Steps.step (s₁ := .live _)
          (show AStepOf line ab (.live _) (.line _) (.live _) from h₁) (ih.2 ⟨s', rfl, h₂⟩)

/-- Lines with gaps, then an accepted partial line from the state they end in. -/
theorem hsteps_abort {s t : σ} {lines : List (Line Lab W Ob)} {lab : Lab} {ops : List W}
    {a : Option A} (hs : HSteps G line s lines t) (ha : ab t lab ops a) :
    HSteps (aGap G) (AStepOf line ab) (.live s) (lines.map .line ++ [.abort lab ops a])
      .aborted := by
  induction hs with
  | done hg =>
    exact .step (t := .live _) (s₁ := .aborted) (show aGap G (.live _) (.live _) from hg)
      (show AStepOf line ab (.live _) (.abort _ _ _) .aborted from ha)
      (.done (s := AState.aborted) trivial)
  | step h₀ h₁ _ ih =>
    exact .step (t := .live _) (s₁ := .live _) (show aGap G (.live _) (.live _) from h₀)
      (show AStepOf line ab (.live _) (.line _) (.live _) from h₁) (ih ha)

/-- **A log that ends in a partial line** is its lines, then the partial line, accepted from
where they end. -/
theorem hsteps_abort_iff {s : σ} {lines : List (Line Lab W Ob)} {lab : Lab} {ops : List W}
    {a : Option A} {o : AState σ} :
    HSteps (aGap G) (AStepOf line ab) (.live s) (lines.map .line ++ [.abort lab ops a]) o ↔
      o = .aborted ∧ ∃ t, HSteps G line s lines t ∧ ab t lab ops a := by
  refine ⟨fun hs => ?_, fun ⟨ho, t, hs, ha⟩ => ho ▸ hsteps_abort hs ha⟩
  induction lines generalizing s with
  | nil =>
    cases hs with
    | step hg h₁ h₂ =>
      obtain ⟨t, rfl, hg⟩ := aGap_live hg
      obtain ⟨t', ht, rfl, ha⟩ := astep_abort h₁
      cases ht
      cases h₂ with
      | done hg' => exact ⟨aGap_aborted hg', t, .done hg, ha⟩
  | cons ln lines ih =>
    cases hs with
    | step hg h₁ h₂ =>
      obtain ⟨t, rfl, hg⟩ := aGap_live hg
      obtain ⟨t', s₁, ht, rfl, hw⟩ := astep_line h₁
      cases ht
      obtain ⟨ho, u, hst, ha⟩ := ih h₂
      exact ⟨ho, u, .step hg hw hst, ha⟩

end Ends

/-! ## Checking a partial line -/

theorem listed_ret {β : Type} (b : β) : Listed (E := E) (σ := σ) (ε := ε) (.act (Act.pure b)) :=
  Act.listed_det

/-- The interruptible action of a listed action is listed, so the evaluator stays complete. -/
theorem listed_cut (stop : (β : Type) → E β → Bool) :
    ∀ {α : Type} (x : Prog E σ ε α), Listed x → Listed (cutP stop x)
  | _, .act _, hl => ⟨hl, fun _ => listed_ret _⟩
  | _, .op _, _ => ⟨Act.listed_pick, fun go => by
      cases go
      · exact listed_ret _
      · exact ⟨trivial, fun _ => listed_ret _⟩⟩
  | _, .bind x f, hl => And.intro (listed_cut stop x hl.1) fun r => by
      cases r with
      | none => exact listed_ret _
      | some a => exact listed_cut stop (f a) (hl.2 a)
  | _, .loop k _, hl => fun a => And.intro (listed_cut stop (k a) (hl a)) fun r => by
      cases r with
      | none => exact listed_ret _
      | some r => cases r <;> exact listed_ret _

theorem listed_stopP (stop : (β : Type) → E β → Bool) {x : Prog E σ ε α} (hl : Listed x) :
    Listed (stopP stop x) :=
  ⟨listed_cut stop x hl, fun _ => Act.listed_pick⟩

/-- The interruptible action of a program that lists more lists more. -/
theorem psub_cut (stop : (β : Type) → E β → Bool) {α : Type} {x x' : Prog E σ ε α}
    (hs : PSub x x') : PSub (cutP stop x) (cutP stop x') := by
  induction hs with
  | act h => exact .bind (.act h) fun _ => PSub.refl _
  | op c => exact PSub.refl _
  | bind _ _ ihx ihf =>
    refine .bind ihx fun r => ?_
    cases r with
    | none => exact PSub.refl _
    | some a => exact ihf a
  | loop _ a ih => exact .loop (fun a => .bind (ih a) fun _ => PSub.refl _) a

theorem psub_stopP (stop : (β : Type) → E β → Bool) {x x' : Prog E σ ε α} (hs : PSub x x') :
    PSub (stopP stop x) (stopP stop x') :=
  .bind (psub_cut stop hs) fun _ => PSub.refl _

/-! ## Checking a log of lines and partial lines -/

section Log

variable {G : σ → σ → Prop} {C : Closer σ G} {n : Nat} {h : Handler E σ ε} {M : Matcher E W}
  {N : OpName E A} {acts : Lab → Prog E σ ε α} {view : σ → Ob}

/-- Whether some state of `front` has a good run of `x` with operations `ops`: `none` if a
search gave up. -/
def runsOk {γ : Type} (n : Nat) (h : Handler E σ ε) (M : Matcher E W) (x : Prog E σ ε γ)
    (front : List σ) (ops : List W) : Option Bool :=
  if front.all fun s => !gaveUp n h M x s ops then
    some (front.any fun s => !(lineEnds n h M x (fun _ => true) s ops).isEmpty)
  else none

theorem runsOk_exact {γ : Type} {x : Prog E σ ε γ} {front : List σ} {ops : List W} {b : Bool}
    (hv : runsOk n h M x front ops = some b) :
    b = true ↔ ∃ s ∈ front, ∃ tr r s', ops = tr.map M.enc ∧ RunL h x s tr (.ok r s') := by
  simp only [runsOk] at hv
  split at hv
  · rename_i hg
    cases hv
    simp only [List.all_eq_true, Bool.not_eq_true'] at hg
    simp only [List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
    constructor
    · rintro ⟨s, hs, s', hm⟩
      obtain ⟨tr, a, hw, hr, -⟩ := lineEnds_sound hm
      exact ⟨s, hs, tr, a, s', hw, hr⟩
    · rintro ⟨s, hs, tr, a, s', hw, hr⟩
      exact ⟨s, hs, s', (lineEnds_exact (hg s hs)).2 ⟨tr, a, hw, hr, rfl⟩⟩
  · cases hv

/-- Whether a partial line is accepted from some state of `front`: `none` if a search gave up,
else the answer, exactly (`abortOk_exact`). -/
def abortOk (n : Nat) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (front : List σ) (lab : Lab) :
    List W → Option A → Option Bool
  | ops, some a => runsOk n h M (stopP (N.is a) (acts lab)) front ops
  | ops, none => if ops.isEmpty then some false else runsOk n h M (acts lab) front ops

theorem abortOk_exact {front : List σ} {lab : Lab} {ops : List W} {a : Option A} {b : Bool}
    (hv : abortOk n h M N acts front lab ops a = some b) :
    b = true ↔ ∃ s ∈ front, Aborts h M N acts s lab ops a := by
  cases a with
  | some a =>
    simp only [abortOk] at hv
    rw [runsOk_exact hv]
    constructor
    · rintro ⟨s, hs, tr, u, t, hw, hr⟩; exact ⟨s, hs, tr, t, hw, runL_stopP.1 hr⟩
    · rintro ⟨s, hs, tr, t, hw, hr⟩; exact ⟨s, hs, tr, (), t, hw, runL_stopP.2 hr⟩
  | none =>
    simp only [abortOk] at hv
    split at hv
    · rename_i he
      cases hv
      exact ⟨fun h => (by cases h), fun ⟨_, _, hne, _⟩ => (hne (List.isEmpty_iff.1 he)).elim⟩
    · rename_i he
      rw [runsOk_exact hv]
      exact ⟨fun ⟨s, hs, hp⟩ => ⟨s, hs, fun h0 => he (List.isEmpty_iff.2 h0), hp⟩,
        fun ⟨s, hs, _, hp⟩ => ⟨s, hs, hp⟩⟩

/-- How a checked log ends: in one of the listed states, or at an accepted partial line. No
listed state is a rejection. -/
inductive AEnd (σ : Type) where
  | states (ends : List σ)
  | aborted
  deriving DecidableEq

/-- The log ended in an accepted partial line. -/
def AEnd.isAborted : AEnd σ → Bool
  | .aborted => true
  | .states _ => false

/-- The log was rejected. -/
def AEnd.isRejected : AEnd σ → Bool
  | .states [] => true
  | _ => false

/-- The end `o` is one the answer allows. -/
def AEnd.Has : AEnd σ → AState σ → Prop
  | .states ends, .live s => s ∈ ends
  | .aborted, .aborted => True
  | _, _ => False

theorem AEnd.isAborted_iff {res : AEnd σ} : res.isAborted = true ↔ res.Has .aborted := by
  cases res <;> simp [AEnd.isAborted, AEnd.Has]

theorem AEnd.isRejected_iff {res : AEnd σ} : res.isRejected = true ↔ ∀ o, ¬ res.Has o := by
  cases res with
  | aborted => exact ⟨fun h => (by cases h), fun hn => (hn .aborted trivial).elim⟩
  | states ends =>
    cases ends with
    | nil =>
      refine ⟨fun _ o hh => ?_, fun _ => rfl⟩
      cases o with
      | live s => exact absurd hh List.not_mem_nil
      | aborted => exact hh
    | cons s _ =>
      exact ⟨fun h => (by cases h), fun hn => (hn (.live s) (List.mem_cons_self ..)).elim⟩

/-- **The two searches a validator makes from a frontier**: the frontier after a line, and
whether a partial line is accepted from some state. `none` where a search gave up. `acheck`
makes them with `Act.eval` and loop fuel (`Search.fuel`); `acheckF` (`EffectAnswerLoop.lean`)
with the search of a finite configuration graph and no fuel. -/
structure Search (σ Lab W Ob A : Type) where
  line : List σ → Line Lab W Ob → Option (List σ)
  abort : List σ → Lab → List W → Option A → Option Bool

/-- **The searches are exact for the model**: where one answers, the answer is the model's. -/
structure Search.Exact (S : Search σ Lab W Ob A) (h : Handler E σ ε) (M : Matcher E W)
    (N : OpName E A) (acts : Lab → Prog E σ ε α) (view : σ → Ob) : Prop where
  line : ∀ {front : List σ} {ln : Line Lab W Ob} {front' : List σ},
    S.line front ln = some front' →
      ∀ s', s' ∈ front' ↔ ∃ t ∈ front, WStep h M acts view t ln s'
  abort : ∀ {front : List σ} {lab : Lab} {ops : List W} {a : Option A} {b : Bool},
    S.abort front lab ops a = some b → (b = true ↔ ∃ s ∈ front, Aborts h M N acts s lab ops a)

/-- **The searches are exact from the frontiers in `P`**: where one answers from a frontier of
states in `P`, the answer is the model's. Nothing is asked from other frontiers. `Search.Exact`
is the case `P = True` (`Search.Exact.on`, `Search.ExactOn.exact`). -/
structure Search.ExactOn (P : σ → Prop) (S : Search σ Lab W Ob A) (h : Handler E σ ε)
    (M : Matcher E W) (N : OpName E A) (acts : Lab → Prog E σ ε α) (view : σ → Ob) : Prop where
  line : ∀ {front : List σ} {ln : Line Lab W Ob} {front' : List σ}, (∀ s ∈ front, P s) →
    S.line front ln = some front' →
      ∀ s', s' ∈ front' ↔ ∃ t ∈ front, WStep h M acts view t ln s'
  abort : ∀ {front : List σ} {lab : Lab} {ops : List W} {a : Option A} {b : Bool},
    (∀ s ∈ front, P s) → S.abort front lab ops a = some b →
      (b = true ↔ ∃ s ∈ front, Aborts h M N acts s lab ops a)

theorem Search.Exact.on {S : Search σ Lab W Ob A} (hS : S.Exact h M N acts view)
    (P : σ → Prop) : S.ExactOn P h M N acts view :=
  ⟨fun _ => hS.line, fun _ => hS.abort⟩

theorem Search.ExactOn.exact {S : Search σ Lab W Ob A}
    (hS : S.ExactOn (fun _ => True) h M N acts view) : S.Exact h M N acts view :=
  ⟨hS.line fun _ _ => trivial, hS.abort fun _ _ => trivial⟩

/-- **The searches answer from the frontiers in `P`.** -/
structure Search.AnswersOn (P : σ → Prop) (S : Search σ Lab W Ob A) : Prop where
  line : ∀ (front : List σ) (ln : Line Lab W Ob), (∀ s ∈ front, P s) →
    ∃ front', S.line front ln = some front'
  abort : ∀ (front : List σ) (lab : Lab) (ops : List W) (a : Option A), (∀ s ∈ front, P s) →
    ∃ b, S.abort front lab ops a = some b

/-- **`P` is an invariant of the validator's frontier**: the gap keeps it, and so does every
line of the model. A frontier of states in `P` stays one through `acheckBy`
(`FrontInv.close`, `FrontInv.after`), so searches and closers that are exact, or answer, on
such frontiers only are enough (`acheckBy_exactOn`, `acheckBy_answersOn`). -/
structure FrontInv (P : σ → Prop) (G : σ → σ → Prop) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) : Prop where
  gap : ∀ {s s' : σ}, P s → G s s' → P s'
  line : ∀ {t : σ} {ln : Line Lab W Ob} {s' : σ}, P t → WStep h M acts view t ln s' → P s'

/-- Every state: the invariant of the statements about all frontiers. -/
theorem FrontInv.top : FrontInv (fun _ => True) G h M acts view :=
  ⟨fun _ _ => trivial, fun _ _ => trivial⟩

/-- The invariant from the gap and the good runs of the actions. -/
theorem FrontInv.ofRunL {P : σ → Prop} (hg : ∀ s s', P s → G s s' → P s')
    (hl : ∀ l s tr a s', P s → RunL h (acts l) s tr (.ok a s') → P s') :
    FrontInv P G h M acts view :=
  ⟨fun hp hgap => hg _ _ hp hgap, fun hp ⟨tr, a, _, hr, _⟩ => hl _ _ tr a _ hp hr⟩

theorem FrontInv.close {P : σ → Prop} (hI : FrontInv P G h M acts view) (C : Closer σ G)
    {front : List σ} (hf : ∀ s ∈ front, P s) : ∀ s ∈ C.list front, P s := fun _ hs =>
  let ⟨_, ht, hg⟩ := C.sound hs
  hI.gap (hf _ ht) hg

theorem FrontInv.after {P : σ → Prop} (hI : FrontInv P G h M acts view)
    {S : Search σ Lab W Ob A} (hS : S.ExactOn P h M N acts view) {front front' : List σ}
    {ln : Line Lab W Ob} (hf : ∀ s ∈ front, P s) (hl : S.line front ln = some front') :
    ∀ s ∈ front', P s := fun s hs =>
  let ⟨_, ht, hw⟩ := (hS.line hf hl s).1 hs
  hI.line (hf _ ht) hw

/-- **The validator, over any searches**: the frontier is closed under the gap of `C` before
every entry and after the last line. `none` if a closure is not exact or a search gave up; else
how the log ends, exactly when the searches are exact (`acheckBy_exact`). A partial line that
the model does not accept, or that is not the last entry, is a rejection. -/
def acheckBy (C : Closer σ G) (S : Search σ Lab W Ob A) :
    List σ → List (ALine Lab W Ob A) → Option (AEnd σ)
  | front, [] => if C.ok front then some (.states (C.list front)) else none
  | front, .line ln :: rest =>
    if C.ok front then
      match S.line (C.list front) ln with
      | some front' => acheckBy C S front' rest
      | none => none
    else none
  | front, .abort lab ops a :: rest =>
    if C.ok front then
      (S.abort (C.list front) lab ops a).map fun b =>
        if b && rest.isEmpty then .aborted else .states []
    else none

/-- **The verdict is exact from a frontier in an invariant `P`**, with hidden steps between
entries, for searches that are exact on the frontiers in `P`. -/
theorem acheckBy_exactOn {P : σ → Prop} {S : Search σ Lab W Ob A}
    (hS : S.ExactOn P h M N acts view) (hI : FrontInv P G h M acts view) :
    ∀ (entries : List (ALine Lab W Ob A)) (front : List σ) (res : AEnd σ),
      (∀ s ∈ front, P s) → acheckBy C S front entries = some res → ∀ o',
        res.Has o' ↔
          ∃ s ∈ front, HSteps (aGap G) (AStep h M N acts view) (.live s) entries o'
  | [], front, res, _, hv, o' => by
    simp only [acheckBy] at hv
    split at hv
    · rename_i hok
      cases hv
      constructor
      · intro hh
        cases o' with
        | aborted => exact hh.elim
        | live s' =>
          obtain ⟨s, hs, hg⟩ := C.sound hh
          exact ⟨s, hs, .done hg⟩
      · rintro ⟨s, hs, hst⟩
        cases hst with
        | done hg =>
          obtain ⟨t, rfl, hg⟩ := aGap_live hg
          exact C.exact' hok hs hg
    · cases hv
  | .line ln :: rest, front, res, hf, hv, o' => by
    simp only [acheckBy] at hv
    split at hv
    · rename_i hok
      split at hv
      · rename_i front' hl
        have hc := hI.close C hf
        rw [acheckBy_exactOn hS hI rest _ res (hI.after hS hc hl) hv o']
        constructor
        · rintro ⟨s₁, hs₁, hst⟩
          obtain ⟨t, ht, hw⟩ := (hS.line hc hl s₁).1 hs₁
          obtain ⟨s, hs, hg⟩ := C.sound ht
          exact ⟨s, hs, .step (t := .live _) (s₁ := .live _)
            (show aGap G (.live _) (.live _) from hg)
            (show AStep h M N acts view (.live _) (.line _) (.live _) from hw) hst⟩
        · rintro ⟨s, hs, hst⟩
          cases hst with
          | step hg h₁ h₂ =>
            obtain ⟨t, rfl, hg⟩ := aGap_live hg
            obtain ⟨t', s₁, ht, rfl, hw⟩ := astep_line h₁
            cases ht
            exact ⟨s₁, (hS.line hc hl _).2 ⟨_, C.exact' hok hs hg, hw⟩, h₂⟩
      · cases hv
    · cases hv
  | .abort lab ops a :: rest, front, res, hf, hv, o' => by
    simp only [acheckBy] at hv
    split at hv
    · rename_i hok
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hv
      have hex := hS.abort (hI.close C hf) hb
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
            obtain ⟨s, hs, hg⟩ := C.sound ht
            exact ⟨s, hs, hsteps_abort (lines := []) (.done hg) ha⟩
        · cases o' with
          | live _ => exact absurd hh List.not_mem_nil
          | aborted => exact hh.elim
      · rintro ⟨s, hs, hst⟩
        cases (abort_ends_gap (pre := []) hst).1
        obtain ⟨rfl, t, hl, ha⟩ := (hsteps_abort_iff (lines := [])).1 hst
        cases hl with
        | done hg =>
          cases hex.2 ⟨t, C.exact' hok hs hg, ha⟩
          trivial
    · cases hv

/-- **The verdict is exact**, with hidden steps between entries, for exact searches: the case
`P = True` of `acheckBy_exactOn`. -/
theorem acheckBy_exact {S : Search σ Lab W Ob A} (hS : S.Exact h M N acts view)
    (entries : List (ALine Lab W Ob A)) (front : List σ) (res : AEnd σ)
    (hv : acheckBy C S front entries = some res) (o' : AState σ) :
    res.Has o' ↔ ∃ s ∈ front, HSteps (aGap G) (AStep h M N acts view) (.live s) entries o' :=
  acheckBy_exactOn (hS.on _) FrontInv.top entries front res (fun _ _ => trivial) hv o'

/-- **The validator answers from a frontier in an invariant `P`**, on every log, when its
searches answer and its closer says ok on the frontiers in `P`. The one statement behind
`acheck_answers` (searches with fuel, a model without loops) and `acheckF_answers` (searches
with no fuel). -/
theorem acheckBy_answersOn {P : σ → Prop} {S : Search σ Lab W Ob A}
    (hS : S.ExactOn P h M N acts view) (hI : FrontInv P G h M acts view) (hA : S.AnswersOn P)
    (hok : ∀ front, (∀ s ∈ front, P s) → C.ok front = true) :
    ∀ (entries : List (ALine Lab W Ob A)) (front : List σ), (∀ s ∈ front, P s) →
      ∃ res, acheckBy C S front entries = some res
  | [], front, hf => ⟨_, by rw [acheckBy, ite_eq_left (hok front hf)]⟩
  | .line ln :: rest, front, hf => by
    have hc := hI.close C hf
    obtain ⟨front', hl⟩ := hA.line (C.list front) ln hc
    obtain ⟨res, hres⟩ := acheckBy_answersOn hS hI hA hok rest front' (hI.after hS hc hl)
    exact ⟨res, by rw [acheckBy, ite_eq_left (hok front hf), hl]; exact hres⟩
  | .abort lab ops a :: rest, front, hf => by
    obtain ⟨b, hb⟩ := hA.abort (C.list front) lab ops a (hI.close C hf)
    exact ⟨_, by rw [acheckBy, ite_eq_left (hok front hf), hb]; rfl⟩

/-- The searches of `acheck`: `Act.eval` with loop fuel `n`. -/
def Search.fuel (n : Nat) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) : Search σ Lab W Ob A where
  line front ln :=
    if exhaustive n h M acts view front [ln] then some (checkLines n h M acts view front [ln])
    else none
  abort := abortOk n h M N acts

theorem Search.fuel_exact : (Search.fuel n h M N acts view).Exact h M N acts view where
  line := fun {front ln front'} hl s' => by
    simp only [Search.fuel] at hl
    split at hl
    · rename_i hx
      cases hl
      rw [checkLines_exact [ln] front hx s']
      exact ⟨fun ⟨t, ht, hst⟩ => ⟨t, ht, steps_single.1 hst⟩,
        fun ⟨t, ht, hw⟩ => ⟨t, ht, steps_single.2 hw⟩⟩
    · cases hl
  abort := abortOk_exact

/-- **The validator for a log of lines and partial lines**, with the frontier closed under the
gap of `C` before every entry and after the last line: `acheckBy` over the searches with loop
fuel `n`. `none` if a closure is not exact or a search gave up; else how the log ends, exactly
(`acheck_exact_gap`). A partial line that the model does not accept, or that is not the last
entry, is a rejection. -/
def acheck (C : Closer σ G) (n : Nat) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) :
    List σ → List (ALine Lab W Ob A) → Option (AEnd σ) :=
  acheckBy C (Search.fuel n h M N acts view)

/-- **The verdict on a log with a partial line is exact**, with hidden steps between
entries. -/
theorem acheck_exact_gap (entries : List (ALine Lab W Ob A)) (front : List σ) (res : AEnd σ)
    (hv : acheck C n h M N acts view front entries = some res) (o' : AState σ) :
    res.Has o' ↔ ∃ s ∈ front, HSteps (aGap G) (AStep h M N acts view) (.live s) entries o' :=
  acheckBy_exact Search.fuel_exact entries front res hv o'

/-- **The verdict on a log with a partial line is exact against `Steps (AStep ...)`.** -/
theorem acheck_exact {front : List σ} {entries : List (ALine Lab W Ob A)} {res : AEnd σ}
    (hv : acheck Closer.id n h M N acts view front entries = some res) (o' : AState σ) :
    res.Has o' ↔ ∃ s ∈ front, Steps (AStep h M N acts view) (.live s) entries o' := by
  rw [acheck_exact_gap entries front res hv o']
  constructor
  · rintro ⟨s, hs, hst⟩; exact ⟨s, hs, hsteps_aGap_eq.1 hst⟩
  · rintro ⟨s, hs, hst⟩; exact ⟨s, hs, hsteps_aGap_eq.2 hst⟩

/-- **A log with an entry after a partial line is rejected**, as a verdict. -/
theorem acheck_after_abort {front : List σ} {pre rest : List (ALine Lab W Ob A)} {lab : Lab}
    {ops : List W} {a : Option A} {e : ALine Lab W Ob A} {res : AEnd σ}
    (hv : acheck C n h M N acts view front (pre ++ .abort lab ops a :: e :: rest) = some res) :
    res.isRejected = true := by
  refine AEnd.isRejected_iff.2 fun o hh => ?_
  obtain ⟨s, -, hst⟩ := (acheck_exact_gap _ front res hv o).1 hh
  cases (abort_ends_gap hst).1

end Log

/-! ## Hidden steps inside the actions of a log with a partial line -/

section In

variable {G : σ → σ → Prop} {h : Handler E σ ε} {M : Matcher E W} {N : OpName E A}
  {acts : Lab → Prog E σ ε α} {view : σ → Ob}

theorem runL_iff_of_run {h₁ h₂ : Handler E σ ε}
    (hh : ∀ β (c : E β) s o, (h₁ β c).Run s o ↔ (h₂ β c).Run s o) {γ : Type}
    {x : Prog E σ ε γ} {s : σ} {tr : List (Event E)} {o : Out σ ε γ} :
    RunL h₁ x s tr o ↔ RunL h₂ x s tr o :=
  ⟨runL_within fun β c s o => (hh β c s o).1, runL_within fun β c s o => (hh β c s o).2⟩

/-- The trailing gap of an action has no operation, so a run of the action with a trailing gap
that was stopped is a run of the action that was stopped. -/
theorem runL_cut_trail {stop : (β : Type) → E β → Bool} {g : Act σ ε Unit} {x : Prog E σ ε α}
    {s t : σ} {tr : List (Event E)} :
    RunL h (cutP stop (trail g x)) s tr (.ok none t) ↔
      RunL h (cutP stop x) s tr (.ok none t) := by
  constructor
  · intro hr
    rcases runL_bind_iff.1 hr with ⟨r, s₁, tr₁, tr₂, hx, hf, rfl⟩ | ⟨e, s₁, -, he⟩
    · cases r with
      | none =>
        obtain ⟨rfl, he⟩ := runL_ret_iff.1 hf
        cases he
        rw [List.append_nil]
        exact hx
      | some a =>
        exfalso
        rcases runL_bind_iff.1 hf with ⟨r₂, s₂, tr₃, tr₄, h₃, h₄, -⟩ | ⟨e, s₂, -, he⟩
        · rcases runL_bind_iff.1 h₃ with ⟨u, s₃, tr₅, tr₆, -, h₆, -⟩ | ⟨e, s₃, -, he⟩
          · obtain ⟨-, he⟩ := runL_ret_iff.1 h₆
            cases he
            rcases runL_bind_iff.1 h₄ with ⟨r₃, s₄, tr₇, tr₈, -, h₈, -⟩ | ⟨e, s₄, -, he⟩
            · obtain ⟨-, he⟩ := runL_ret_iff.1 h₈
              cases he
            · cases he
          · cases he
        · cases he
    · cases he
  · intro hr
    have h' : RunL h (cutP stop (trail g x)) s (tr ++ []) (.ok none t) :=
      RunL.bindOk hr runL_ret
    rwa [List.append_nil] at h'

variable (C : Closer σ G)

theorem wStep_closer_iff {s s' : σ} {ln : Line Lab W Ob} :
    WStep (C.handler h) M (C.acts acts) view s ln s' ↔ WStepIn G h M acts view s ln s' := by
  refine ⟨wStepIn_of_closer, fun hw => ?_⟩
  obtain ⟨t', hw', rfl⟩ := closer_of_wStepIn (C := C) (hsim_self h) (fun l => psim_refl (acts l))
    (fun _ _ he => he ▸ rfl) (gapSim_refl G) rfl hw
  exact hw'

theorem stopsAt_closer_iff {s : σ} {lab : Lab} {a : A} {ops : List W} :
    StopsAt (C.handler h) M N (C.acts acts) s lab a ops ↔
      StopsAt (Handler.hid G h) M N acts s lab a ops := by
  simp only [StopsAt, Closer.acts, runL_cut_trail,
    runL_iff_of_run (h₁ := C.handler h) (h₂ := Handler.hid G h) fun _ _ _ _ => C.run_handler]

theorem aborts_closer_iff (hG : ∀ s, G s s) {s : σ} {lab : Lab} {ops : List W} {a : Option A} :
    Aborts (C.handler h) M N (C.acts acts) s lab ops a ↔
      Aborts (Handler.hid G h) M N acts s lab ops a := by
  cases a with
  | some a => exact stopsAt_closer_iff C
  | none =>
    refine and_congr Iff.rfl ?_
    simp only [Closer.acts, runL_trail_ok (C.isGap (ε := ε)),
      runL_iff_of_run (h₁ := C.handler h) (h₂ := Handler.hid G h) fun _ _ _ _ => C.run_handler]
    constructor
    · rintro ⟨tr, r, s', hw, t, hr, -⟩; exact ⟨tr, r, t, hw, hr⟩
    · rintro ⟨tr, r, t, hw, hr⟩; exact ⟨tr, r, t, hw, t, hr, hG t⟩

/-- **The verdict on a log with a partial line is exact, with hidden steps inside actions.**
The validator runs the model with the closure before every operation and before the end of each
action; its answer is exact against logs with gaps between entries, before every operation, and
before a line's observation. -/
theorem acheck_exact_in (hG : ∀ s, G s s) {n : Nat} {front : List σ}
    {entries : List (ALine Lab W Ob A)} {res : AEnd σ}
    (hv : acheck C n (C.handler h) M N (C.acts acts) view front entries = some res)
    (o' : AState σ) :
    res.Has o' ↔
      ∃ s ∈ front, HSteps (aGap G) (AStepIn G h M N acts view) (.live s) entries o' := by
  rw [acheck_exact_gap entries front res hv o']
  constructor
  · rintro ⟨s, hs, hst⟩
    exact ⟨s, hs, hst.mono (fun _ _ hg => hg) fun _ _ _ => AStepOf.congr
      (fun _ _ _ => (wStep_closer_iff C).1) (fun _ _ _ _ => (aborts_closer_iff C hG).1)⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨s, hs, hst.mono (fun _ _ hg => hg) fun _ _ _ => AStepOf.congr
      (fun _ _ _ => (wStep_closer_iff C).2) (fun _ _ _ _ => (aborts_closer_iff C hG).2)⟩

end In

/-! ## The driver theorem for logs with a partial line -/

section Driver

variable {σ₁ σ₂ : Type}

/-! ### One entry, from the driver's run -/

/-- **A run of a simulating driver that failed at an operation is a partial line the model
accepts**, with the name of that operation. With no operation returned it is the line for a
first operation that failed and may have changed the implementation. -/
theorem aborts_harness_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {s₁ s₁' : σ₁}
    {s₂ : σ₂} (hR : R s₁ s₂) {lab : Lab} {tr : List (Event E)} {a : A} {e : ε}
    (hr : ErrL N h₁ (acts₁ lab) s₁ tr (.op a) e s₁') :
    Aborts h₂ M N acts₂ s₂ lab (tr.map M.enc) (some a) := by
  obtain ⟨t, hc, -⟩ := errL_sim (F := fun _ _ => True) hh (fun _ _ _ _ _ _ _ _ => trivial) N hr
    _ s₂ (ha lab) hR
  exact ⟨tr, t, rfl, hc⟩

/-- **A run of a simulating driver that was stopped before an operation is a partial line the
model accepts.** This is a cancellation the runner honours when it is about to perform an
operation: the operation is known, and is not attempted. -/
theorem aborts_cut_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {s₁ s₁' : σ₁}
    {s₂ : σ₂} (hR : R s₁ s₂) {lab : Lab} {tr : List (Event E)} {a : A}
    (hr : RunL h₁ (cutP (N.is a) (acts₁ lab)) s₁ tr (.ok none s₁')) :
    Aborts h₂ M N acts₂ s₂ lab (tr.map M.enc) (some a) := by
  obtain ⟨o₂, ho₂, he, -⟩ := runL_sim hh hr trivial _ s₂ (psim_cut (N.is a) (ha lab)) hR
  cases o₂ with
  | err _ _ => cases he
  | ok r₂ t₂ =>
    cases he
    exact ⟨tr, t₂, rfl, ho₂⟩

/-- **A run of a simulating driver that ended well, after an operation, is a partial line the
model accepts** if the harness then died before it wrote the line. -/
theorem aborts_end_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {s₁ s₁' : σ₁}
    {s₂ : σ₂} (hR : R s₁ s₂) {lab : Lab} {tr : List (Event E)} {r : α}
    (hr : RunL h₁ (acts₁ lab) s₁ tr (.ok r s₁')) (htr : tr ≠ []) :
    Aborts h₂ M N acts₂ s₂ lab (tr.map M.enc) none := by
  obtain ⟨o₂, ho₂, he, -⟩ := runL_sim hh hr trivial _ s₂ (ha lab) hR
  cases o₂ with
  | err _ _ => cases he
  | ok r₂ t₂ => exact ⟨fun h0 => htr (List.map_eq_nil_iff.1 h0), tr, r₂, t₂, rfl, ho₂⟩

theorem gapSim_eq (R : σ₁ → σ₂ → Prop) : GapSim R Eq Eq :=
  fun _ _ s₂ hR he => ⟨s₂, rfl, he ▸ hR⟩

/-! ### Whole logs

The driver wrote `lines`, with gaps `G₁` between them, and then the partial line for a run of
`lab` that the harness did not complete. The obligations are `HSim` on good outcomes and
`GapSim`, as for logs of lines. With no hidden steps `G₁` and `G₂` are `Eq`, the closer is
`Closer.id`, and `GapSim` is `gapSim_eq`. Each theorem has a form `_in` with hidden steps inside
the driver's actions, the partial one included: the driver's handler is `Handler.hid G₁ h₁`, and
the validator runs the model with the closure before every operation and before the end of each
action. -/

section Named

variable {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
  (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
  {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
  {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
  {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂) (C : Closer σ₂ G₂)
  {s₁ t₁ t₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} {lab : Lab}
  {tr : List (Event E)} {n : Nat} {res : AEnd σ₂}

include hh ha hv hG

/-- **The driver theorem for logs with a partial line.** If the model accepts the partial line
from every state related to the driver's state after its lines, then the validator, when it
answers, accepts the log as aborted. -/
theorem acheck_end (hR : R s₁ s₂) (hs : HSteps G₁ (WStep h₁ M acts₁ view₁) s₁ lines t₁)
    {ops : List W} {a : Option A} (hab : ∀ t₂, R t₁ t₂ → Aborts h₂ M N acts₂ t₂ lab ops a)
    (hver : acheck C n h₂ M N acts₂ view₂ [s₂] (lines.map .line ++ [.abort lab ops a]) =
      some res) : res.isAborted = true := by
  obtain ⟨t₂, hst, hR'⟩ := hsteps_sim hh M ha hv hG hs s₂ hR
  exact AEnd.isAborted_iff.2 ((acheck_exact_gap _ _ res hver _).2
    ⟨s₂, List.mem_singleton_self _, hsteps_abort hst (hab t₂ hR')⟩)

/-- The same with hidden steps inside the driver's actions. -/
theorem acheck_end_in (hrefl : ∀ s, G₂ s s) (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStepIn G₁ h₁ M acts₁ view₁) s₁ lines t₁) {ops : List W} {a : Option A}
    (hab : ∀ t₂, R t₁ t₂ → Aborts (Handler.hid G₂ h₂) M N acts₂ t₂ lab ops a)
    (hver : acheck C n (C.handler h₂) M N (C.acts acts₂) view₂ [s₂]
      (lines.map .line ++ [.abort lab ops a]) = some res) : res.isAborted = true := by
  obtain ⟨t₂, hst, hR'⟩ := hstepsIn_sim hh M ha hv hG hs s₂ hR
  exact AEnd.isAborted_iff.2 ((acheck_exact_in C hrefl hver _).2
    ⟨s₂, List.mem_singleton_self _, hsteps_abort hst (hab t₂ hR')⟩)

/-- **A harness failure at an operation is accepted.** The driver wrote `lines` and then its
run of `lab` failed at the operation named `a`. When the validator answers, it accepts the log
as aborted. -/
theorem acheck_harness (hR : R s₁ s₂) (hs : HSteps G₁ (WStep h₁ M acts₁ view₁) s₁ lines t₁)
    {a : A} {e : ε} (hr : ErrL N h₁ (acts₁ lab) t₁ tr (.op a) e t₁')
    (hver : acheck C n h₂ M N acts₂ view₂ [s₂]
      (lines.map .line ++ [.abort lab (tr.map M.enc) (some a)]) = some res) :
    res.isAborted = true :=
  acheck_end hh M N ha hv hG C hR hs (fun _ hR' => aborts_harness_sim hh M N ha hR' hr) hver

theorem acheck_harness_in (hrefl : ∀ s, G₂ s s) (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStepIn G₁ h₁ M acts₁ view₁) s₁ lines t₁) {a : A} {e : ε}
    (hr : ErrL N (Handler.hid G₁ h₁) (acts₁ lab) t₁ tr (.op a) e t₁')
    (hver : acheck C n (C.handler h₂) M N (C.acts acts₂) view₂ [s₂]
      (lines.map .line ++ [.abort lab (tr.map M.enc) (some a)]) = some res) :
    res.isAborted = true :=
  acheck_end_in hh M N ha hv hG C hrefl hR hs
    (fun _ hR' => aborts_harness_sim (hsim_hid hh hG) M N ha hR' hr) hver

/-- **A cancellation honoured before an operation is accepted**: the runner was stopped when it
was about to perform the operation named `a`. -/
theorem acheck_cancel (hR : R s₁ s₂) (hs : HSteps G₁ (WStep h₁ M acts₁ view₁) s₁ lines t₁)
    {a : A} (hr : RunL h₁ (cutP (N.is a) (acts₁ lab)) t₁ tr (.ok none t₁'))
    (hver : acheck C n h₂ M N acts₂ view₂ [s₂]
      (lines.map .line ++ [.abort lab (tr.map M.enc) (some a)]) = some res) :
    res.isAborted = true :=
  acheck_end hh M N ha hv hG C hR hs (fun _ hR' => aborts_cut_sim hh M N ha hR' hr) hver

theorem acheck_cancel_in (hrefl : ∀ s, G₂ s s) (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStepIn G₁ h₁ M acts₁ view₁) s₁ lines t₁) {a : A}
    (hr : RunL (Handler.hid G₁ h₁) (cutP (N.is a) (acts₁ lab)) t₁ tr (.ok none t₁'))
    (hver : acheck C n (C.handler h₂) M N (C.acts acts₂) view₂ [s₂]
      (lines.map .line ++ [.abort lab (tr.map M.enc) (some a)]) = some res) :
    res.isAborted = true :=
  acheck_end_in hh M N ha hv hG C hrefl hR hs
    (fun _ hR' => aborts_cut_sim (hsim_hid hh hG) M N ha hR' hr) hver

/-- **A harness failure after the last operation is accepted.** -/
theorem acheck_at_end (hR : R s₁ s₂) (hs : HSteps G₁ (WStep h₁ M acts₁ view₁) s₁ lines t₁)
    {r : α} (hr : RunL h₁ (acts₁ lab) t₁ tr (.ok r t₁')) (htr : tr ≠ [])
    (hver : acheck C n h₂ M N acts₂ view₂ [s₂]
      (lines.map .line ++ [.abort lab (tr.map M.enc) none]) = some res) :
    res.isAborted = true :=
  acheck_end hh M N ha hv hG C hR hs (fun _ hR' => aborts_end_sim hh M N ha hR' hr htr) hver

theorem acheck_at_end_in (hrefl : ∀ s, G₂ s s) (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStepIn G₁ h₁ M acts₁ view₁) s₁ lines t₁) {r : α}
    (hr : RunL (Handler.hid G₁ h₁) (acts₁ lab) t₁ tr (.ok r t₁')) (htr : tr ≠ [])
    (hver : acheck C n (C.handler h₂) M N (C.acts acts₂) view₂ [s₂]
      (lines.map .line ++ [.abort lab (tr.map M.enc) none]) = some res) :
    res.isAborted = true :=
  acheck_end_in hh M N ha hv hG C hrefl hR hs
    (fun _ hR' => aborts_end_sim (hsim_hid hh hG) M N ha hR' hr htr) hver

end Named

/-! ### With enough fuel -/

/-- **A partial line of the model is found with enough fuel**, for listed handlers and actions:
after a behaviour of lines, a run stopped at the operation named `a`. -/
theorem abort_found {h : Handler E σ ε} (M : Matcher E W) (N : OpName E A)
    {acts : Lab → Prog E σ ε α} {view : σ → Ob} (hl : ∀ β (c : E β), (h β c).Listed)
    (hla : ∀ l, Listed (acts l)) {s t t' : σ} {lines : List (Line Lab W Ob)}
    (hst : Steps (WStep h M acts view) s lines t) {lab : Lab} {tr : List (Event E)} {a : A}
    (hc : RunL h (cutP (N.is a) (acts lab)) t tr (.ok none t')) :
    ∃ n, t ∈ checkLines n h M acts view [s] lines ∧
      t' ∈ lineEnds n h M (stopP (N.is a) (acts lab)) (fun _ => true) t (tr.map M.enc) := by
  obtain ⟨n₁, hn₁⟩ := checkLines_complete M hl hla hst
  obtain ⟨n₂, hn₂⟩ := lineEnds_complete M hl (listed_stopP (N.is a) (hla lab))
    (acc := fun _ => true) (runL_stopP (u := ()).2 hc) rfl
  exact ⟨max n₁ n₂,
    checkLines_mono (Nat.le_max_left n₁ n₂) lines _ _ (fun _ h => h) _
      (hn₁ [s] (List.mem_singleton_self _)),
    lineEnds_mono (Nat.le_max_right n₁ n₂) hn₂⟩

/-- **The aborted log is accepted with enough fuel**, for listed model handlers and actions: the
validator lists an end state of the lines from which it finds the run stopped at the operation
the harness failed at. -/
theorem adriver_accepted {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l))
    {s₁ t₁ t₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : Steps (WStep h₁ M acts₁ view₁) s₁ lines t₁) {lab : Lab} {tr : List (Event E)}
    {a : A} {e : ε} (hr : ErrL N h₁ (acts₁ lab) t₁ tr (.op a) e t₁') :
    ∃ n, ∃ t₂ ∈ checkLines n h₂ M acts₂ view₂ [s₂] lines, R t₁ t₂ ∧
      ∃ t₂', t₂' ∈ lineEnds n h₂ M (stopP (N.is a) (acts₂ lab)) (fun _ => true) t₂
        (tr.map M.enc) := by
  obtain ⟨t₂, hst, hR'⟩ := steps_sim hh M ha hv hs s₂ hR
  obtain ⟨t₂', hc, -⟩ := errL_sim (F := fun _ _ => True) hh (fun _ _ _ _ _ _ _ _ => trivial) N
    hr _ t₂ (ha lab) hR'
  obtain ⟨n, hn, hn'⟩ := abort_found M N hl hla hst hc
  exact ⟨n, t₂, hn, hR', t₂', hn'⟩

section FuelIn

variable {h : Handler E σ ε} {M : Matcher E W} {Hd : Hidden σ}

theorem listed_hidden_listAct (hh : ∀ β (c : E β), (h β c).Listed) (n k : Nat) :
    ∀ β (c : E β), (Handler.hidden (Hd.listAct n k) h β c).Listed :=
  fun β c => show Act.Listed (Act.bind _ _) from ⟨Hidden.listed_listAct _ _, fun _ => hh β c⟩

theorem listed_trail_listAct {x : Prog E σ ε α} (hx : Listed x) (n k : Nat) :
    Listed (trail (Hd.listAct (ε := ε) n k) x) :=
  ⟨hx, fun _ => ⟨Hidden.listed_listAct _ _, fun _ => Act.listed_det⟩⟩

theorem listAct_sub_closer {n n' k k' : Nat} (hn : n ≤ n') (hk : k ≤ k') :
    Act.Sub (ε := ε) (Hd.listAct n k) (Hd.closer n' k').act :=
  gapAct_sub fun _ _ hm => Hidden.close_mono hn hk (fun _ h => h) hm

/-- **A stopped run with hidden steps before its operations is found**, by the validator's
check of a partial line, with enough fuel and closure bound, and with any more. -/
theorem stopIn_found (M : Matcher E W) (hh : ∀ β (c : E β), (h β c).Listed)
    (stop : (β : Type) → E β → Bool) {x : Prog E σ ε α} (hx : Listed x) (hc : Hd.Complete)
    {s s' : σ} {tr : List (Event E)}
    (hr : RunL (Handler.hid (Reach Hd.rel) h) (cutP stop x) s tr (.ok none s')) :
    ∃ n k, ∀ n' k', n ≤ n' → k ≤ k' →
      s' ∈ lineEnds n' ((Hd.closer n' k').handler h) M
        (stopP stop (trail (Hd.closer n' k').act x)) (fun _ => true) s (tr.map M.enc) := by
  obtain ⟨k, hk⟩ := runL_hidK_of_hid hr
  obtain ⟨n₁, h₁⟩ := runL_listed_of_hid hc hk
  obtain ⟨m, hm⟩ := lineEnds_complete M (listed_hidden_listAct hh n₁ k)
    (listed_stopP stop (listed_trail_listAct hx n₁ k)) (acc := fun _ => true)
    (runL_stopP (u := ()).2 (runL_cut_trail.2 h₁)) rfl
  refine ⟨max n₁ m, k, fun n' k' hn hk' => ?_⟩
  have hsub := listAct_sub_closer (ε := ε) (Hd := Hd)
    (Nat.le_trans (Nat.le_max_left n₁ m) hn) hk'
  exact lineEnds_sub (hidden_sub hsub h) (psub_stopP stop (psub_trail hsub x))
    (Nat.le_trans (Nat.le_max_right n₁ m) hn) hm

end FuelIn

/-- **The aborted log is accepted with enough fuel, with hidden steps inside actions**, the
aborted one included: the validator of `acheck_exact_in` lists an end state of the lines from
which it finds the run stopped at the operation the harness failed at. -/
theorem adriverIn_accepted {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {H₁ : σ₁ → σ₁ → Prop} {Hd : Hidden σ₂} (hH : HiddenSim R H₁ Hd.rel)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l)) (hc : Hd.Complete)
    {s₁ t₁ t₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps (Reach H₁) (WStepIn (Reach H₁) h₁ M acts₁ view₁) s₁ lines t₁) {lab : Lab}
    {tr : List (Event E)} {a : A} {e : ε}
    (hr : ErrL N (Handler.hid (Reach H₁) h₁) (acts₁ lab) t₁ tr (.op a) e t₁') :
    ∃ n k, ∃ t₂ ∈ gcheckLines (Hd.closer n k) n ((Hd.closer n k).handler h₂) M
        ((Hd.closer n k).acts acts₂) view₂ [s₂] lines, R t₁ t₂ ∧
      ∃ t₂', t₂' ∈ lineEnds n ((Hd.closer n k).handler h₂) M
        (stopP (N.is a) ((Hd.closer n k).acts acts₂ lab)) (fun _ => true) t₂ (tr.map M.enc) := by
  obtain ⟨t₂, hst, hR'⟩ := hstepsIn_sim hh M ha hv (reach_sim hH) hs s₂ hR
  obtain ⟨n₁, k₁, hn₁⟩ := hcheckLinesIn_complete_mono M hl hla hc hst
  obtain ⟨t₂', hcut, -⟩ := errL_sim (F := fun _ _ => True) (hsim_hid hh (reach_sim hH))
    (fun _ _ _ _ _ _ _ _ => trivial) N hr _ t₂ (ha lab) hR'
  obtain ⟨n₂, k₂, hn₂⟩ := stopIn_found M hl (N.is a) (hla lab) hc hcut
  exact ⟨max n₁ n₂, max k₁ k₂, t₂,
    hn₁ _ _ (Nat.le_max_left ..) (Nat.le_max_left ..) [s₂] (List.mem_singleton_self _), hR',
    t₂', hn₂ _ _ (Nat.le_max_right ..) (Nat.le_max_right ..)⟩

end Driver

end Prog

end Composed
