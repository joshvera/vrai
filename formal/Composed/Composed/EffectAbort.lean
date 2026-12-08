import Composed.EffectHidden
import Composed.EffectKeyed

/-!
# Abort lines

A `Line` is an action that ran to a good end. An action that performed an operation and did not
complete fits no line. An **abort line** records it: the action, the operations that returned
before it stopped, a reason, and the operation that was attempted and did not return, if there
was one. It is the last entry of a log.

* Reasons (`Reason`). Only `harness` can be accepted. `notEnabled` and `workload` are reports of
  an error: the validator never accepts them, and says whether the error is the model's.
* `cutP stop x` is the interruptible action: `x`, which may stop before any operation that
  `stop` allows and return `none`, or run to its end and return `some a`. `stopP stop x` keeps
  only the runs that were stopped.
* `ErrL` is a failed logged run with the place it failed: at an operation, named (`Site.op`),
  or in a step-layer part (`Site.part`). `errL_sim`: under a simulating driver, a run that
  failed at an operation is, in the model, a run with the same log stopped at that operation;
  a run that failed in a step-layer part is a failure of the model with the same log and error.
  No hypothesis says that the driver's operations do not fail.
* `Aborts`: when an abort line is accepted. Reason `harness`, at least one operation, and
  either the model can perform the logged operations and arrive at the attempted operation
  (`StopsAt`), or, with no attempted operation, it can perform them and end well.
* `Fault`: when an entry reports an error of the model. `workload`: the model has a failing run
  with the logged operations (`ModelErr`); a legal model has none, so this is the checker's to
  report, like a violation of the commit rule. `notEnabled`: the model blocks at the attempted
  operation after an operation (`Blocks`), which is the commit rule. `harness`: the model fails
  with the logged operations, at least one.
* `AStep` reads a log of lines and abort lines over `AState`: a state, or one of the two ways a
  log ends (`aborted`, `fault`). `abort_ends`: no entry is accepted after an abort line.
* `acheck` is the validator, with a `Closer` for hidden steps between entries. Its answer is
  exact (`acheck_exact`, `acheck_exact_gap`; `acheck_exact_in` with hidden steps inside
  actions). `acheck_only_harness`: an accepted abort line has reason `harness`, at least one
  operation, and nothing after it.
* The driver theorem for aborted logs, from the driver's failed run: `acheck_harness` (failed
  at an operation: accepted), `acheck_at_end` (ran to its end: accepted), `acheck_fault` (failed
  in a step-layer part: reported as an error of the model), and with enough fuel
  `adriver_accepted`, `adriver_fault_found`.
* `rollback_related`: a run that failed with an empty log, at an operation that kept the
  driver's state related to the model's, leaves the driver related to the model's state before
  the action once the workload's own state is restored. No line is written and the log goes on.
* `abort_related`: the condition under which a log could resume after an abort; the format does
  not resume, because the model's state is then one in the middle of an action.
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α : Type}

/-! ## Names of operations -/

/-- How an attempted operation is written on an abort line: a name for each operation, and the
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
  rcases runL_bind_iff.1 hr with ⟨r, s', tr₁, tr₂, rfl, hx, hf⟩ | ⟨e, s', rfl, hx⟩
  · cases r with
    | none =>
      obtain ⟨rfl, rfl⟩ := runL_ret_iff.1 hf
      exact .bindOk (runL_then_ret hx rfl) runL_ret
    | some r =>
      cases r with
      | inl a' => exact .bindOk (runL_then_ret hx rfl) hf
      | inr b =>
        rcases runL_bind_iff.1 hf with ⟨b', s'', tr₃, tr₄, rfl, h₃, h₄⟩ | ⟨e, s'', rfl, h₃⟩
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
  · rintro (⟨r, s₁, tr₁, tr₂, rfl, hx, hf⟩ | ⟨e, s₁, he, -⟩)
    · obtain ⟨rfl, hrun⟩ := runL_act_iff.1 hf
      obtain ⟨hn, he⟩ := Act.run_assume.1 hrun
      cases he
      cases r with
      | some _ => cases hn
      | none => rw [List.append_nil]; exact hx
    · cases he
  · intro hx
    exact Or.inl ⟨none, s', tr, [], (List.append_nil _).symm, hx,
      .act (Act.run_assume.2 ⟨rfl, rfl⟩)⟩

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
`a`: a run with the same log that stops at an operation named `a`, in a state `F` relates the
driver's to. In a step-layer part: a failure with the same log and error, in a related state. -/
def FailsLike (N : OpName E A) (R F : σ₁ → σ₂ → Prop) (h₂ : Handler E σ₂ ε)
    (x₂ : Prog E σ₂ ε α) (s₂ : σ₂) (tr : List (Event E)) (e : ε) (s₁' : σ₁) : Site A → Prop
  | .op a => ∃ t₂, RunL h₂ (cutP (N.is a) x₂) s₂ tr (.ok none t₂) ∧ F s₁' t₂
  | .part => ∃ t₂, RunL h₂ x₂ s₂ tr (.err e t₂) ∧ R s₁' t₂

/-- **A failed run of a simulating driver, in the model, from where it failed.** If the run
failed at an operation, the model has a run with the same log that stops at that operation; if
it failed in a step-layer part, the model's run fails there with the same error. The driver's
failed operation needs no counterpart in the model, and nothing is assumed about which of the
driver's operations can fail. `F` says what a failed operation of the driver keeps of the
relation to the model's state before the operation (`hf`; nothing, in general). -/
theorem errL_sim {R F : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂)
    (hf : ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') → F s₁' s₂)
    (N : OpName E A) {α : Type} {x₁ : Prog E σ₁ ε α} {s₁ s₁' : σ₁} {tr : List (Event E)}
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

end Sim

/-! ## A failed first operation: the log goes on -/

/-- Every step-layer part of the program keeps `I`, however it ends. -/
def PartsKeep (I : σ → Prop) : {α : Type} → Prog E σ ε α → Prop
  | _, .act x => ∀ s o, I s → x.Run s o → I o.state
  | _, .op _ => True
  | _, .bind x f => PartsKeep I x ∧ ∀ a, PartsKeep I (f a)
  | _, .loop k _ => ∀ a, PartsKeep I (k a)

/-- A run with an empty log performed no operation that returned. If its step-layer parts keep
`I`, and so does an operation that fails, the run keeps `I`. -/
theorem runL_nil_keeps {h : Handler E σ ε} {I : σ → Prop}
    (hop : ∀ β (c : E β) s e s', I s → (h β c).Run s (.err e s') → I s') {x : Prog E σ ε α}
    {s : σ} {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h x s tr o) :
    tr = [] → PartsKeep I x → I s → I o.state := by
  induction hr with
  | act hx => intro _ hk hI; exact hk _ _ hI hx
  | @op _ c s o hc =>
    intro htr _ hI
    cases o with
    | ok b s' => cases htr
    | err e s' => exact hop _ c _ _ _ hI hc
  | bindOk _ _ ih₁ ih₂ =>
    intro htr hk hI
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 htr
    exact ih₂ h₂ (hk.2 _) (ih₁ h₁ hk.1 hI)
  | bindErr _ ih => intro htr hk hI; exact ih htr hk.1 hI
  | loop _ ih =>
    intro htr hk hI
    refine ih htr ⟨hk _, fun r => ?_⟩ hI
    cases r with
    | inl a => exact hk
    | inr b =>
      intro s o hI' ho
      rw [Act.run_pure] at ho
      subst ho
      exact hI'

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

/-- **A failed first operation that changed nothing: the log goes on.** A run of an action in a
world ended, well or not, with an empty log: no operation returned. If an operation of the
driver that fails keeps its state related to the model's state (`hf`: `NotEnabled`, or a harness
failure that changed nothing), then once the workload's own state is put back, the driver's
world is related to the model's world before the action. So no line is written, and every
driver theorem applies to the log that follows. The workload's state must be put back: the
step-layer parts before the first operation may have written it. -/
theorem rollback_related {ρ τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    (hf : ∀ β (c : E β) t₁ t₂ e t₁', R t₁ t₂ → (h₁ β c).Run t₁ (.err e t₁') → R t₁' t₂)
    {x : Prog E ρ ε α} {w : ρ × τ₁} {v : ρ × τ₂} (hR : World R w v) {o : Out (ρ × τ₁) ε α}
    (hr : RunL (Handler.at (Lens.snd ρ τ₁) h₁) (inWorld τ₁ x) w [] o) :
    World R (w.1, o.state.2) v := by
  refine ⟨hR.1, runL_nil_keeps (I := fun w' : ρ × τ₁ => R w'.2 v.2) ?_ hr rfl
    (partsKeep_inWorld (fun t => R t v.2) x) hR.2⟩
  intro β c s e s' hI ho
  obtain ⟨o', ho', he⟩ := (Act.run_zoom (Lens.snd ρ τ₁) (h₁ β c) s _).1 ho
  cases o' with
  | ok _ _ => cases he
  | err e' t' =>
    cases he
    exact hf β c _ _ _ _ hI ho'

/-! ## What an abort line means -/

variable {W : Type} [DecidableEq W] {Lab Ob : Type} [DecidableEq Ob] {A : Type} [DecidableEq A]

/-- What an entry that is not a line reports. -/
inductive Reason where
  /-- The harness failed at an operation, or after the last one and before the line was
  written. The only reason of an accepted abort line. -/
  | harness
  /-- An operation after the first could not happen. Never accepted: an error of the model
  (the commit rule) or of the driver. -/
  | notEnabled
  /-- The action failed in a step-layer part. Never accepted: an error of the model, or a
  failure the model does not have. -/
  | workload
  deriving DecidableEq

/-- The model can perform the operations `ops` of action `lab` from `s` and arrive at an
operation named `a`. -/
def StopsAt (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A) (acts : Lab → Prog E σ ε α)
    (s : σ) (lab : Lab) (a : A) (ops : List W) : Prop :=
  ∃ tr t, ops = tr.map M.enc ∧ RunL h (cutP (N.is a) (acts lab)) s tr (.ok none t)

/-- The model has a run of action `lab` from `s` that performs the operations `ops` and
fails. -/
def ModelErr (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α) (s : σ)
    (lab : Lab) (ops : List W) : Prop :=
  ∃ tr e s', ops = tr.map M.enc ∧ RunL h (acts lab) s tr (.err e s')

/-- The model can perform the operations `ops` of action `lab` from `s` and arrive at the
operation named `a` in a state where that operation has no outcome. -/
def Blocks (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A) (acts : Lab → Prog E σ ε α)
    (s : σ) (lab : Lab) (a : A) (ops : List W) : Prop :=
  ∃ β c, N.dec a = some ⟨β, c⟩ ∧ ∃ tr t, ops = tr.map M.enc ∧
    RunL h (cutP (N.is a) (acts lab)) s tr (.ok none t) ∧ ∀ o, ¬ (h β c).Run t o

/-- **When an abort line is accepted.** The reason is `harness`, at least one operation
returned, and the model can perform the logged operations and then: arrive at the operation the
harness failed at (`tried = some a`), or end well (`tried = none`: the harness failed after the
last operation). With no operation the action did not happen, as far as the log says, and no
line is written. -/
def Aborts (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A) (acts : Lab → Prog E σ ε α)
    (s : σ) (lab : Lab) : Reason → List W → Option A → Prop
  | .harness, ops, some a => ops ≠ [] ∧ StopsAt h M N acts s lab a ops
  | .harness, ops, none =>
    ops ≠ [] ∧ ∃ tr r s', ops = tr.map M.enc ∧ RunL h (acts lab) s tr (.ok r s')
  | _, _, _ => False

/-- **When an entry reports an error of the model.** `workload`: the model has a failing run
with the logged operations. `notEnabled`: after at least one operation the model blocks at the
attempted operation, against the commit rule. `harness`: the model fails with the logged
operations, at least one. -/
def Fault (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A) (acts : Lab → Prog E σ ε α)
    (s : σ) (lab : Lab) : Reason → List W → Option A → Prop
  | .workload, ops, _ => ModelErr h M acts s lab ops
  | .harness, ops, _ => ops ≠ [] ∧ ModelErr h M acts s lab ops
  | .notEnabled, ops, some a => ops ≠ [] ∧ Blocks h M N acts s lab a ops
  | .notEnabled, _, none => False

/-- A log entry: a line, or an abort line (the action, the reason, the operations that
returned, and the operation that was attempted and did not return, if any; no observation,
since the state after is not known). -/
inductive ALine (Lab W Ob A : Type) where
  | line (ln : Line Lab W Ob)
  | abort (lab : Lab) (reason : Reason) (ops : List W) (tried : Option A)

/-- Where a log stands: in a state, or at one of its two ends after an abort line. -/
inductive AState (σ : Type) where
  | live (s : σ)
  /-- An accepted abort line: the implementation's state is not known. -/
  | aborted
  /-- A reported error of the model. -/
  | fault

/-- One log entry, from the meaning of a line, of an accepted abort and of a reported error. A
line steps between states; an abort line ends the log; nothing steps from an end. -/
def AStepOf (line : σ → Line Lab W Ob → σ → Prop)
    (ab ft : σ → Lab → Reason → List W → Option A → Prop) :
    AState σ → ALine Lab W Ob A → AState σ → Prop
  | .live s, .line ln, .live s' => line s ln s'
  | .live s, .abort lab r ops a, .aborted => ab s lab r ops a
  | .live s, .abort lab r ops a, .fault => ft s lab r ops a
  | _, _, _ => False

/-- One log entry. -/
def AStep (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A) (acts : Lab → Prog E σ ε α)
    (view : σ → Ob) : AState σ → ALine Lab W Ob A → AState σ → Prop :=
  AStepOf (WStep h M acts view) (Aborts h M N acts) (Fault h M N acts)

/-- One log entry of an implementation with hidden steps `G` inside its actions: before every
operation, and before a line's observation. -/
def AStepIn (G : σ → σ → Prop) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) :
    AState σ → ALine Lab W Ob A → AState σ → Prop :=
  AStepOf (WStepIn G h M acts view) (Aborts (Handler.hid G h) M N acts)
    (Fault (Handler.hid G h) M N acts)

/-- A gap between entries: between states it is `G`, and an end stays where it is. -/
def aGap (G : σ → σ → Prop) : AState σ → AState σ → Prop
  | .live s, .live t => G s t
  | .aborted, .aborted => True
  | .fault, .fault => True
  | _, _ => False

/-- The log ended: at an accepted abort line, or at a reported error. -/
def AState.ended : AState σ → Prop
  | .live _ => False
  | _ => True

section Ends

variable {line line' : σ → Line Lab W Ob → σ → Prop}
  {ab ft ab' ft' : σ → Lab → Reason → List W → Option A → Prop} {G : σ → σ → Prop}

theorem astep_of_line {s s' : σ} {ln : Line Lab W Ob} (h : line s ln s') :
    AStepOf line ab ft (.live s) (.line ln) (.live s') := h

theorem astep_of_abort {s : σ} {lab : Lab} {r : Reason} {ops : List W} {a : Option A}
    (h : ab s lab r ops a) : AStepOf line ab ft (.live s) (.abort lab r ops a) .aborted := h

theorem astep_of_fault {s : σ} {lab : Lab} {r : Reason} {ops : List W} {a : Option A}
    (h : ft s lab r ops a) : AStepOf line ab ft (.live s) (.abort lab r ops a) .fault := h

theorem aGap_of {s t : σ} (h : G s t) : aGap G (.live s) (.live t) := h

theorem AStepOf.congr (hl : ∀ s ln s', line s ln s' → line' s ln s')
    (ha : ∀ s lab r ops a, ab s lab r ops a → ab' s lab r ops a)
    (hf : ∀ s lab r ops a, ft s lab r ops a → ft' s lab r ops a)
    {o o' : AState σ} {e : ALine Lab W Ob A} (hs : AStepOf line ab ft o e o') :
    AStepOf line' ab' ft' o e o' := by
  cases o with
  | live s =>
    cases e with
    | line ln =>
      cases o' with
      | live s' => exact hl _ _ _ hs
      | aborted => exact hs
      | fault => exact hs
    | abort lab r ops a =>
      cases o' with
      | live s' => exact hs
      | aborted => exact ha _ _ _ _ _ hs
      | fault => exact hf _ _ _ _ _ hs
  | aborted => cases e <;> cases o' <;> exact hs
  | fault => cases e <;> cases o' <;> exact hs

theorem astep_live {o o' : AState σ} {e : ALine Lab W Ob A} (hs : AStepOf line ab ft o e o') :
    ∃ s, o = .live s := by
  cases o with
  | live s => exact ⟨s, rfl⟩
  | aborted => cases e <;> cases o' <;> exact hs.elim
  | fault => cases e <;> cases o' <;> exact hs.elim

theorem astep_line {o o' : AState σ} {ln : Line Lab W Ob}
    (hs : AStepOf line ab ft o (.line ln) o') :
    ∃ s s', o = .live s ∧ o' = .live s' ∧ line s ln s' := by
  obtain ⟨s, rfl⟩ := astep_live hs
  cases o' with
  | live s' => exact ⟨s, s', rfl, rfl, hs⟩
  | aborted => exact hs.elim
  | fault => exact hs.elim

theorem astep_abort {o o' : AState σ} {lab : Lab} {r : Reason} {ops : List W} {a : Option A}
    (hs : AStepOf line ab ft o (.abort lab r ops a) o') :
    ∃ s, o = .live s ∧
      ((o' = .aborted ∧ ab s lab r ops a) ∨ (o' = .fault ∧ ft s lab r ops a)) := by
  obtain ⟨s, rfl⟩ := astep_live hs
  cases o' with
  | live s' => exact hs.elim
  | aborted => exact ⟨s, rfl, Or.inl ⟨rfl, hs⟩⟩
  | fault => exact ⟨s, rfl, Or.inr ⟨rfl, hs⟩⟩

theorem aGap_live {s : σ} {o : AState σ} (hg : aGap G (.live s) o) :
    ∃ t, o = .live t ∧ G s t := by
  cases o with
  | live t => exact ⟨t, rfl, hg⟩
  | aborted => exact hg.elim
  | fault => exact hg.elim

theorem aGap_ended {o o' : AState σ} (he : o.ended) (hg : aGap G o o') : o' = o := by
  cases o <;> cases o' <;> first | rfl | exact hg.elim | exact he.elim

theorem aGap_eq {o o' : AState σ} : aGap Eq o o' ↔ o = o' := by
  cases o <;> cases o' <;> simp [aGap]

/-- With no gap, a behaviour of entries with gaps is a behaviour of entries. -/
theorem hsteps_aGap_eq {r : AState σ → ALine Lab W Ob A → AState σ → Prop} {o o' : AState σ}
    {entries : List (ALine Lab W Ob A)} :
    HSteps (aGap Eq) r o entries o' ↔ Steps r o entries o' :=
  ⟨fun hs => hsteps_eq.1 (hs.mono (fun _ _ => aGap_eq.1) fun _ _ _ h => h),
   fun hs => (hsteps_eq.2 hs).mono (fun _ _ => aGap_eq.2) fun _ _ _ h => h⟩

/-- **The log ends at an abort line**, with hidden steps between entries or without: whatever
comes before it, nothing is accepted or reported after it. -/
theorem abort_ends_gap {o o' : AState σ} {pre rest : List (ALine Lab W Ob A)} {lab : Lab}
    {r : Reason} {ops : List W} {a : Option A}
    (hs : HSteps (aGap G) (AStepOf line ab ft) o (pre ++ .abort lab r ops a :: rest) o') :
    rest = [] ∧ o'.ended := by
  induction pre generalizing o with
  | cons ln pre ih =>
    cases hs with
    | step _ _ h₂ => exact ih h₂
  | nil =>
    cases hs with
    | @step _ _ o₁ _ _ _ _ h₁ h₂ =>
      have he : o₁.ended := by
        obtain ⟨s, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := astep_abort h₁ <;> trivial
      cases h₂ with
      | done hg => exact ⟨rfl, aGap_ended he hg ▸ he⟩
      | step hg h₃ _ =>
        cases aGap_ended he hg
        obtain ⟨s, rfl⟩ := astep_live h₃
        exact he.elim

theorem abort_ends {o o' : AState σ} {pre rest : List (ALine Lab W Ob A)} {lab : Lab}
    {r : Reason} {ops : List W} {a : Option A}
    (hs : Steps (AStepOf line ab ft) o (pre ++ .abort lab r ops a :: rest) o') :
    rest = [] ∧ o'.ended :=
  abort_ends_gap (hsteps_aGap_eq.2 hs)

/-- A log of lines only is a logged behaviour, as before. -/
theorem asteps_lines {s : σ} {lines : List (Line Lab W Ob)} {o' : AState σ} :
    Steps (AStepOf line ab ft) (.live s) (lines.map .line) o' ↔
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
          (show AStepOf line ab ft (.live _) (.line _) (.live _) from h₁) (ih.2 ⟨s', rfl, h₂⟩)

/-- Lines with gaps, then an abort line from the state they end in, to the end `o`. -/
theorem hsteps_abort {s t : σ} {lines : List (Line Lab W Ob)} {lab : Lab} {r : Reason}
    {ops : List W} {a : Option A} {o : AState σ} (hs : HSteps G line s lines t)
    (ha : AStepOf line ab ft (.live t) (.abort lab r ops a) o) :
    HSteps (aGap G) (AStepOf line ab ft) (.live s)
      (lines.map .line ++ [.abort lab r ops a]) o := by
  induction hs with
  | done hg =>
    refine .step (t := .live _) (s₁ := o) (show aGap G (.live _) (.live _) from hg) ha (.done ?_)
    cases o with
    | live _ => exact ha.elim
    | aborted => trivial
    | fault => trivial
  | step h₀ h₁ _ ih =>
    exact .step (t := .live _) (s₁ := .live _) (show aGap G (.live _) (.live _) from h₀)
      (show AStepOf line ab ft (.live _) (.line _) (.live _) from h₁) (ih ha)

/-- **A log that ends in an abort line** is its lines, then the abort line from where they
end. -/
theorem hsteps_abort_iff {s : σ} {lines : List (Line Lab W Ob)} {lab : Lab} {r : Reason}
    {ops : List W} {a : Option A} {o : AState σ} :
    HSteps (aGap G) (AStepOf line ab ft) (.live s) (lines.map .line ++ [.abort lab r ops a]) o ↔
      ∃ t, HSteps G line s lines t ∧ AStepOf line ab ft (.live t) (.abort lab r ops a) o := by
  refine ⟨fun hs => ?_, fun ⟨t, hs, ha⟩ => hsteps_abort hs ha⟩
  induction lines generalizing s with
  | nil =>
    cases hs with
    | @step _ _ o₁ _ _ _ hg h₁ h₂ =>
      obtain ⟨t, rfl, hg⟩ := aGap_live hg
      have he : o₁.ended := by
        obtain ⟨s, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := astep_abort h₁ <;> trivial
      cases h₂ with
      | done hg' =>
        cases aGap_ended he hg'
        exact ⟨t, .done hg, h₁⟩
  | cons ln lines ih =>
    cases hs with
    | step hg h₁ h₂ =>
      obtain ⟨t, rfl, hg⟩ := aGap_live hg
      obtain ⟨t', s₁, ht, rfl, hw⟩ := astep_line h₁
      cases ht
      obtain ⟨u, hst, ha⟩ := ih h₂
      exact ⟨u, .step hg hw hst, ha⟩

end Ends

/-- **Only a harness failure after an operation is an accepted abort line.** -/
theorem aborts_only_harness {h : Handler E σ ε} {M : Matcher E W} {N : OpName E A}
    {acts : Lab → Prog E σ ε α} {s : σ} {lab : Lab} {r : Reason} {ops : List W} {a : Option A}
    (hab : Aborts h M N acts s lab r ops a) : r = .harness ∧ ops ≠ [] := by
  cases r with
  | harness => cases a <;> exact ⟨rfl, hab.1⟩
  | notEnabled => exact hab.elim
  | workload => exact hab.elim

/-! ## Checking an abort line -/

/-- A found outcome that failed after consuming the whole wire log. -/
def errEnd : Option (Out (σ × List W) ε α) → Bool
  | some (.err _ (_, [])) => true
  | _ => false

theorem errEnd_eq {r : Option (Out (σ × List W) ε α)} :
    errEnd r = true ↔ ∃ e s', r = some (.err e (s', [])) := by
  match r with
  | none => simp [errEnd]
  | some (.ok _ _) => simp [errEnd]
  | some (.err e (s', _ :: _)) => simp [errEnd]
  | some (.err e (s', [])) => simp [errEnd]

/-- Some run of `x` from `s` under `h` performs exactly `w` and fails, found by `Act.eval` with
loop fuel `n`. -/
def errFound (n : Nat) (h : Handler E σ ε) (M : Matcher E W) (x : Prog E σ ε α) (s : σ)
    (w : List W) : Bool :=
  (Act.eval n (replay h M x) (s, w)).any errEnd

section OneLine

variable {n : Nat} {h : Handler E σ ε} {M : Matcher E W} {x : Prog E σ ε α} {s : σ}
  {w : List W}

theorem replay_err {e : ε} {s' : σ} : (replay h M x).Run (s, w) (.err e (s', [])) ↔
    ∃ tr, w = tr.map M.enc ∧ RunL h x s tr (.err e s') := by
  rw [replay_end h M x s w _ rfl]
  constructor
  · rintro ⟨tr, o, hw, hr, he⟩
    cases o with
    | ok _ _ => cases he
    | err e' s₁ => cases he; exact ⟨tr, hw, hr⟩
  · rintro ⟨tr, hw, hr⟩
    exact ⟨tr, _, hw, hr, rfl⟩

theorem errFound_iff : errFound n h M x s w = true ↔
    ∃ e s', some (Out.err e (s', [])) ∈ Act.eval n (replay h M x) (s, w) := by
  simp only [errFound, List.any_eq_true, errEnd_eq]
  constructor
  · rintro ⟨r, hr, e, s', rfl⟩; exact ⟨e, s', hr⟩
  · rintro ⟨e, s', hr⟩; exact ⟨_, hr, e, s', rfl⟩

/-- **The failure check is sound.** -/
theorem errFound_sound (hm : errFound n h M x s w = true) :
    ∃ tr e s', w = tr.map M.enc ∧ RunL h x s tr (.err e s') := by
  obtain ⟨e, s', ho⟩ := errFound_iff.1 hm
  obtain ⟨tr, hw, hr⟩ := replay_err.1 (Act.eval_sound ho)
  exact ⟨tr, e, s', hw, hr⟩

/-- **The failure check is exact** when the search did not give up. -/
theorem errFound_exact (hg : gaveUp n h M x s w = false) :
    errFound n h M x s w = true ↔ ∃ tr e s', w = tr.map M.enc ∧ RunL h x s tr (.err e s') := by
  refine ⟨errFound_sound, ?_⟩
  rintro ⟨tr, e, s', rfl, hr⟩
  have hn : none ∉ Act.eval n (replay h M x) (s, tr.map M.enc) := by
    intro hn
    have := List.any_eq_false.1 hg none hn
    simp at this
  exact errFound_iff.2 ⟨e, s', (Act.eval_exact hn _).2 (replay_err.2 ⟨tr, rfl, hr⟩)⟩

theorem errFound_mono {m : Nat} (hnm : n ≤ m) (hm : errFound n h M x s w = true) :
    errFound m h M x s w = true := by
  obtain ⟨e, s', ho⟩ := errFound_iff.1 hm
  exact errFound_iff.2 ⟨e, s', Act.eval_mono hnm _ _ _ ho⟩

end OneLine

/-- **The failure check is complete** for listed handlers and programs. -/
theorem errFound_complete {h : Handler E σ ε} (M : Matcher E W)
    (hh : ∀ β (c : E β), (h β c).Listed) {x : Prog E σ ε α} (hx : Listed x) {s s' : σ}
    {tr : List (Event E)} {e : ε} (hr : RunL h x s tr (.err e s')) :
    ∃ n, errFound n h M x s (tr.map M.enc) = true := by
  obtain ⟨n, hn⟩ := Act.eval_complete (replay_err.2 ⟨tr, rfl, hr⟩) (listed_replay M hh hx)
  exact ⟨n, errFound_iff.2 ⟨e, s', hn⟩⟩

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

/-! ## Checking a log of lines and abort lines -/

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

/-- Whether the model fails with operations `ops` from some state of `front`. -/
def errOk {γ : Type} (n : Nat) (h : Handler E σ ε) (M : Matcher E W) (x : Prog E σ ε γ)
    (front : List σ) (ops : List W) : Option Bool :=
  if front.all fun s => !gaveUp n h M x s ops then
    some (front.any fun s => errFound n h M x s ops)
  else none

theorem errOk_exact {γ : Type} {x : Prog E σ ε γ} {front : List σ} {ops : List W} {b : Bool}
    (hv : errOk n h M x front ops = some b) :
    b = true ↔ ∃ s ∈ front, ∃ tr e s', ops = tr.map M.enc ∧ RunL h x s tr (.err e s') := by
  simp only [errOk] at hv
  split at hv
  · rename_i hg
    cases hv
    simp only [List.all_eq_true, Bool.not_eq_true'] at hg
    rw [List.any_eq_true]
    constructor
    · rintro ⟨s, hs, hf⟩; exact ⟨s, hs, errFound_sound hf⟩
    · rintro ⟨s, hs, ha⟩; exact ⟨s, hs, (errFound_exact (hg s hs)).2 ha⟩
  · cases hv

/-- Whether the model blocks at the operation named `a` after operations `ops`, from some state
of `front`: `none` if a search gave up, or if an evaluation of the operation neither listed an
outcome nor ended without one. -/
def blocksOk (n : Nat) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (front : List σ) (lab : Lab) (a : A) (ops : List W) :
    Option Bool :=
  match N.dec a with
  | none => some false
  | some ⟨β, c⟩ =>
    if front.all fun s => !gaveUp n h M (stopP (N.is a) (acts lab)) s ops then
      let stops := front.flatMap fun s =>
        lineEnds n h M (stopP (N.is a) (acts lab)) (fun _ => true) s ops
      if stops.any fun t => (Act.eval n (h β c) t).isEmpty then some true
      else if stops.all fun t => (Act.eval n (h β c) t).any Option.isSome then some false
      else none
    else none

theorem blocksOk_exact {front : List σ} {lab : Lab} {a : A} {ops : List W} {b : Bool}
    (hv : blocksOk n h M N acts front lab a ops = some b) :
    b = true ↔ ∃ s ∈ front, Blocks h M N acts s lab a ops := by
  unfold blocksOk at hv
  split at hv
  · rename_i hd
    cases hv
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    rintro s - ⟨β, c, hc, -⟩
    rw [hd] at hc
    cases hc
  · rename_i β c hd
    split at hv
    · rename_i hg
      simp only [List.all_eq_true, Bool.not_eq_true'] at hg
      have hstop : ∀ t, (t ∈ front.flatMap fun s =>
          lineEnds n h M (stopP (N.is a) (acts lab)) (fun _ => true) s ops) ↔
          ∃ s ∈ front, ∃ tr, ops = tr.map M.enc ∧
            RunL h (cutP (N.is a) (acts lab)) s tr (.ok none t) := by
        intro t
        rw [List.mem_flatMap]
        constructor
        · rintro ⟨s, hs, hm⟩
          obtain ⟨tr, u, hw, hr, -⟩ := lineEnds_sound hm
          exact ⟨s, hs, tr, hw, runL_stopP.1 hr⟩
        · rintro ⟨s, hs, tr, hw, hr⟩
          exact ⟨s, hs, (lineEnds_exact (hg s hs)).2 ⟨tr, (), hw, runL_stopP.2 hr, rfl⟩⟩
      simp only at hv
      split at hv
      · rename_i hany
        cases hv
        simp only [true_iff]
        obtain ⟨t, ht, he⟩ := List.any_eq_true.1 hany
        obtain ⟨s, hs, tr, hw, hr⟩ := (hstop t).1 ht
        have he' : Act.eval n (h β c) t = [] := List.isEmpty_iff.1 he
        refine ⟨s, hs, β, c, hd, tr, t, hw, hr, fun o ho => ?_⟩
        have := (Act.eval_exact (by rw [he']; exact List.not_mem_nil) o).2 ho
        rw [he'] at this
        exact List.not_mem_nil this
      · split at hv
        · rename_i hall
          cases hv
          simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          rintro s hs ⟨β', c', hc, tr, t, hw, hr, hno⟩
          rw [hd] at hc
          cases hc
          have ht := (hstop t).2 ⟨s, hs, tr, hw, hr⟩
          obtain ⟨r, hr', hsome⟩ := List.any_eq_true.1 (List.all_eq_true.1 hall t ht)
          cases r with
          | none => cases hsome
          | some o => exact hno o (Act.eval_sound hr')
        · cases hv
    · cases hv

/-- Whether an abort line is accepted from some state of `front`: `none` if a search gave up,
else the answer, exactly (`abortOk_exact`). -/
def abortOk (n : Nat) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (front : List σ) (lab : Lab) :
    Reason → List W → Option A → Option Bool
  | .harness, ops, some a =>
    if ops.isEmpty then some false
    else runsOk n h M (stopP (N.is a) (acts lab)) front ops
  | .harness, ops, none =>
    if ops.isEmpty then some false else runsOk n h M (acts lab) front ops
  | _, _, _ => some false

theorem abortOk_exact {front : List σ} {lab : Lab} {r : Reason} {ops : List W} {a : Option A}
    {b : Bool} (hv : abortOk n h M N acts front lab r ops a = some b) :
    b = true ↔ ∃ s ∈ front, Aborts h M N acts s lab r ops a := by
  have hemp : ∀ {P : σ → Prop}, ops.isEmpty = true → (false = true ↔ ∃ s ∈ front,
      ops ≠ [] ∧ P s) := fun he =>
    ⟨fun h => (by cases h), fun ⟨_, _, hne, _⟩ => (hne (List.isEmpty_iff.1 he)).elim⟩
  have hne : ∀ {P : σ → Prop}, ¬ ops.isEmpty = true → ((∃ s ∈ front, P s) ↔ ∃ s ∈ front,
      ops ≠ [] ∧ P s) := fun he =>
    ⟨fun ⟨s, hs, hp⟩ => ⟨s, hs, fun h0 => he (List.isEmpty_iff.2 h0), hp⟩,
     fun ⟨s, hs, _, hp⟩ => ⟨s, hs, hp⟩⟩
  cases r with
  | harness =>
    cases a with
    | some a =>
      simp only [abortOk] at hv
      split at hv
      · rename_i he; cases hv; exact hemp he
      · rename_i he
        rw [runsOk_exact hv]
        refine Iff.trans ?_ (hne he)
        constructor
        · rintro ⟨s, hs, tr, u, t, hw, hr⟩; exact ⟨s, hs, tr, t, hw, runL_stopP.1 hr⟩
        · rintro ⟨s, hs, tr, t, hw, hr⟩; exact ⟨s, hs, tr, (), t, hw, runL_stopP.2 hr⟩
    | none =>
      simp only [abortOk] at hv
      split at hv
      · rename_i he; cases hv; exact hemp he
      · rename_i he
        rw [runsOk_exact hv]
        exact hne he
  | notEnabled => cases hv; simp [Aborts]
  | workload => cases hv; simp [Aborts]

/-- Whether an entry reports an error of the model from some state of `front`. -/
def faultOk (n : Nat) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (front : List σ) (lab : Lab) :
    Reason → List W → Option A → Option Bool
  | .workload, ops, _ => errOk n h M (acts lab) front ops
  | .harness, ops, _ => if ops.isEmpty then some false else errOk n h M (acts lab) front ops
  | .notEnabled, ops, some a =>
    if ops.isEmpty then some false else blocksOk n h M N acts front lab a ops
  | .notEnabled, _, none => some false

theorem faultOk_exact {front : List σ} {lab : Lab} {r : Reason} {ops : List W} {a : Option A}
    {b : Bool} (hv : faultOk n h M N acts front lab r ops a = some b) :
    b = true ↔ ∃ s ∈ front, Fault h M N acts s lab r ops a := by
  have hemp : ∀ {P : σ → Prop}, ops.isEmpty = true → (false = true ↔ ∃ s ∈ front,
      ops ≠ [] ∧ P s) := fun he =>
    ⟨fun h => (by cases h), fun ⟨_, _, hne, _⟩ => (hne (List.isEmpty_iff.1 he)).elim⟩
  have hne : ∀ {P : σ → Prop}, ¬ ops.isEmpty = true → ((∃ s ∈ front, P s) ↔ ∃ s ∈ front,
      ops ≠ [] ∧ P s) := fun he =>
    ⟨fun ⟨s, hs, hp⟩ => ⟨s, hs, fun h0 => he (List.isEmpty_iff.2 h0), hp⟩,
     fun ⟨s, hs, _, hp⟩ => ⟨s, hs, hp⟩⟩
  cases r with
  | workload => exact errOk_exact hv
  | harness =>
    simp only [faultOk] at hv
    split at hv
    · rename_i he; cases hv; exact hemp he
    · rename_i he
      rw [errOk_exact hv]
      exact hne he
  | notEnabled =>
    cases a with
    | none => cases hv; simp [Fault]
    | some a =>
      simp only [faultOk] at hv
      split at hv
      · rename_i he; cases hv; exact hemp he
      · rename_i he
        rw [blocksOk_exact hv]
        exact hne he

/-- How a checked log ends: in one of the listed states, or at an abort line, with whether it
is accepted and whether it reports an error of the model. -/
inductive AEnd (σ : Type) where
  | states (ends : List σ)
  | ended (aborted fault : Bool)
  deriving DecidableEq

/-- The log ended in an accepted abort line. -/
def AEnd.isAborted : AEnd σ → Bool
  | .ended b _ => b
  | .states _ => false

/-- The log ended in a report of an error of the model, and is not accepted. -/
def AEnd.isFault : AEnd σ → Bool
  | .ended b f => !b && f
  | .states _ => false

/-- The log was rejected. -/
def AEnd.isRejected : AEnd σ → Bool
  | .states [] => true
  | .ended false false => true
  | _ => false

/-- The end `o` is one the answer allows. -/
def AEnd.Has : AEnd σ → AState σ → Prop
  | .states ends, .live s => s ∈ ends
  | .ended b _, .aborted => b = true
  | .ended _ f, .fault => f = true
  | _, _ => False

theorem AEnd.isAborted_iff {res : AEnd σ} : res.isAborted = true ↔ res.Has .aborted := by
  cases res <;> simp [AEnd.isAborted, AEnd.Has]

theorem AEnd.isRejected_iff {res : AEnd σ} : res.isRejected = true ↔ ∀ o, ¬ res.Has o := by
  cases res with
  | states ends =>
    cases ends with
    | nil =>
      refine ⟨fun _ o hh => ?_, fun _ => rfl⟩
      cases o with
      | live s => exact absurd hh List.not_mem_nil
      | aborted => exact hh
      | fault => exact hh
    | cons s _ =>
      refine ⟨fun h => (by cases h), fun hn => (hn (.live s) (List.mem_cons_self ..)).elim⟩
  | ended b f =>
    cases b with
    | true => exact ⟨fun h => (by cases h), fun hn => (hn .aborted rfl).elim⟩
    | false =>
      cases f with
      | true => exact ⟨fun h => (by cases h), fun hn => (hn .fault rfl).elim⟩
      | false =>
        refine ⟨fun _ o hh => ?_, fun _ => rfl⟩
        cases o with
        | live s => exact hh
        | aborted => cases hh
        | fault => cases hh

/-- **The validator for a log of lines and abort lines**, with the frontier closed under the
gap of `C` before every entry and after the last line. `none` if a closure is not exact or a
search gave up; else how the log ends, exactly (`acheck_exact_gap`). An entry after an abort
line is a rejection. -/
def acheck (C : Closer σ G) (n : Nat) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) :
    List σ → List (ALine Lab W Ob A) → Option (AEnd σ)
  | front, [] => if C.ok front then some (.states (C.list front)) else none
  | front, .line ln :: rest =>
    if C.ok front && exhaustive n h M acts view (C.list front) [ln] then
      acheck C n h M N acts view (checkLines n h M acts view (C.list front) [ln]) rest
    else none
  | front, .abort lab r ops a :: rest =>
    if C.ok front then
      (abortOk n h M N acts (C.list front) lab r ops a).bind fun b =>
        (faultOk n h M N acts (C.list front) lab r ops a).map fun f =>
          if rest.isEmpty then .ended b f else .states []
    else none

/-- **The verdict on a log with abort lines is exact**, with hidden steps between entries. -/
theorem acheck_exact_gap :
    ∀ (entries : List (ALine Lab W Ob A)) (front : List σ) (res : AEnd σ),
      acheck C n h M N acts view front entries = some res → ∀ o',
        res.Has o' ↔
          ∃ s ∈ front, HSteps (aGap G) (AStep h M N acts view) (.live s) entries o'
  | [], front, res, hv, o' => by
    simp only [acheck] at hv
    split at hv
    · rename_i hok
      cases hv
      constructor
      · intro hh
        cases o' with
        | aborted => exact hh.elim
        | fault => exact hh.elim
        | live s' =>
          obtain ⟨s, hs, hg⟩ := C.sound hh
          exact ⟨s, hs, .done hg⟩
      · rintro ⟨s, hs, hst⟩
        cases hst with
        | done hg =>
          obtain ⟨t, rfl, hg⟩ := aGap_live hg
          exact C.exact' hok hs hg
    · cases hv
  | .line ln :: rest, front, res, hv, o' => by
    simp only [acheck] at hv
    split at hv
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      rw [acheck_exact_gap rest _ res hv o']
      constructor
      · rintro ⟨s₁, hs₁, hst⟩
        obtain ⟨t, ht, hl⟩ := checkLines_sound [ln] _ s₁ hs₁
        obtain ⟨s, hs, hg⟩ := C.sound ht
        have hw : WStep h M acts view t ln s₁ := steps_single.1 hl
        exact ⟨s, hs, .step (aGap_of hg) (astep_of_line hw) hst⟩
      · rintro ⟨s, hs, hst⟩
        cases hst with
        | step hg h₁ h₂ =>
          obtain ⟨t, rfl, hg⟩ := aGap_live hg
          obtain ⟨t', s₁, ht, rfl, hw⟩ := astep_line h₁
          cases ht
          exact ⟨s₁, (checkLines_exact [ln] _ hok.2 _).2
            ⟨_, C.exact' hok.1 hs hg, steps_single.2 hw⟩, h₂⟩
    · cases hv
  | .abort lab r ops a :: rest, front, res, hv, o' => by
    simp only [acheck] at hv
    split at hv
    · rename_i hok
      obtain ⟨b, hb, hv⟩ := Option.bind_eq_some_iff.1 hv
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hv
      have hexb := abortOk_exact hb
      have hexf := faultOk_exact hf
      constructor
      · intro hh
        split at hh
        · rename_i hc
          cases List.isEmpty_iff.1 hc
          cases o' with
          | live _ => exact hh.elim
          | aborted =>
            obtain ⟨t, ht, ha⟩ := hexb.1 hh
            obtain ⟨s, hs, hg⟩ := C.sound ht
            exact ⟨s, hs, .step (aGap_of hg) (astep_of_abort ha) (.done (s := AState.aborted) trivial)⟩
          | fault =>
            obtain ⟨t, ht, ha⟩ := hexf.1 hh
            obtain ⟨s, hs, hg⟩ := C.sound ht
            exact ⟨s, hs, .step (aGap_of hg) (astep_of_fault ha) (.done (s := AState.fault) trivial)⟩
        · cases o' with
          | live _ => exact absurd hh List.not_mem_nil
          | aborted => exact hh.elim
          | fault => exact hh.elim
      · rintro ⟨s, hs, hst⟩
        obtain ⟨hrest, -⟩ := abort_ends_gap (pre := []) hst
        subst hrest
        obtain ⟨t, hl, ha⟩ := (hsteps_abort_iff (lines := [])).1 hst
        cases hl with
        | done hg =>
          have ht := C.exact' hok hs hg
          cases o' with
          | live _ => exact ha.elim
          | aborted => exact hexb.2 ⟨t, ht, ha⟩
          | fault => exact hexf.2 ⟨t, ht, ha⟩
    · cases hv

/-- **The verdict on a log with abort lines is exact against `Steps (AStep ...)`.** -/
theorem acheck_exact {front : List σ} {entries : List (ALine Lab W Ob A)} {res : AEnd σ}
    (hv : acheck Closer.id n h M N acts view front entries = some res) (o' : AState σ) :
    res.Has o' ↔ ∃ s ∈ front, Steps (AStep h M N acts view) (.live s) entries o' := by
  rw [acheck_exact_gap entries front res hv o']
  constructor
  · rintro ⟨s, hs, hst⟩; exact ⟨s, hs, hsteps_aGap_eq.1 hst⟩
  · rintro ⟨s, hs, hst⟩; exact ⟨s, hs, hsteps_aGap_eq.2 hst⟩

/-- **A log with an entry after an abort line is rejected**, as a verdict. -/
theorem acheck_after_abort {front : List σ} {pre rest : List (ALine Lab W Ob A)} {lab : Lab}
    {r : Reason} {ops : List W} {a : Option A} {e : ALine Lab W Ob A} {res : AEnd σ}
    (hv : acheck C n h M N acts view front (pre ++ .abort lab r ops a :: e :: rest) =
      some res) : res.isRejected = true := by
  refine AEnd.isRejected_iff.2 fun o hh => ?_
  obtain ⟨s, -, hst⟩ := (acheck_exact_gap _ front res hv o).1 hh
  cases (abort_ends_gap hst).1

/-- **Only a harness failure after an operation is accepted**, as a verdict: a log is accepted
as aborted only if its abort line has reason `harness` and at least one operation, and is the
last entry. So a line with reason `notEnabled` or `workload`, and a line with no operation, is
never accepted. -/
theorem acheck_only_harness {front : List σ} {pre rest : List (ALine Lab W Ob A)} {lab : Lab}
    {r : Reason} {ops : List W} {a : Option A} {res : AEnd σ}
    (hv : acheck C n h M N acts view front (pre ++ .abort lab r ops a :: rest) = some res)
    (hab : res.isAborted = true) : r = .harness ∧ ops ≠ [] ∧ rest = [] := by
  obtain ⟨s, -, hst⟩ := (acheck_exact_gap _ front res hv _).1 (AEnd.isAborted_iff.1 hab)
  obtain ⟨hrest, -⟩ := abort_ends_gap hst
  refine ⟨?_, ?_, hrest⟩ <;>
  · clear hv hab
    generalize AState.live s = o₀ at hst
    induction pre generalizing o₀ with
    | nil =>
      cases hst with
      | step _ h₁ h₂ =>
        obtain ⟨t, -, ⟨-, ha⟩ | ⟨rfl, -⟩⟩ := astep_abort h₁
        · first | exact (aborts_only_harness ha).1 | exact (aborts_only_harness ha).2
        · subst hrest
          cases h₂ with
          | done hg => exact hg.elim
    | cons _ pre ih =>
      cases hst with
      | step _ _ h₂ => exact ih _ h₂

end Log

/-! ## Hidden steps inside the actions of an aborted log -/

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
    rcases runL_bind_iff.1 hr with ⟨r, s₁, tr₁, tr₂, rfl, hx, hf⟩ | ⟨e, s₁, he, -⟩
    · cases r with
      | none =>
        obtain ⟨rfl, he⟩ := runL_ret_iff.1 hf
        cases he
        rw [List.append_nil]
        exact hx
      | some a =>
        exfalso
        rcases runL_bind_iff.1 hf with ⟨r₂, s₂, tr₃, tr₄, -, h₃, h₄⟩ | ⟨e, s₂, he, -⟩
        · rcases runL_bind_iff.1 h₃ with ⟨u, s₃, tr₅, tr₆, -, -, h₆⟩ | ⟨e, s₃, he, -⟩
          · obtain ⟨-, he⟩ := runL_ret_iff.1 h₆
            cases he
            rcases runL_bind_iff.1 h₄ with ⟨r₃, s₄, tr₇, tr₈, -, -, h₈⟩ | ⟨e, s₄, he, -⟩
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

theorem modelErr_closer_iff {s : σ} {lab : Lab} {ops : List W} :
    ModelErr (C.handler h) M (C.acts acts) s lab ops ↔
      ModelErr (Handler.hid G h) M acts s lab ops := by
  simp only [ModelErr, Closer.acts, runL_trail_err (C.gapSound (ε := ε)),
    runL_iff_of_run (h₁ := C.handler h) (h₂ := Handler.hid G h) fun _ _ _ _ => C.run_handler]

theorem aborts_closer_iff (hG : ∀ s, G s s) {s : σ} {lab : Lab} {r : Reason} {ops : List W}
    {a : Option A} :
    Aborts (C.handler h) M N (C.acts acts) s lab r ops a ↔
      Aborts (Handler.hid G h) M N acts s lab r ops a := by
  cases r with
  | harness =>
    cases a with
    | some a => exact and_congr Iff.rfl (stopsAt_closer_iff C)
    | none =>
      refine and_congr Iff.rfl ?_
      simp only [Closer.acts, runL_trail_ok (C.isGap (ε := ε)),
        runL_iff_of_run (h₁ := C.handler h) (h₂ := Handler.hid G h) fun _ _ _ _ => C.run_handler]
      constructor
      · rintro ⟨tr, r, s', hw, t, hr, -⟩; exact ⟨tr, r, t, hw, hr⟩
      · rintro ⟨tr, r, t, hw, hr⟩; exact ⟨tr, r, t, hw, t, hr, hG t⟩
  | notEnabled => exact Iff.rfl
  | workload => exact Iff.rfl

theorem fault_closer_iff {s : σ} {lab : Lab} {r : Reason} {ops : List W} {a : Option A} :
    Fault (C.handler h) M N (C.acts acts) s lab r ops a ↔
      Fault (Handler.hid G h) M N acts s lab r ops a := by
  cases r with
  | workload => exact modelErr_closer_iff C
  | harness => exact and_congr Iff.rfl (modelErr_closer_iff C)
  | notEnabled =>
    cases a with
    | none => exact Iff.rfl
    | some a =>
      refine and_congr Iff.rfl ?_
      simp only [Blocks, Closer.acts, runL_cut_trail, C.run_handler,
        runL_iff_of_run (h₁ := C.handler h) (h₂ := Handler.hid G h) fun _ _ _ _ => C.run_handler]

/-- **The verdict on a log with abort lines is exact, with hidden steps inside actions.** The
validator runs the model with the closure before every operation and before the end of each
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
      (fun _ _ _ => (wStep_closer_iff C).1) (fun _ _ _ _ _ => (aborts_closer_iff C hG).1)
      (fun _ _ _ _ _ => (fault_closer_iff C).1)⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨s, hs, hst.mono (fun _ _ hg => hg) fun _ _ _ => AStepOf.congr
      (fun _ _ _ => (wStep_closer_iff C).2) (fun _ _ _ _ _ => (aborts_closer_iff C hG).2)
      (fun _ _ _ _ _ => (fault_closer_iff C).2)⟩

end In

/-! ## The driver theorem for aborted logs -/

section Driver

variable {σ₁ σ₂ : Type}

/-- **A run of a simulating driver that failed at an operation, after one that returned, is an
abort line the model accepts**, with reason `harness` and the name of that operation. -/
theorem aborts_harness_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {s₁ s₁' : σ₁}
    {s₂ : σ₂} (hR : R s₁ s₂) {lab : Lab} {tr : List (Event E)} {a : A} {e : ε}
    (hr : ErrL N h₁ (acts₁ lab) s₁ tr (.op a) e s₁') (htr : tr ≠ []) :
    Aborts h₂ M N acts₂ s₂ lab .harness (tr.map M.enc) (some a) := by
  obtain ⟨t, hc, -⟩ := errL_sim (F := fun _ _ => True) hh (fun _ _ _ _ _ _ _ _ => trivial) N hr
    _ s₂ (ha lab) hR
  exact ⟨fun h0 => htr (List.map_eq_nil_iff.1 h0), tr, t, rfl, hc⟩

/-- **A run of a simulating driver that ended well, after an operation, is an abort line the
model accepts** if the harness then failed before it wrote the line. -/
theorem aborts_end_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {s₁ s₁' : σ₁}
    {s₂ : σ₂} (hR : R s₁ s₂) {lab : Lab} {tr : List (Event E)} {r : α}
    (hr : RunL h₁ (acts₁ lab) s₁ tr (.ok r s₁')) (htr : tr ≠ []) :
    Aborts h₂ M N acts₂ s₂ lab .harness (tr.map M.enc) none := by
  obtain ⟨o₂, ho₂, he, -⟩ := runL_sim hh hr trivial _ s₂ (ha lab) hR
  cases o₂ with
  | err _ _ => cases he
  | ok r₂ t₂ => exact ⟨fun h0 => htr (List.map_eq_nil_iff.1 h0), tr, r₂, t₂, rfl, ho₂⟩

/-- **A run of a simulating driver that failed in a step-layer part is a failure of the
model**, with the same log: an entry with reason `workload` reports an error of the model.
Nothing is assumed about the driver's operations. -/
theorem fault_workload_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {s₁ s₁' : σ₁}
    {s₂ : σ₂} (hR : R s₁ s₂) {lab : Lab} {tr : List (Event E)} {e : ε}
    (hr : ErrL N h₁ (acts₁ lab) s₁ tr .part e s₁') (a : Option A) :
    Fault h₂ M N acts₂ s₂ lab .workload (tr.map M.enc) a := by
  obtain ⟨t, hc, -⟩ := errL_sim (F := fun _ _ => True) hh (fun _ _ _ _ _ _ _ _ => trivial) N hr
    _ s₂ (ha lab) hR
  exact ⟨tr, e, t, rfl, hc⟩

theorem gapSim_eq (R : σ₁ → σ₂ → Prop) : GapSim R Eq Eq :=
  fun _ _ s₂ hR he => ⟨s₂, rfl, he ▸ hR⟩

/-- **The driver theorem for aborted logs.** The driver wrote `lines`, with gaps `G₁` between
them, and then an abort line whose end `o` (accepted, or an error of the model) the model has
from every state related to the driver's (`aborts_harness_sim`, `aborts_end_sim`,
`fault_workload_sim`). When the validator answers, its answer has that end. The obligations are
`HSim`, on good outcomes, and `GapSim`, as for logs that do not abort; with no hidden steps,
`G₁` and `G₂` are `Eq`, the closer is `Closer.id`, and `GapSim` is `gapSim_eq`. -/
theorem acheck_end {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂) (C : Closer σ₂ G₂)
    {s₁ t₁ : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStep h₁ M acts₁ view₁) s₁ lines t₁) {lab : Lab} {r : Reason}
    {ops : List W} {a : Option A} {o : AState σ₂}
    (hab : ∀ t₂, R t₁ t₂ → AStep h₂ M N acts₂ view₂ (.live t₂) (.abort lab r ops a) o) {n : Nat}
    {res : AEnd σ₂}
    (hver : acheck C n h₂ M N acts₂ view₂ [s₂] (lines.map .line ++ [.abort lab r ops a]) =
      some res) : res.Has o := by
  obtain ⟨t₂, hst, hR'⟩ := hsteps_sim hh M ha hv hG hs s₂ hR
  exact (acheck_exact_gap _ _ res hver o).2
    ⟨s₂, List.mem_singleton_self _, hsteps_abort hst (hab t₂ hR')⟩

/-- The same with hidden steps inside the driver's actions: the validator runs the model with
the closure before every operation and before the end of each action. -/
theorem acheck_end_in {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂) (C : Closer σ₂ G₂)
    (hrefl : ∀ s, G₂ s s) {s₁ t₁ : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStepIn G₁ h₁ M acts₁ view₁) s₁ lines t₁) {lab : Lab} {r : Reason}
    {ops : List W} {a : Option A} {o : AState σ₂}
    (hab : ∀ t₂, R t₁ t₂ → AStepIn G₂ h₂ M N acts₂ view₂ (.live t₂) (.abort lab r ops a) o)
    {n : Nat} {res : AEnd σ₂}
    (hver : acheck C n (C.handler h₂) M N (C.acts acts₂) view₂ [s₂]
      (lines.map .line ++ [.abort lab r ops a]) = some res) : res.Has o := by
  obtain ⟨t₂, hst, hR'⟩ := hstepsIn_sim hh M ha hv hG hs s₂ hR
  exact (acheck_exact_in C hrefl hver o).2
    ⟨s₂, List.mem_singleton_self _, hsteps_abort hst (hab t₂ hR')⟩

/-- **A harness failure at an operation is accepted.** The driver wrote `lines` and then its
run of `lab` failed at the operation named `a`, after an operation that returned. When the
validator answers, it accepts the log as aborted. -/
theorem acheck_harness {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂) (C : Closer σ₂ G₂)
    {s₁ t₁ t₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStep h₁ M acts₁ view₁) s₁ lines t₁) {lab : Lab} {tr : List (Event E)}
    {a : A} {e : ε} (hr : ErrL N h₁ (acts₁ lab) t₁ tr (.op a) e t₁') (htr : tr ≠ []) {n : Nat}
    {res : AEnd σ₂}
    (hver : acheck C n h₂ M N acts₂ view₂ [s₂]
      (lines.map .line ++ [.abort lab .harness (tr.map M.enc) (some a)]) = some res) :
    res.isAborted = true :=
  AEnd.isAborted_iff.2 (acheck_end hh M N ha hv hG C hR hs (o := .aborted)
    (fun _ hR' => astep_of_abort (aborts_harness_sim hh M N ha hR' hr htr)) hver)

/-- **A harness failure after the last operation is accepted.** -/
theorem acheck_at_end {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂) (C : Closer σ₂ G₂)
    {s₁ t₁ t₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStep h₁ M acts₁ view₁) s₁ lines t₁) {lab : Lab} {tr : List (Event E)}
    {r : α} (hr : RunL h₁ (acts₁ lab) t₁ tr (.ok r t₁')) (htr : tr ≠ []) {n : Nat}
    {res : AEnd σ₂}
    (hver : acheck C n h₂ M N acts₂ view₂ [s₂]
      (lines.map .line ++ [.abort lab .harness (tr.map M.enc) none]) = some res) :
    res.isAborted = true :=
  AEnd.isAborted_iff.2 (acheck_end hh M N ha hv hG C hR hs (o := .aborted)
    (fun _ hR' => astep_of_abort (aborts_end_sim hh M N ha hR' hr htr)) hver)

/-- **A failure in a step-layer part is reported as an error of the model**, and never
accepted: the driver's run of `lab` failed in a step-layer part, and the log says so with
reason `workload`. -/
theorem acheck_fault {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂) (C : Closer σ₂ G₂)
    {s₁ t₁ t₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStep h₁ M acts₁ view₁) s₁ lines t₁) {lab : Lab} {tr : List (Event E)}
    {e : ε} (hr : ErrL N h₁ (acts₁ lab) t₁ tr .part e t₁') {n : Nat} {res : AEnd σ₂}
    (hver : acheck C n h₂ M N acts₂ view₂ [s₂]
      (lines.map .line ++ [.abort lab .workload (tr.map M.enc) none]) = some res) :
    res.isFault = true := by
  have hf : res.Has .fault := acheck_end hh M N ha hv hG C hR hs (o := .fault)
    (fun _ hR' => astep_of_fault (fault_workload_sim hh M N ha hR' hr none)) hver
  have hna : ¬ res.Has .aborted := fun hab =>
    absurd (acheck_only_harness (pre := lines.map .line) hver (AEnd.isAborted_iff.2 hab)).1
      (by decide)
  cases res with
  | states _ => exact hf.elim
  | ended b f =>
    cases b with
    | true => exact (hna rfl).elim
    | false => exact hf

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
  obtain ⟨n₁, hn₁⟩ := checkLines_complete M hl hla hst
  obtain ⟨t₂', hc, -⟩ := errL_sim (F := fun _ _ => True) hh (fun _ _ _ _ _ _ _ _ => trivial) N
    hr _ t₂ (ha lab) hR'
  obtain ⟨n₂, hn₂⟩ := lineEnds_complete M hl (listed_stopP (N.is a) (hla lab))
    (acc := fun _ => true) (runL_stopP (u := ()).2 hc) rfl
  exact ⟨max n₁ n₂, t₂,
    checkLines_mono (Nat.le_max_left n₁ n₂) lines _ _ (fun _ h => h) _
      (hn₁ [s₂] (List.mem_singleton_self _)),
    hR', t₂', lineEnds_mono (Nat.le_max_right n₁ n₂) hn₂⟩

/-- **The model's failure is found with enough fuel**, for listed model handlers and actions:
when the driver's run failed in a step-layer part, the validator lists an end state of the
lines from which it finds the model's failing run with the same operations. -/
theorem adriver_fault_found {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) (N : OpName E A) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l))
    {s₁ t₁ t₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : Steps (WStep h₁ M acts₁ view₁) s₁ lines t₁) {lab : Lab} {tr : List (Event E)}
    {e : ε} (hr : ErrL N h₁ (acts₁ lab) t₁ tr .part e t₁') :
    ∃ n, ∃ t₂ ∈ checkLines n h₂ M acts₂ view₂ [s₂] lines, R t₁ t₂ ∧
      errFound n h₂ M (acts₂ lab) t₂ (tr.map M.enc) = true := by
  obtain ⟨t₂, hst, hR'⟩ := steps_sim hh M ha hv hs s₂ hR
  obtain ⟨n₁, hn₁⟩ := checkLines_complete M hl hla hst
  obtain ⟨t₂', hc, -⟩ := errL_sim (F := fun _ _ => True) hh (fun _ _ _ _ _ _ _ _ => trivial) N
    hr _ t₂ (ha lab) hR'
  obtain ⟨n₂, hn₂⟩ := errFound_complete M hl (hla lab) hc
  exact ⟨max n₁ n₂, t₂,
    checkLines_mono (Nat.le_max_left n₁ n₂) lines _ _ (fun _ h => h) _
      (hn₁ [s₂] (List.mem_singleton_self _)),
    hR', errFound_mono (Nat.le_max_right n₁ n₂) hn₂⟩

end Driver

end Prog

end Composed
