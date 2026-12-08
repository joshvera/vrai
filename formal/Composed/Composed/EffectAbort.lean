import Composed.EffectHidden

/-!
# Abort lines

A `Line` is an action that ran to a good end. An action that started and did not complete fits
no line. An **abort line** records it: the action, the operations that returned before it
stopped, and a reason. It is the last entry of a log.

* The reasons (`Reason`). `harness`: the harness failed at an operation, or after the last one
  and before the line was written. `workload`: the action itself failed, in the model's error
  type `ε`, after at least one operation. `notEnabled`: an operation after the first could not
  happen; this is never an accepted line (see below).
* `cutP x` is the interruptible action: `x`, which may stop before any operation and return
  `none`, or run to its end and return `some a`. Its good runs are the runs of `x` a harness
  can cut. `runL_cut_some`: every run of `x` is a run of `cutP x` that is not cut.
* `Aborts`: what an abort line means. `harness`: some good run of `cutP (acts lab)` performs
  exactly the logged operations, so the operations are a prefix the model allows, up to an
  operation or to the action's end. `workload`: some run of the action under the model's own
  handler performs them, at least one, and fails. `notEnabled`: nothing. `NotEnabled` on an
  action's first operation writes no line and the log goes on; after an operation it is an
  error, of the driver (the contract allows it on the first operation only) or of the model
  (which then blocks after an operation: the commit rule), and the validator rejects the line.
  Nothing is claimed about the state after an abort.
* `AStep` reads a log of lines and abort lines over `Option σ`, where `none` is "state unknown".
  `abort_ends`: no entry is accepted after an abort line.
* `acheck` is the validator for a log of entries, with a `Closer` for hidden steps between
  entries (`Closer.id` for none). `acheck_exact`: when it answers, its answer is exact against
  `Steps (AStep ...)`, so a log with an entry after an abort line is rejected by a verdict
  (`acheck_after_abort`). `acheck_exact_gap` is the same with hidden steps.
* `runL_err_sim`: a failed run of a simulating driver is, in the model, a run cut at an
  operation or a failure of the model with the same error, with the same log. `aborts_harness_sim`,
  `aborts_workload_sim`, `acheck_accepts`, `adriver_accepted`: **the driver theorem for aborted
  logs**. The obligation is `HSim`, on good outcomes, as for logs that do not abort.
* `abort_related`: when a failed operation of the driver leaves its state related to the
  model's state before the operation, the two states at the abort are related. Resuming the log
  from there would keep the driver theorem, but the model's state is then one in the middle of
  an action, which the model checker does not explore (`steps_reach` fails), so the log format
  does not resume.
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α : Type}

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

/-- **The interruptible action.** `cutP x` runs `x`, and before each operation may stop instead
and return `none`; if it is never stopped it returns `some` of `x`'s result. A harness failure
at an operation is a run that stops there: the operation's own effect, if any, is not claimed. -/
def cutP : {α : Type} → Prog E σ ε α → Prog E σ ε (Option α)
  | _, .act x => .bind (.act x) fun a => .act (Act.pure (some a))
  | _, .op c => .bind (.act (Act.pick (.list [true, false]))) (cutOp c)
  | _, .bind x f => .bind (cutP x) (cutK fun a => cutP (f a))
  | _, .loop k a => .loop (fun a => .bind (cutP (k a)) cutL) a

/-- An outcome, with its result marked as not cut. -/
def _root_.Composed.Out.uncut : Out σ ε α → Out σ ε (Option α)
  | .ok a s => .ok (some a) s
  | .err e s => .err e s

section Cut

variable {h : Handler E σ ε}

theorem runL_act_iff {α : Type} {x : Act σ ε α} {s : σ} {tr : List (Event E)} {o : Out σ ε α} :
    RunL h (.act x) s tr o ↔ tr = [] ∧ x.Run s o := by
  constructor
  · intro hr
    cases hr with
    | act hx => exact ⟨rfl, hx⟩
  · rintro ⟨rfl, hx⟩
    exact .act hx

theorem runL_ret {α : Type} {a : α} {s : σ} : RunL h (.act (Act.pure a)) s [] (.ok a s) :=
  .act (Act.run_pure.2 rfl)

theorem runL_ret_iff {α : Type} {a : α} {s : σ} {tr : List (Event E)} {o : Out σ ε α} :
    RunL h (.act (Act.pure a)) s tr o ↔ tr = [] ∧ o = .ok a s := by
  rw [runL_act_iff, Act.run_pure]

theorem runL_bind_iff {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s : σ}
    {tr : List (Event E)} {o : Out σ ε β} :
    RunL h (.bind x f) s tr o ↔
      (∃ a s' tr₁ tr₂, tr = tr₁ ++ tr₂ ∧ RunL h x s tr₁ (.ok a s') ∧ RunL h (f a) s' tr₂ o) ∨
      (∃ e s', o = .err e s' ∧ RunL h x s tr (.err e s')) := by
  constructor
  · intro hr
    cases hr with
    | bindOk hx hf => exact Or.inl ⟨_, _, _, _, rfl, hx, hf⟩
    | bindErr hx => exact Or.inr ⟨_, _, rfl, hx⟩
  · rintro (⟨a, s', tr₁, tr₂, rfl, hx, hf⟩ | ⟨e, s', rfl, hx⟩)
    · exact .bindOk hx hf
    · exact .bindErr hx

/-- A run that ends well, then a return. -/
theorem runL_then_ret {α β : Type} {x : Prog E σ ε α} {f : α → Prog E σ ε β} {s s' : σ}
    {tr : List (Event E)} {a : α} {b : β} (hx : RunL h x s tr (.ok a s'))
    (hf : f a = .act (Act.pure b)) : RunL h (.bind x f) s tr (.ok b s') := by
  have := RunL.bindOk (f := f) hx (hf ▸ runL_ret (h := h))
  rwa [List.append_nil] at this

/-- The interruptible action can stop before an operation. -/
theorem runL_cut_op {β : Type} (c : E β) (s : σ) :
    RunL h (cutP (.op c)) s [] (.ok none s) :=
  .bindOk (tr₁ := []) (.act (Act.run_pick.2 ⟨false, by simp [Dom.Mem], rfl⟩)) runL_ret

/-- A loop of the interruptible action is its unfolding. -/
theorem runL_cut_loop {α β : Type} {k : α → Prog E σ ε (α ⊕ β)} {a : α} {s : σ}
    {tr : List (Event E)} {o : Out σ ε (Option β)}
    (hr : RunL h (cutP (.bind (k a) (again k))) s tr o) : RunL h (cutP (.loop k a)) s tr o := by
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
    {o : Out σ ε α} (hr : RunL h x s tr o) : RunL h (cutP x) s tr o.uncut := by
  induction hr with
  | @act _ _ _ o hx =>
    cases o with
    | ok a s' => exact .bindOk (tr₁ := []) (.act hx) runL_ret
    | err e s' => exact .bindErr (.act hx)
  | @op _ c s o hc =>
    refine .bindOk (tr₁ := []) (a := true)
      (.act (Act.run_pick.2 ⟨true, by simp [Dom.Mem], rfl⟩)) ?_
    cases o with
    | ok b s' => exact runL_then_ret (.op hc) rfl
    | err e s' => exact .bindErr (.op hc)
  | bindOk _ _ ih₁ ih₂ => exact .bindOk ih₁ ih₂
  | bindErr _ ih => exact .bindErr ih
  | loop _ ih => exact runL_cut_loop ih

end Cut

/-! ## Simulation of cut and failed runs -/

section Sim

variable {σ₁ σ₂ : Type}

theorem psim_ret {R : σ₁ → σ₂ → Prop} {β : Type} (b : β) :
    PSim (E := E) (ε := ε) R (.act (Act.pure b)) (.act (Act.pure b)) := by
  refine PSim.act fun s₁ s₂ o₁ hR ho => ?_
  rw [Act.run_pure] at ho; subst ho
  exact ⟨.ok b s₂, Act.run_pure.2 rfl, rfl, hR⟩

theorem psim_again {R : σ₁ → σ₂ → Prop} {β : Type} {k₁ : α → Prog E σ₁ ε (α ⊕ β)}
    {k₂ : α → Prog E σ₂ ε (α ⊕ β)} (hk : ∀ a, PSim R (k₁ a) (k₂ a)) (r : α ⊕ β) :
    PSim R (again k₁ r) (again k₂ r) := by
  cases r with
  | inl a => exact PSim.loop hk a
  | inr b => exact psim_ret b

/-- Interruptible actions simulate when the actions do. -/
theorem psim_cut {R : σ₁ → σ₂ → Prop} {α : Type} {x₁ : Prog E σ₁ ε α} {x₂ : Prog E σ₂ ε α}
    (hs : PSim R x₁ x₂) : PSim R (cutP x₁) (cutP x₂) := by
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

/-- **A failed run of a simulating driver, in the model.** If the run failed at an operation of
the driver, the model has a run with the same log that is cut at that operation; if it failed in
the workload, the model's run fails there with the same error. The driver's failed operation
needs no counterpart in the model. `F` says what a failed operation of the driver keeps of the
relation to the model's state before the operation (`hf`; nothing, in general). -/
theorem runL_err_sim {R F : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂)
    (hf : ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') → F s₁' s₂)
    {α : Type} {x₁ : Prog E σ₁ ε α} {s₁ : σ₁} {tr : List (Event E)} {o₁ : Out σ₁ ε α}
    (hr : RunL h₁ x₁ s₁ tr o₁) :
    ¬ o₁.IsOk → ∀ (x₂ : Prog E σ₂ ε α) (s₂ : σ₂), PSim R x₁ x₂ → R s₁ s₂ →
      (∃ t₂, RunL h₂ (cutP x₂) s₂ tr (.ok none t₂) ∧ F o₁.state t₂) ∨
      (∃ e t₂, o₁.toExcept = .error e ∧ RunL h₂ x₂ s₂ tr (.err e t₂) ∧ R o₁.state t₂) := by
  induction hr with
  | @act _ _ _ o hx =>
    intro hno x₂ s₂ hs hR
    cases hs with
    | act h =>
      obtain ⟨o₂, ho₂, he, hR'⟩ := h _ _ _ hR hx
      cases o with
      | ok _ _ => exact (hno trivial).elim
      | err e s' =>
        cases o₂ with
        | ok _ _ => cases he
        | err e₂ t₂ =>
          cases he
          exact Or.inr ⟨e, t₂, rfl, .act ho₂, hR'⟩
  | @op _ c s o hc =>
    intro hno x₂ s₂ hs hR
    cases hs
    cases o with
    | ok _ _ => exact (hno trivial).elim
    | err e s' => exact Or.inl ⟨s₂, runL_cut_op c s₂, hf _ c _ _ _ _ hR hc⟩
  | bindOk hx _ _ ih₂ =>
    intro hno x₂ s₂ hs hR
    cases hs with
    | bind hx' hf' =>
      obtain ⟨o₂, ho₂, he, hR'⟩ := runL_sim hh hx trivial _ _ hx' hR
      cases o₂ with
      | err _ _ => cases he
      | ok a₂ t₂ =>
        cases he
        rcases ih₂ hno _ _ (hf' _) hR' with ⟨t, hc, hF⟩ | ⟨e, t, he, hc, hR''⟩
        · exact Or.inl ⟨t, .bindOk (runL_cut_some ho₂) hc, hF⟩
        · exact Or.inr ⟨e, t, he, .bindOk ho₂ hc, hR''⟩
  | bindErr _ ih =>
    intro hno x₂ s₂ hs hR
    cases hs with
    | bind hx' hf' =>
      rcases ih (fun h => h) _ _ hx' hR with ⟨t, hc, hF⟩ | ⟨e, t, he, hc, hR''⟩
      · exact Or.inl ⟨t, runL_then_ret hc rfl, hF⟩
      · cases he
        exact Or.inr ⟨_, t, rfl, .bindErr hc, hR''⟩
  | loop _ ih =>
    intro hno x₂ s₂ hs hR
    cases hs with
    | loop hk =>
      rcases ih hno _ _ (PSim.bind (hk _) (psim_again hk)) hR with
        ⟨t, hc, hF⟩ | ⟨e, t, he, hc, hR''⟩
      · exact Or.inl ⟨t, runL_cut_loop hc, hF⟩
      · exact Or.inr ⟨e, t, he, .loop hc, hR''⟩

/-- **Resumption, and its condition.** If a failed operation of the driver leaves its state
related to the model's state before the operation (the failure is atomic up to `R`), the
driver's state at the failure is related to the model's state at the cut, or at the model's own
failure. -/
theorem abort_related {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂)
    (hf : ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → (h₁ β c).Run s₁ (.err e s₁') → R s₁' s₂)
    {x₁ : Prog E σ₁ ε α} {x₂ : Prog E σ₂ ε α} (hx : PSim R x₁ x₂) {s₁ s₁' : σ₁} {s₂ : σ₂}
    (hR : R s₁ s₂) {tr : List (Event E)} {e : ε} (hr : RunL h₁ x₁ s₁ tr (.err e s₁')) :
    ∃ t₂, R s₁' t₂ ∧
      (RunL h₂ (cutP x₂) s₂ tr (.ok none t₂) ∨ RunL h₂ x₂ s₂ tr (.err e t₂)) := by
  rcases runL_err_sim hh hf hr (fun h => h) x₂ s₂ hx hR with ⟨t, hc, hF⟩ | ⟨e', t, he, hc, hR'⟩
  · exact ⟨t, hF, Or.inl hc⟩
  · cases he
    exact ⟨t, hR', Or.inr hc⟩

end Sim

/-! ## What an abort line means -/

variable {W : Type} [DecidableEq W] {Lab Ob : Type} [DecidableEq Ob]

/-- Why an action that started did not complete. -/
inductive Reason where
  /-- The harness failed at an operation, or after the last one and before the line was
  written. -/
  | harness
  /-- An operation after the first could not happen. Never an accepted line. -/
  | notEnabled
  /-- The action failed in the model's error type, after at least one operation. -/
  | workload
  deriving DecidableEq

/-- **The meaning of an abort line**: action `lab` ran from `s` and performed operations whose
encoding is `ops`, and then: the harness stopped it at an operation or at its end (`harness`);
or it failed, in the model, having performed at least one operation (`workload`). A line with
reason `notEnabled` has no meaning: with no operation the action did not happen and no line is
written, and after an operation it is an error of the driver or of the model. -/
def Aborts (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α) (s : σ)
    (lab : Lab) : Reason → List W → Prop
  | .harness, ops => ∃ tr r s', ops = tr.map M.enc ∧ RunL h (cutP (acts lab)) s tr (.ok r s')
  | .workload, ops =>
    ops ≠ [] ∧ ∃ tr e s', ops = tr.map M.enc ∧ RunL h (acts lab) s tr (.err e s')
  | .notEnabled, _ => False

/-- A log entry: a line, or an abort line (the action, why it stopped, and the operations it
performed before; no observation, since the state after is not known). -/
inductive ALine (Lab W Ob : Type) where
  | line (ln : Line Lab W Ob)
  | abort (lab : Lab) (reason : Reason) (ops : List W)

/-- One log entry, over a state that is known (`some`) or not (`none`). A line steps between
known states; an abort line leaves the state unknown; nothing steps from an unknown state. -/
def AStep (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α)
    (view : σ → Ob) : Option σ → ALine Lab W Ob → Option σ → Prop
  | some s, .line ln, some s' => WStep h M acts view s ln s'
  | some s, .abort lab r ops, none => Aborts h M acts s lab r ops
  | _, _, _ => False

/-- A gap between entries: between known states it is `G`, and the unknown state stays
unknown. -/
def optGap (G : σ → σ → Prop) : Option σ → Option σ → Prop
  | some s, some t => G s t
  | none, none => True
  | _, _ => False

section Ends

variable {h : Handler E σ ε} {M : Matcher E W} {acts : Lab → Prog E σ ε α} {view : σ → Ob}
  {G : σ → σ → Prop}

/-- An abort line with reason `workload` has at least one operation. -/
theorem workload_needs_op {s : σ} {lab : Lab} : ¬ Aborts h M acts s lab .workload [] :=
  fun ha => ha.1 rfl

/-- **`notEnabled` is never an accepted abort line**, with or without operations. -/
theorem notEnabled_rejected {o o' : Option σ} {lab : Lab} {ops : List W} :
    ¬ AStep h M acts view o (.abort lab .notEnabled ops) o' := by
  intro hs
  cases o <;> cases o' <;> exact hs

/-- A harness failure after the last operation is an abort line: a run of the action to its end
is one the harness can stop there. -/
theorem aborts_at_end {s s' : σ} {lab : Lab} {tr : List (Event E)} {a : α}
    (hr : RunL h (acts lab) s tr (.ok a s')) : Aborts h M acts s lab .harness (tr.map M.enc) :=
  ⟨tr, some a, s', rfl, runL_cut_some hr⟩

theorem not_astep_none {ln : ALine Lab W Ob} {o : Option σ} :
    ¬ AStep h M acts view none ln o := by
  intro hs
  cases ln <;> cases o <;> exact hs

theorem astep_line {o o' : Option σ} {ln : Line Lab W Ob}
    (hs : AStep h M acts view o (.line ln) o') :
    ∃ s s', o = some s ∧ o' = some s' ∧ WStep h M acts view s ln s' := by
  cases o with
  | none => exact (not_astep_none hs).elim
  | some s =>
    cases o' with
    | none => exact hs.elim
    | some s' => exact ⟨s, s', rfl, rfl, hs⟩

theorem astep_abort {o o' : Option σ} {lab : Lab} {r : Reason} {ops : List W}
    (hs : AStep h M acts view o (.abort lab r ops) o') :
    o' = none ∧ ∃ s, o = some s ∧ Aborts h M acts s lab r ops := by
  cases o with
  | none => exact (not_astep_none hs).elim
  | some s =>
    cases o' with
    | none => exact ⟨rfl, s, rfl, hs⟩
    | some _ => exact hs.elim

theorem optGap_some {s : σ} {o : Option σ} (hg : optGap G (some s) o) :
    ∃ t, o = some t ∧ G s t := by
  cases o with
  | none => exact hg.elim
  | some t => exact ⟨t, rfl, hg⟩

theorem optGap_none {o : Option σ} (hg : optGap G none o) : o = none := by
  cases o with
  | none => rfl
  | some _ => exact hg.elim

theorem optGap_eq {o o' : Option σ} : optGap Eq o o' ↔ o = o' := by
  cases o <;> cases o' <;> simp [optGap]

/-- With no gap, a behaviour of entries with gaps is a behaviour of entries. -/
theorem hsteps_optGap_eq {o o' : Option σ} {entries : List (ALine Lab W Ob)} :
    HSteps (optGap Eq) (AStep h M acts view) o entries o' ↔
      Steps (AStep h M acts view) o entries o' :=
  ⟨fun hs => hsteps_eq.1 (hs.mono (fun _ _ => optGap_eq.1) fun _ _ _ h => h),
   fun hs => (hsteps_eq.2 hs).mono (fun _ _ => optGap_eq.2) fun _ _ _ h => h⟩

/-- **The log ends at an abort line**, with hidden steps between entries or without: whatever
comes before it, nothing is accepted after it. -/
theorem abort_ends_gap {o o' : Option σ} {pre rest : List (ALine Lab W Ob)} {lab : Lab}
    {r : Reason} {ops : List W}
    (hs : HSteps (optGap G) (AStep h M acts view) o (pre ++ .abort lab r ops :: rest) o') :
    rest = [] ∧ o' = none := by
  induction pre generalizing o with
  | cons ln pre ih =>
    cases hs with
    | step _ _ h₂ => exact ih h₂
  | nil =>
    cases hs with
    | step _ h₁ h₂ =>
      obtain ⟨rfl, -⟩ := astep_abort h₁
      cases h₂ with
      | done hg => exact ⟨rfl, optGap_none hg⟩
      | step hg h₃ _ =>
        cases optGap_none hg
        exact (not_astep_none h₃).elim

theorem abort_ends {o o' : Option σ} {pre rest : List (ALine Lab W Ob)} {lab : Lab}
    {r : Reason} {ops : List W}
    (hs : Steps (AStep h M acts view) o (pre ++ .abort lab r ops :: rest) o') :
    rest = [] ∧ o' = none :=
  abort_ends_gap (hsteps_optGap_eq.2 hs)

/-- A log of lines only is a logged behaviour, as before. -/
theorem asteps_lines {s : σ} {lines : List (Line Lab W Ob)} {o' : Option σ} :
    Steps (AStep h M acts view) (some s) (lines.map .line) o' ↔
      ∃ s', o' = some s' ∧ Steps (WStep h M acts view) s lines s' := by
  induction lines generalizing s with
  | nil =>
    constructor
    · intro hs; cases hs; exact ⟨s, rfl, Steps.refl _⟩
    · rintro ⟨s', rfl, hs⟩; cases hs; exact Steps.refl _
  | cons ln lines ih =>
    constructor
    · intro hs
      cases hs with
      | @step _ o₁ _ _ _ h₁ h₂ =>
        cases o₁ with
        | none => exact h₁.elim
        | some s₁ =>
          obtain ⟨s', rfl, hst⟩ := ih.1 h₂
          exact ⟨s', rfl, Steps.step h₁ hst⟩
    · rintro ⟨s', rfl, hs⟩
      cases hs with
      | step h₁ h₂ => exact Steps.step (s₁ := some _) h₁ (ih.2 ⟨s', rfl, h₂⟩)

/-- Lines with gaps, then an abort line from the state they end in. -/
theorem hsteps_abort {s t : σ} {lines : List (Line Lab W Ob)} {lab : Lab} {r : Reason}
    {ops : List W} (hs : HSteps G (WStep h M acts view) s lines t)
    (ha : Aborts h M acts t lab r ops) :
    HSteps (optGap G) (AStep h M acts view) (some s)
      (lines.map .line ++ [.abort lab r ops]) none := by
  induction hs with
  | done hg => exact .step (t := some _) (s₁ := none) hg ha (.done trivial)
  | step h₀ h₁ _ ih => exact .step (t := some _) (s₁ := some _) h₀ h₁ (ih ha)

/-- **A log that ends in an abort line** is its lines, then the abort from where they end. -/
theorem asteps_iff {s : σ} {lines : List (Line Lab W Ob)} {lab : Lab} {r : Reason}
    {ops : List W} {o' : Option σ} :
    Steps (AStep h M acts view) (some s) (lines.map .line ++ [.abort lab r ops]) o' ↔
      o' = none ∧ ∃ t, Steps (WStep h M acts view) s lines t ∧ Aborts h M acts t lab r ops := by
  constructor
  · intro hs
    obtain ⟨-, rfl⟩ := abort_ends hs
    refine ⟨rfl, ?_⟩
    induction lines generalizing s with
    | nil =>
      cases hs with
      | step h₁ _ =>
        obtain ⟨-, t, ht, ha⟩ := astep_abort h₁
        cases ht
        exact ⟨s, Steps.refl _, ha⟩
    | cons ln lines ih =>
      cases hs with
      | step h₁ h₂ =>
        obtain ⟨t, s₁, ht, rfl, hw⟩ := astep_line h₁
        cases ht
        obtain ⟨t, hst, ha⟩ := ih h₂
        exact ⟨t, Steps.step hw hst, ha⟩
  · rintro ⟨rfl, t, hs, ha⟩
    exact hsteps_optGap_eq.1
      ((hsteps_abort (hsteps_eq.2 hs) ha).mono (fun _ _ => optGap_eq.2 ∘ optGap_eq.1)
        fun _ _ _ h => h)

end Ends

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
theorem listed_cut : ∀ {α : Type} (x : Prog E σ ε α), Listed x → Listed (cutP x)
  | _, .act _, hl => ⟨hl, fun _ => listed_ret _⟩
  | _, .op _, _ => ⟨Act.listed_pick, fun go => by
      cases go
      · exact listed_ret _
      · exact ⟨trivial, fun _ => listed_ret _⟩⟩
  | _, .bind x f, hl => And.intro (listed_cut x hl.1) fun r => by
      cases r with
      | none => exact listed_ret _
      | some a => exact listed_cut (f a) (hl.2 a)
  | _, .loop k _, hl => fun a => And.intro (listed_cut (k a) (hl a)) fun r => by
      cases r with
      | none => exact listed_ret _
      | some r => cases r <;> exact listed_ret _

/-! ## Checking a log of lines and abort lines -/

section Log

variable {G : σ → σ → Prop} {C : Closer σ G} {n : Nat} {h : Handler E σ ε} {M : Matcher E W}
  {acts : Lab → Prog E σ ε α} {view : σ → Ob}

/-- Whether an abort line is accepted from some state of `front`: `none` if a search gave up,
else the answer, exactly (`abortOk_exact`). -/
def abortOk (n : Nat) (h : Handler E σ ε) (M : Matcher E W) (acts : Lab → Prog E σ ε α)
    (front : List σ) (lab : Lab) : Reason → List W → Option Bool
  | .notEnabled, _ => some false
  | .harness, ops =>
    if front.all fun s => !gaveUp n h M (cutP (acts lab)) s ops then
      some (front.any fun s =>
        !(lineEnds n h M (cutP (acts lab)) (fun _ => true) s ops).isEmpty)
    else none
  | .workload, ops =>
    if ops.isEmpty then some false
    else if front.all fun s => !gaveUp n h M (acts lab) s ops then
      some (front.any fun s => errFound n h M (acts lab) s ops)
    else none

theorem abortOk_exact {front : List σ} {lab : Lab} {r : Reason} {ops : List W} {b : Bool}
    (hv : abortOk n h M acts front lab r ops = some b) :
    b = true ↔ ∃ s ∈ front, Aborts h M acts s lab r ops := by
  cases r with
  | notEnabled =>
    cases hv
    simp [Aborts]
  | harness =>
    simp only [abortOk] at hv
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
  | workload =>
    simp only [abortOk] at hv
    split at hv
    · rename_i he
      cases hv
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro s _ ha
      exact ha.1 (List.isEmpty_iff.1 he)
    · rename_i he
      split at hv
      · rename_i hg
        cases hv
        simp only [List.all_eq_true, Bool.not_eq_true'] at hg
        rw [List.any_eq_true]
        constructor
        · rintro ⟨s, hs, hf⟩
          exact ⟨s, hs, fun h0 => he (List.isEmpty_iff.2 h0), errFound_sound hf⟩
        · rintro ⟨s, hs, -, ha⟩
          exact ⟨s, hs, (errFound_exact (hg s hs)).2 ha⟩
      · cases hv

/-- How a checked log ends: in one of the listed states, or in an abort. `states []` is a
rejection. -/
inductive AEnd (σ : Type) where
  | states (ends : List σ)
  | aborted
  deriving DecidableEq

/-- The log ended in an accepted abort line. -/
def AEnd.isAborted : AEnd σ → Bool
  | .aborted => true
  | .states _ => false

/-- The log was rejected. -/
def AEnd.isRejected : AEnd σ → Bool
  | .states [] => true
  | _ => false

/-- The end `o` (a known state, or `none` after an abort) is one the answer allows. -/
def AEnd.Has : AEnd σ → Option σ → Prop
  | .states ends, some s => s ∈ ends
  | .aborted, none => True
  | _, _ => False

theorem AEnd.eq_rejected {res : AEnd σ} (hn : ∀ o, ¬ res.Has o) : res = .states [] := by
  cases res with
  | aborted => exact (hn none trivial).elim
  | states ends =>
    cases ends with
    | nil => rfl
    | cons s _ => exact (hn (some s) (List.mem_cons_self ..)).elim

theorem AEnd.eq_aborted {res : AEnd σ} (hn : res.Has none) : res = .aborted := by
  cases res with
  | aborted => rfl
  | states _ => exact hn.elim

/-- **The validator for a log of lines and abort lines**, with the frontier closed under the
gap of `C` before every entry and after the last line. `none` if a closure is not exact or a
search gave up; else how the log ends, exactly (`acheck_exact_gap`). An entry after an abort
line is a rejection. -/
def acheck (C : Closer σ G) (n : Nat) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) :
    List σ → List (ALine Lab W Ob) → Option (AEnd σ)
  | front, [] => if C.ok front then some (.states (C.list front)) else none
  | front, .line ln :: rest =>
    if C.ok front && exhaustive n h M acts view (C.list front) [ln] then
      acheck C n h M acts view (checkLines n h M acts view (C.list front) [ln]) rest
    else none
  | front, .abort lab r ops :: rest =>
    if C.ok front then
      (abortOk n h M acts (C.list front) lab r ops).map fun b =>
        if b && rest.isEmpty then .aborted else .states []
    else none

/-- **The verdict on a log with abort lines is exact**, with hidden steps between entries. -/
theorem acheck_exact_gap :
    ∀ (entries : List (ALine Lab W Ob)) (front : List σ) (res : AEnd σ),
      acheck C n h M acts view front entries = some res → ∀ o',
        res.Has o' ↔
          ∃ s ∈ front, HSteps (optGap G) (AStep h M acts view) (some s) entries o'
  | [], front, res, hv, o' => by
    simp only [acheck] at hv
    split at hv
    · rename_i hok
      cases hv
      constructor
      · intro hh
        cases o' with
        | none => exact hh.elim
        | some s' =>
          obtain ⟨s, hs, hg⟩ := C.sound hh
          exact ⟨s, hs, .done hg⟩
      · rintro ⟨s, hs, hst⟩
        cases hst with
        | done hg =>
          obtain ⟨t, rfl, hg⟩ := optGap_some hg
          exact C.exact hok hs hg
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
        exact ⟨s, hs, .step (t := some t) (s₁ := some s₁) hg hw hst⟩
      · rintro ⟨s, hs, hst⟩
        cases hst with
        | step hg h₁ h₂ =>
          obtain ⟨t, rfl, hg⟩ := optGap_some hg
          obtain ⟨t', s₁, ht, rfl, hw⟩ := astep_line h₁
          cases ht
          exact ⟨s₁, (checkLines_exact [ln] _ hok.2 _).2
            ⟨_, C.exact hok.1 hs hg, steps_single.2 hw⟩, h₂⟩
    · cases hv
  | .abort lab r ops :: rest, front, res, hv, o' => by
    simp only [acheck] at hv
    split at hv
    · rename_i hok
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hv
      have hex := abortOk_exact hb
      constructor
      · intro hh
        split at hh
        · rename_i hc
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
          obtain ⟨hbt, rfl⟩ := hc
          cases o' with
          | some _ => exact hh.elim
          | none =>
            obtain ⟨t, ht, ha⟩ := hex.1 hbt
            obtain ⟨s, hs, hg⟩ := C.sound ht
            exact ⟨s, hs, .step (t := some t) (s₁ := none) hg ha (.done trivial)⟩
        · cases o' with
          | none => exact hh.elim
          | some _ => exact absurd hh List.not_mem_nil
      · rintro ⟨s, hs, hst⟩
        obtain ⟨hrest, rfl⟩ := abort_ends_gap (pre := []) hst
        cases hst with
        | step hg h₁ _ =>
          obtain ⟨t, rfl, hg⟩ := optGap_some hg
          obtain ⟨-, t', ht, ha⟩ := astep_abort h₁
          cases ht
          have hbt : b = true := hex.2 ⟨_, C.exact hok hs hg, ha⟩
          simp [hbt, hrest, AEnd.Has]
    · cases hv

/-- **The verdict on a log with abort lines is exact against `Steps (AStep ...)`.** -/
theorem acheck_exact {front : List σ} {entries : List (ALine Lab W Ob)} {res : AEnd σ}
    (hv : acheck Closer.id n h M acts view front entries = some res) (o' : Option σ) :
    res.Has o' ↔ ∃ s ∈ front, Steps (AStep h M acts view) (some s) entries o' := by
  rw [acheck_exact_gap entries front res hv o']
  constructor
  · rintro ⟨s, hs, hst⟩; exact ⟨s, hs, hsteps_optGap_eq.1 hst⟩
  · rintro ⟨s, hs, hst⟩; exact ⟨s, hs, hsteps_optGap_eq.2 hst⟩

/-- **A log with an entry after an abort line is rejected**, as a verdict. -/
theorem acheck_after_abort {front : List σ} {pre rest : List (ALine Lab W Ob)} {lab : Lab}
    {r : Reason} {ops : List W} {e : ALine Lab W Ob} {res : AEnd σ}
    (hv : acheck C n h M acts view front (pre ++ .abort lab r ops :: e :: rest) = some res) :
    res = .states [] := by
  refine AEnd.eq_rejected fun o hh => ?_
  obtain ⟨s, -, hst⟩ := (acheck_exact_gap _ front res hv o).1 hh
  cases (abort_ends_gap hst).1

/-- **A line with reason `notEnabled` is rejected**, as a verdict, wherever it stands. -/
theorem acheck_notEnabled {front : List σ} {pre rest : List (ALine Lab W Ob)} {lab : Lab}
    {ops : List W} {res : AEnd σ}
    (hv : acheck C n h M acts view front (pre ++ .abort lab .notEnabled ops :: rest) =
      some res) : res = .states [] := by
  refine AEnd.eq_rejected fun o hh => ?_
  obtain ⟨s, -, hst⟩ := (acheck_exact_gap _ front res hv o).1 hh
  clear hv hh
  generalize some s = o₀ at hst
  induction pre generalizing o₀ with
  | nil =>
    cases hst with
    | step _ h₁ _ => exact notEnabled_rejected h₁
  | cons _ pre ih =>
    cases hst with
    | step _ _ h₂ => exact ih _ h₂

end Log

/-! ## The driver theorem for aborted logs -/

section Driver

variable {σ₁ σ₂ : Type}

/-- **A run of a simulating driver that its harness stopped** (at an operation, or after the
last one) **is an abort line the model accepts**, with reason `harness`. -/
theorem aborts_harness_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {s₁ s₁' : σ₁}
    {s₂ : σ₂} (hR : R s₁ s₂) {lab : Lab} {tr : List (Event E)} {r : Option α}
    (hr : RunL h₁ (cutP (acts₁ lab)) s₁ tr (.ok r s₁')) :
    Aborts h₂ M acts₂ s₂ lab .harness (tr.map M.enc) := by
  obtain ⟨o₂, ho₂, he, -⟩ := runL_sim hh hr trivial _ s₂ (psim_cut (ha lab)) hR
  cases o₂ with
  | err _ _ => cases he
  | ok r₂ t₂ => exact ⟨tr, r₂, t₂, rfl, ho₂⟩

/-- **A failed run of a simulating driver is an abort line the model accepts**: with reason
`harness`, or the model fails with the same log and error, which is reason `workload` when the
run performed an operation. -/
theorem aborts_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {s₁ s₁' : σ₁}
    {s₂ : σ₂} (hR : R s₁ s₂) {lab : Lab} {tr : List (Event E)} {e : ε}
    (hr : RunL h₁ (acts₁ lab) s₁ tr (.err e s₁')) :
    Aborts h₂ M acts₂ s₂ lab .harness (tr.map M.enc) ∨
      ∃ t₂, RunL h₂ (acts₂ lab) s₂ tr (.err e t₂) := by
  rcases runL_err_sim (F := fun _ _ => True) hh (fun _ _ _ _ _ _ _ _ => trivial) hr
    (fun h => h) _ s₂ (ha lab) hR with ⟨t, hc, -⟩ | ⟨e', t, he, hc, -⟩
  · exact Or.inl ⟨tr, none, t, rfl, hc⟩
  · cases he
    exact Or.inr ⟨t, hc⟩

/-- **A failure of the workload is an abort line the model accepts**, with reason `workload`:
if no operation of the driver fails, a failed run that performed an operation is a failure of
the model with the same log. -/
theorem aborts_workload_sim {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (hnf : ∀ β (c : E β) s e s', ¬ (h₁ β c).Run s (.err e s'))
    (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) {s₁ s₁' : σ₁}
    {s₂ : σ₂} (hR : R s₁ s₂) {lab : Lab} {tr : List (Event E)} {e : ε}
    (hr : RunL h₁ (acts₁ lab) s₁ tr (.err e s₁')) (htr : tr ≠ []) :
    Aborts h₂ M acts₂ s₂ lab .workload (tr.map M.enc) := by
  rcases runL_err_sim (F := fun _ _ => False) hh (fun _ c _ _ _ _ _ ho => hnf _ c _ _ _ ho) hr
    (fun h => h) _ s₂ (ha lab) hR with ⟨t, -, hF⟩ | ⟨e', t, he, hc, -⟩
  · exact hF.elim
  · cases he
    exact ⟨fun h0 => htr (List.map_eq_nil_iff.1 h0), tr, e, t, rfl, hc⟩

theorem gapSim_eq (R : σ₁ → σ₂ → Prop) : GapSim R Eq Eq :=
  fun _ _ s₂ hR he => ⟨s₂, rfl, he ▸ hR⟩

/-- **The driver theorem for aborted logs.** The driver wrote `lines`, with gaps `G₁` between
them, and then an abort line that the model accepts from every state related to the driver's
(`aborts_harness_sim`, `aborts_workload_sim`). When the validator answers, it accepts the log.
The obligations are `HSim`, on good outcomes, and `GapSim`, as for logs that do not abort; with
no hidden steps, `G₁` and `G₂` are `Eq`, the closer is `Closer.id`, and `GapSim` is
`gapSim_eq`. -/
theorem acheck_accepts {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    {G₁ : σ₁ → σ₁ → Prop} {G₂ : σ₂ → σ₂ → Prop} (hG : GapSim R G₁ G₂) (C : Closer σ₂ G₂)
    {s₁ t₁ : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : HSteps G₁ (WStep h₁ M acts₁ view₁) s₁ lines t₁) {lab : Lab} {r : Reason}
    {ops : List W} (hab : ∀ t₂, R t₁ t₂ → Aborts h₂ M acts₂ t₂ lab r ops) {n : Nat}
    {res : AEnd σ₂}
    (hver : acheck C n h₂ M acts₂ view₂ [s₂] (lines.map .line ++ [.abort lab r ops]) =
      some res) : res = .aborted := by
  obtain ⟨t₂, hst, hR'⟩ := hsteps_sim hh M ha hv hG hs s₂ hR
  exact AEnd.eq_aborted ((acheck_exact_gap _ _ res hver none).2
    ⟨s₂, List.mem_singleton_self _, hsteps_abort hst (hab t₂ hR')⟩)

/-- **The aborted log is accepted** with enough fuel, for listed model handlers and actions and
a harness that stopped the driver's run: the validator lists an end state of the lines from
which it finds the cut run. -/
theorem adriver_accepted {R : σ₁ → σ₂ → Prop} {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    {acts₂ : Lab → Prog E σ₂ ε α} (ha : ∀ l, PSim R (acts₁ l) (acts₂ l))
    {view₁ : σ₁ → Ob} {view₂ : σ₂ → Ob} (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts₂ l))
    {s₁ t₁ t₁' : σ₁} {s₂ : σ₂} {lines : List (Line Lab W Ob)} (hR : R s₁ s₂)
    (hs : Steps (WStep h₁ M acts₁ view₁) s₁ lines t₁) {lab : Lab} {tr : List (Event E)}
    {r : Option α} (hr : RunL h₁ (cutP (acts₁ lab)) t₁ tr (.ok r t₁')) :
    ∃ n, ∃ t₂ ∈ checkLines n h₂ M acts₂ view₂ [s₂] lines, R t₁ t₂ ∧
      ∃ t₂', t₂' ∈ lineEnds n h₂ M (cutP (acts₂ lab)) (fun _ => true) t₂ (tr.map M.enc) := by
  obtain ⟨t₂, hst, hR'⟩ := steps_sim hh M ha hv hs s₂ hR
  obtain ⟨n₁, hn₁⟩ := checkLines_complete M hl hla hst
  obtain ⟨o₂, ho₂, he, -⟩ := runL_sim hh hr trivial _ t₂ (psim_cut (ha lab)) hR'
  cases o₂ with
  | err _ _ => cases he
  | ok r₂ t₂' =>
    obtain ⟨n₂, hn₂⟩ := lineEnds_complete M hl (listed_cut _ (hla lab)) (acc := fun _ => true)
      ho₂ rfl
    exact ⟨max n₁ n₂, t₂,
      checkLines_mono (Nat.le_max_left n₁ n₂) lines _ _ (fun _ h => h) _
        (hn₁ [s₂] (List.mem_singleton_self _)),
      hR', t₂', lineEnds_mono (Nat.le_max_right n₁ n₂) hn₂⟩

end Driver

end Prog

end Composed
