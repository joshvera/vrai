import Discipline.BridgeDriver

/-!
# What the validator accepts is a path of the IR model

`ir_attempts_answered` and `ir_safeF_iff_never_rejected` (`Discipline.BridgeDriver`) say when
the validator over `EModel.ofIR` rejects no log. Neither names a run of the IR: they are about
the translator's output. This file reads the validator's answers on the IR denotation
(`IRStep`, through `IRLine`), which is what a user of `spock trace` needs: **a log the validator
does not reject is a path of the IR model**.

The frontier is the worlds of a list `states` of states the IR reaches (for a log from the
start, the initial states). The hypotheses on the IR model are `Emitted` and `Safe`, and that
the lines' labels are among `labels`.

* `linesIn`: the lines of a log, its partial lines dropped; `linesIn_logOf`.
* `ir_explains_path`: a log the model with effects explains (`Prog.Explains`) from the world of
  a state has its lines on an `IRLine` path from that state.
* `ir_acheck_sound` (`Prog.acheck_exact`): an end the validator's answer allows is reached by
  such a path from a state of the frontier, and a live end is the world of the path's end.
* `ir_not_rejected_path`: so a log that is not rejected is an IR path.
* `ir_safeF_path`, `ir_never_rejected_path`: the two sides of `ir_safeF_iff_never_rejected`,
  each read on the IR. A driver none of whose logs is rejected writes only IR paths.
* `ir_checkLines_sound`, `ir_verdict_sound` (`Prog.checkLines_sound`, `Prog.verdict_exact`):
  the same for logs of lines only.
* `ir_explains_pathG`, `ir_acheck_soundG`: the first two within a guard, for a model with
  constraints: `SafeG` in place of `Safe`, and the lines are a path within the guard or leave
  it (`LeavesAt`). The validator has no notion of a guard; it accepts a log that leaves it.
* `ir_lines_complete`, `ir_verdict_complete`: conversely, an IR path is accepted with the
  operations its terms perform: some log with the same actions and observations is a path of
  the model with effects, and the validator lists the world of its end. `Safe` is not needed.

There is no equivalence between "explained" and a statement on `IRStep` alone, in either
form, for two reasons that are facts about the IR. `IRLine` has no operations: the IR
denotation has no log (operations are lowered to `bind`s), so two logs that differ in their
operations have the same IR reading, and the validator may reject one of them. And a partial
line (`ALine.abort`) is a prefix of a run of the term; the IR denotation has good runs and
failing runs, no prefixes. The operations are compared on the term (`step_seval`).
-/

set_option linter.unusedSectionVars false

namespace Discipline

open SpockIR
open Composed
open Composed.Prog

variable {L : Layout} {c : Ctx} {fuel : Nat} {labels : List Label} {t₀ : Val}
variable {W : Type} [DecidableEq W] {Ob : Type} [DecidableEq Ob] {A : Type} [DecidableEq A]

/-! ## The lines of a log -/

section Lines

variable {Lab σ : Type}

/-- The line of a log entry; a partial line has none. -/
def entryLine? : ALine Lab W Ob A → Option (Line Lab W Ob)
  | .line ln => some ln
  | .abort .. => none

/-- The lines of a log, its partial lines dropped. -/
def linesIn (entries : List (ALine Lab W Ob A)) : List (Line Lab W Ob) :=
  entries.filterMap entryLine?

theorem linesIn_logOf (atts : List (Attempt Lab W Ob A)) : linesIn (logOf atts) = linesOf atts := by
  induction atts with
  | nil => rfl
  | cons att atts ih =>
    have ih' : List.filterMap entryLine? (List.filterMap Attempt.entry atts) =
        List.filterMap Attempt.line? atts := ih
    cases att <;>
      simp only [linesIn, logOf, linesOf, List.filterMap_cons, Attempt.entry, Attempt.line?,
        entryLine?, ih']

/-- A log that some run explains: its lines are a path, to the state the log ends in unless it
ends in a partial line. -/
theorem asteps_linesIn {line : σ → Line Lab W Ob → σ → Prop}
    {ab : σ → Lab → List W → Option A → Prop} :
    ∀ {entries : List (ALine Lab W Ob A)} {s : σ} {o : AState σ},
      Steps (AStepOf line ab) (.live s) entries o →
      ∃ s', Steps line s (linesIn entries) s' ∧ (o = .live s' ∨ o = .aborted)
  | [], s, _, .refl _ => ⟨s, .refl _, Or.inl rfl⟩
  | .line ln :: _, s, _, .step h₁ h₂ => by
    obtain ⟨_, s₁, hs, rfl, hl⟩ := astep_line h₁
    cases hs
    obtain ⟨s', hst, ho⟩ := asteps_linesIn h₂
    exact ⟨s', .step hl hst, ho⟩
  | .abort lab ops a :: rest, s, o, .step h₁ h₂ => by
    obtain ⟨_, -, rfl, -⟩ := astep_abort h₁
    cases h₂ with
    | refl _ => exact ⟨s, .refl _, Or.inr rfl⟩
    | step h₃ _ => obtain ⟨_, h⟩ := astep_live h₃; cases h

end Lines

/-! ## Accepted logs, within a guard -/

section Guarded

variable {G : Guard} (E : Emitted L c fuel labels t₀) (S : SafeG c fuel labels G)
  (M : Matcher OpE W) (N : Prog.OpName OpE A) (view : Val → Ob)

include E S

/-- **A log the model with effects explains is a path of the IR model within the guard, or
leaves it.** The validator's model is not guarded: from the world of a state reached within the
guard, either the lines are a path of steps the guard keeps, to the state the log ends in, or
they leave the guard (`LeavesAt`) and nothing is said after the first excluded step. -/
theorem ir_explains_pathG {s : Val} (hr : IRReachG c fuel labels G s)
    {entries : List (ALine Label W Ob A)} (hlab : ∀ ln ∈ linesIn entries, ln.lab ∈ labels)
    {o : AState (Val × Val)}
    (hx : Steps (AStep (irH L c fuel) M N (irActs L c fuel Val) fun v => view v.1)
      (.live (split L.cf s)) entries o) :
    (∃ s', Steps (IRLineG L c fuel G view) s (linesIn entries) s' ∧ IRReachG c fuel labels G s' ∧
      ∀ v', o = .live v' → v' = split L.cf s') ∨ LeavesAt L c fuel G view s (linesIn entries) := by
  obtain ⟨v', hst, ho⟩ := asteps_linesIn hx
  rcases ir_linesG E S M view hst s hr rfl hlab with ⟨s', hp, rfl, hr'⟩ | h
  · refine Or.inl ⟨s', hp, hr', fun v' hv => ?_⟩
    rcases ho with rfl | rfl <;> cases hv
    rfl
  · exact Or.inr h

/-- **The validator, read within a guard.** On a frontier of worlds of states the IR reaches
within the guard, with any fuel: every end the answer allows is reached from a state of the
frontier by lines that are a path within the guard, or that leave it. The validator has no
notion of the guard and accepts both; `LeavesAt` is what tells them apart. -/
theorem ir_acheck_soundG {states : List Val} (hreach : ∀ s ∈ states, IRReachG c fuel labels G s)
    {entries : List (ALine Label W Ob A)} (hlab : ∀ ln ∈ linesIn entries, ln.lab ∈ labels)
    {n : Nat} {res : AEnd (Val × Val)}
    (hv : acheck Closer.id n (irH L c fuel) M N (irActs L c fuel Val) (fun v => view v.1)
      (states.map (split L.cf)) entries = some res) {o : AState (Val × Val)} (ho : res.Has o) :
    ∃ s ∈ states, (∃ s', Steps (IRLineG L c fuel G view) s (linesIn entries) s' ∧
        IRReachG c fuel labels G s' ∧ ∀ v', o = .live v' → v' = split L.cf s') ∨
      LeavesAt L c fuel G view s (linesIn entries) := by
  obtain ⟨v, hv, hst⟩ := (acheck_exact hv o).1 ho
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
  exact ⟨s, hs, ir_explains_pathG E S M N view (hreach s hs) hlab hst⟩

end Guarded

/-! ## Accepted logs are IR paths -/

section Sound

variable (E : Emitted L c fuel labels t₀) (S : Safe c fuel labels) (M : Matcher OpE W)
  (N : Prog.OpName OpE A) (view : Val → Ob)

include E S

/-- **A log the model with effects explains is a path of the IR model**: its lines, action by
action and observation by observation, from the state whose world the model started in
(`ir_explains_pathG` at the guard that keeps everything). -/
theorem ir_explains_path {s : Val} (hr : IRReach c fuel labels s)
    {entries : List (ALine Label W Ob A)} (hlab : ∀ ln ∈ linesIn entries, ln.lab ∈ labels)
    {o : AState (Val × Val)}
    (hx : Steps (AStep (irH L c fuel) M N (irActs L c fuel Val) fun v => view v.1)
      (.live (split L.cf s)) entries o) :
    ∃ s', Steps (IRLine L c fuel view) s (linesIn entries) s' ∧ IRReach c fuel labels s' ∧
      ∀ v', o = .live v' → v' = split L.cf s' := by
  rcases ir_explains_pathG E S M N view hr hlab hx with ⟨s', hp, h⟩ | h
  · exact ⟨s', steps_imp (fun _ _ _ h => h.1) hp, h⟩
  · exact (not_leavesAt_top h).elim

/-- **The validator is sound for the IR model.** On a frontier of worlds of states the IR
reaches, with any fuel: every end its answer allows is reached by an `IRLine` path of the log's
lines from a state of the frontier, and an end that is a world is the world of the path's
end. -/
theorem ir_acheck_sound {states : List Val} (hreach : ∀ s ∈ states, IRReach c fuel labels s)
    {entries : List (ALine Label W Ob A)} (hlab : ∀ ln ∈ linesIn entries, ln.lab ∈ labels)
    {n : Nat} {res : AEnd (Val × Val)}
    (hv : acheck Closer.id n (irH L c fuel) M N (irActs L c fuel Val) (fun v => view v.1)
      (states.map (split L.cf)) entries = some res) {o : AState (Val × Val)} (ho : res.Has o) :
    ∃ s ∈ states, ∃ s', Steps (IRLine L c fuel view) s (linesIn entries) s' ∧
      IRReach c fuel labels s' ∧ ∀ v', o = .live v' → v' = split L.cf s' := by
  obtain ⟨v, hv, hst⟩ := (acheck_exact hv o).1 ho
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
  exact ⟨s, hs, ir_explains_path E S M N view (hreach s hs) hlab hst⟩

/-- **A log the validator does not reject is a path of the IR model.** -/
theorem ir_not_rejected_path {states : List Val} (hreach : ∀ s ∈ states, IRReach c fuel labels s)
    {entries : List (ALine Label W Ob A)} (hlab : ∀ ln ∈ linesIn entries, ln.lab ∈ labels)
    {n : Nat} {res : AEnd (Val × Val)}
    (hv : acheck Closer.id n (irH L c fuel) M N (irActs L c fuel Val) (fun v => view v.1)
      (states.map (split L.cf)) entries = some res) (hrej : res.isRejected = false) :
    ∃ s ∈ states, ∃ s', Steps (IRLine L c fuel view) s (linesIn entries) s' := by
  have : ∃ o, res.Has o := Classical.byContradiction fun hn =>
    Bool.false_ne_true (hrej.symm.trans (AEnd.isRejected_iff.2 fun o ho => hn ⟨o, ho⟩))
  obtain ⟨o, ho⟩ := this
  obtain ⟨s, hs, s', hp, -⟩ := ir_acheck_sound E S M N view hreach hlab hv ho
  exact ⟨s, hs, s', hp⟩

variable {σ₁ : Type} {rc : Recover OpE σ₁ Err} {h₁ : Handler OpE σ₁ Err}
  {acts₁ : Label → Prog OpE σ₁ Err Unit} {view₁ : σ₁ → Ob} {s₁ : σ₁} {states : List Val}

/-- **A safe driver writes only paths of the IR model.** The left side of
`ir_safeF_iff_never_rejected`, read on the IR: if the model with effects explains every log of
the driver (any handler, any harness) from the frontier, the lines of every execution are an
`IRLine` path from a state of the frontier. -/
theorem ir_safeF_path (hreach : ∀ s ∈ states, IRReach c fuel labels s)
    (hsafe : SafeF (AttStep rc h₁ M N acts₁ view₁)
      (Explains Eq (irH L c fuel) M N (irActs L c fuel Val) fun v => view v.1) s₁
      (· ∈ states.map (split L.cf)))
    {atts : List (Attempt Label W Ob A)} {o₁ : AState σ₁}
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁)
    (hlab : ∀ ln ∈ linesOf atts, ln.lab ∈ labels) :
    ∃ s ∈ states, ∃ s', Steps (IRLine L c fuel view) s (linesOf atts) s' := by
  obtain ⟨v, hv, o, hx⟩ := hsafe atts o₁ hs
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
  obtain ⟨s', hp, -⟩ := ir_explains_path E S M N view (hreach s hs)
    (by rw [linesIn_logOf]; exact hlab) (hsteps_aGap_eq.1 hx)
  exact ⟨s, hs, s', linesIn_logOf atts ▸ hp⟩

/-- **Never rejected, read on the IR.** The right side of `ir_safeF_iff_never_rejected`: a
driver (any handler, any harness) on whose logs the validator answers and rejects none writes
only paths of the IR model. -/
theorem ir_never_rejected_path (hreach : ∀ s ∈ states, IRReach c fuel labels s)
    (hnr : ∀ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ →
      ∀ n, ∃ res, acheck Closer.id n (irH L c fuel) M N (irActs L c fuel Val)
        (fun v => view v.1) (states.map (split L.cf)) (logOf atts) = some res ∧
        res.isRejected = false)
    {atts : List (Attempt Label W Ob A)} {o₁ : AState σ₁}
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁)
    (hlab : ∀ ln ∈ linesOf atts, ln.lab ∈ labels) :
    ∃ s ∈ states, ∃ s', Steps (IRLine L c fuel view) s (linesOf atts) s' :=
  ir_safeF_path E S M N view hreach (ir_safeF_iff_never_rejected.2 hnr) hs hlab

/-! ## Logs of lines -/

/-- **`checkLines` is sound for the IR model**: every state it lists is the world of the end of
an `IRLine` path from a state of the frontier. Any fuel, exhaustive or not. -/
theorem ir_checkLines_sound (hreach : ∀ s ∈ states, IRReach c fuel labels s)
    {lines : List (Line Label W Ob)} (hlab : ∀ ln ∈ lines, ln.lab ∈ labels) {n : Nat}
    {v' : Val × Val}
    (hm : v' ∈ checkLines n (irH L c fuel) M (irActs L c fuel Val) (fun v => view v.1)
      (states.map (split L.cf)) lines) :
    ∃ s ∈ states, ∃ s', Steps (IRLine L c fuel view) s lines s' ∧ v' = split L.cf s' ∧
      IRReach c fuel labels s' := by
  obtain ⟨v, hv, hst⟩ := checkLines_sound lines _ v' hm
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
  exact ⟨s, hs, ir_lines E S M view hst s (hreach s hs) rfl hlab⟩

/-- **The verdict's ends are ends of IR paths** (`Prog.verdict_exact`, one direction). -/
theorem ir_verdict_sound (hreach : ∀ s ∈ states, IRReach c fuel labels s)
    {lines : List (Line Label W Ob)} (hlab : ∀ ln ∈ lines, ln.lab ∈ labels) {n : Nat}
    {ends : List (Val × Val)}
    (hv : verdict n (irH L c fuel) M (irActs L c fuel Val) (fun v => view v.1)
      (states.map (split L.cf)) lines = some ends) {v' : Val × Val} (hm : v' ∈ ends) :
    ∃ s ∈ states, ∃ s', Steps (IRLine L c fuel view) s lines s' ∧ v' = split L.cf s' ∧
      IRReach c fuel labels s' := by
  obtain ⟨v, hv, hst⟩ := (verdict_exact hv v').1 hm
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
  exact ⟨s, hs, ir_lines E S M view hst s (hreach s hs) rfl hlab⟩

end Sound

/-! ## IR paths are accepted -/

/-- Two logs with the same actions and observations, line by line. -/
def SameLines (lines lines' : List (Line Label W Ob)) : Prop :=
  lines'.map (fun ln => (ln.lab, ln.obs)) = lines.map fun ln => (ln.lab, ln.obs)

/-- **An IR path is a path of the model with effects, with the operations its terms perform**:
some log with the same actions and observations leads from the world of the path's start to the
world of its end. `Safe` is not asked. -/
theorem ir_lines_complete (E : Emitted L c fuel labels t₀) (M : Matcher OpE W) (view : Val → Ob)
    {s s' : Val} {lines : List (Line Label W Ob)}
    (hp : Steps (IRLine L c fuel view) s lines s') :
    IRReach c fuel labels s → (∀ ln ∈ lines, ln.lab ∈ labels) →
      ∃ lines', SameLines lines lines' ∧
        Steps (WStep (irH L c fuel) M (irActs L c fuel Val) fun v => view v.1)
          (split L.cf s) lines' (split L.cf s') := by
  induction hp with
  | refl s => intro _ _; exact ⟨[], rfl, .refl _⟩
  | @step s s₁ s' ln lns h₁ _ ih =>
    intro hr hlab
    have hl := hlab ln List.mem_cons_self
    obtain ⟨t, ht⟩ := E.carrier_reach hr
    obtain ⟨a, tr, hrun⟩ := (toTransition_handle _ _ _ _).1
      (ofIR_step_of_ir E.prog E.pair labels (E.labels _ hl) ht h₁.1).1
    obtain ⟨lines', hsame, hst⟩ := ih (.step hr hl h₁.1 rfl) fun ln' h =>
      hlab ln' (List.mem_cons_of_mem _ h)
    exact ⟨{ lab := ln.lab, ops := tr.map M.enc, obs := ln.obs } :: lines', congrArg (List.cons _) hsame,
      .step ⟨tr, a, rfl, hrun, h₁.2⟩ hst⟩

/-- **The validator lists the end of every IR path**, on the log with the path's actions and
observations and the operations its terms perform, whenever it answers. -/
theorem ir_verdict_complete (E : Emitted L c fuel labels t₀) (M : Matcher OpE W)
    (view : Val → Ob)
    {states : List Val} (hreach : ∀ s ∈ states, IRReach c fuel labels s) {s s' : Val}
    (hs : s ∈ states) {lines : List (Line Label W Ob)}
    (hp : Steps (IRLine L c fuel view) s lines s') (hlab : ∀ ln ∈ lines, ln.lab ∈ labels) :
    ∃ lines', SameLines lines lines' ∧ ∀ n ends,
      verdict n (irH L c fuel) M (irActs L c fuel Val) (fun v => view v.1)
        (states.map (split L.cf)) lines' = some ends → split L.cf s' ∈ ends := by
  obtain ⟨lines', hsame, hst⟩ := ir_lines_complete E M view hp (hreach s hs) hlab
  exact ⟨lines', hsame, fun n ends hv =>
    (verdict_exact hv _).2 ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, hst⟩⟩

end Discipline
