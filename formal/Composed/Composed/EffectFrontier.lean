import Composed.EffectAttemptDriver
import Composed.EffectAnswer

/-!
# Never rejected, exactly: the frontier relation

`attempts_sim` (`EffectAttemptDriver.lean`) concludes from a relation `R` between a state of
the driver and a state of the model. That is sufficient, and it is not proved necessary. The
validator does not keep one state of the model. It keeps a frontier, and over frontiers the
condition is exact.

* `Explains G h M N acts view s entries`: the model has a behaviour of the entries from `s`,
  with gaps `G` between them. A log the model explains from no state of the frontier is
  rejected, whenever the validator answers (`acheck_rejects`).
* `SafeF` relates a driver state to a frontier of the model, the set of states the validator
  starts from, when the model explains every log the driver can write from some state of the
  frontier. A relation between driver states and frontiers is `FClosed` when every attempt
  keeps it: a failed attempt with the same frontier, a line with the frontier after the line
  (`linePost`), a partial line accepted from the frontier. `SafeF` is the greatest such
  relation (`safeF_closed`, `FClosed.safeF`), so `SafeF` holds exactly when one exists
  (`safeF_iff`). A simulation gives one (`sim_fclosed`, `sim_safeF`).
* **The validator.** No log of a safe driver is rejected (`safeF_not_rejected`); a driver that
  is not safe has a log that is rejected whenever the validator answers (`unsafe_rejected`).
  For a closer with which the validator answers on every log, safe is: the validator answers
  on the log of every execution and does not reject it (`safeF_iff_never_rejected`). For a
  searchable model and no hidden steps that hypothesis is proved
  (`safeF_iff_never_rejected_id`, from `acheck_answers_id`); `bag_safeF_iff` in
  `Examples/NetAttempt.lean` is an instance.
* It is not proved that a safe driver has a relation `R` that meets `HSim` and `FSim`.
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob] {A : Type} [DecidableEq A]

/-- **The model explains the log** `entries` from `s`: it has a behaviour of these entries, with
gaps `G` between them. When the validator answers, this is exactly a log it does not reject
(`acheck_exact_gap`, `acheck_rejects`). -/
def Explains (G : σ → σ → Prop) (h : Handler E σ ε) (M : Matcher E W) (N : OpName E A)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (s : σ) (entries : List (ALine Lab W Ob A)) :
    Prop :=
  ∃ o, HSteps (aGap G) (AStep h M N acts view) (.live s) entries o

/-- **A log the model explains from no state of the frontier is rejected**, whenever the
validator answers. -/
theorem acheck_rejects {G : σ → σ → Prop} {C : Closer σ G} {n : Nat} {h : Handler E σ ε}
    {M : Matcher E W} {N : OpName E A} {acts : Lab → Prog E σ ε α} {view : σ → Ob}
    {front : List σ} {entries : List (ALine Lab W Ob A)}
    (hne : ∀ s ∈ front, ¬ Explains G h M N acts view s entries)
    {res : AEnd σ} (hver : acheck C n h M N acts view front entries = some res) :
    res.isRejected = true :=
  AEnd.isRejected_iff.2 fun o hh =>
    let ⟨s, hs, hst⟩ := (acheck_exact_gap _ _ res hver o).1 hh
    hne s hs ⟨o, hst⟩

/-- **Never rejected, as a relation** between a state of the driver and a frontier of the
model, the set of states the validator starts from: the model explains the log of every
execution of the driver from some state of the frontier. `step` is one attempt of the driver
(`AttStep`) and `ok s₂ log` says that the model explains `log` from `s₂` (`Explains`). When the
validator answers, this is the driver none of whose logs it rejects
(`safeF_iff_never_rejected`). -/
def SafeF {σ₁ σ₂ : Type} (step : AState σ₁ → Attempt Lab W Ob A → AState σ₁ → Prop)
    (ok : σ₂ → List (ALine Lab W Ob A) → Prop) (s₁ : σ₁) (F : σ₂ → Prop) : Prop :=
  ∀ atts o₁, Steps step (.live s₁) atts o₁ → ∃ s₂, F s₂ ∧ ok s₂ (logOf atts)

/-- The frontier after a line: the states the model reaches from the frontier `F` by a gap and
then the line. It is what the validator keeps after the line. -/
def linePost (G : σ → σ → Prop) (h : Handler E σ ε) (M : Matcher E W)
    (acts : Lab → Prog E σ ε α) (view : σ → Ob) (F : σ → Prop) (ln : Line Lab W Ob) (t : σ) :
    Prop :=
  ∃ s, F s ∧ ∃ u, G s u ∧ WStep h M acts view u ln t

/-! ## Never rejected, exactly: the frontier relation

`attempts_sim` concludes from a relation `R` between a state of the driver and a state of the
model. That is sufficient, and it is not proved necessary. The validator does not keep one
state of the model. It keeps a frontier, and over frontiers the condition is exact. -/

section Frontier

variable {σ₁ σ₂ : Type} {rc : Recover E σ₁ ε} {h₁ : Handler E σ₁ ε} {M : Matcher E W}
  {N : OpName E A} {acts₁ : Lab → Prog E σ₁ ε α} {view₁ : σ₁ → Ob} {G₂ : σ₂ → σ₂ → Prop}
  {h₂ : Handler E σ₂ ε} {acts₂ : Lab → Prog E σ₂ ε α} {view₂ : σ₂ → Ob}

/-- **A relation between states of the driver and frontiers of the model that every attempt
keeps.** `live`: the frontier is not empty (some state of it has a gap). `failed`: a failed
attempt the harness goes on after keeps the relation with the same frontier, since nothing was
written. `line`: a line keeps it with the frontier after the line (`linePost`). `abort`: a
partial line the driver writes is one the model accepts from the frontier, after a gap. -/
structure FClosed (rc : Recover E σ₁ ε) (h₁ : Handler E σ₁ ε) (M : Matcher E W) (N : OpName E A)
    (acts₁ : Lab → Prog E σ₁ ε α) (view₁ : σ₁ → Ob) (G₂ : σ₂ → σ₂ → Prop) (h₂ : Handler E σ₂ ε)
    (acts₂ : Lab → Prog E σ₂ ε α) (view₂ : σ₂ → Ob) (Q : σ₁ → (σ₂ → Prop) → Prop) : Prop where
  live : ∀ {s₁ F}, Q s₁ F → ∃ s₂ t, F s₂ ∧ G₂ s₂ t
  failed : ∀ {s₁ s₁' F}, Q s₁ F → Skip rc h₁ acts₁ s₁ s₁' → Q s₁' F
  line : ∀ {s₁ s₁' F ln}, Q s₁ F → WStep h₁ M acts₁ view₁ s₁ ln s₁' →
    Q s₁' (linePost G₂ h₂ M acts₂ view₂ F ln)
  abort : ∀ {s₁ F lab ops a}, Q s₁ F → Died h₁ M N acts₁ s₁ lab ops a →
    ∃ s₂, F s₂ ∧ ∃ u, G₂ s₂ u ∧ Aborts h₂ M N acts₂ u lab ops a

/-- **`SafeF` is such a relation.** In particular a driver that is never rejected stays so
after a failed attempt, for the frontier the validator had before it (`failed`): the condition
on failed attempts, with the model standing still, is necessary in this form. -/
theorem safeF_closed :
    FClosed rc h₁ M N acts₁ view₁ G₂ h₂ acts₂ view₂
      (SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂)) where
  live := fun hsafe => by
    obtain ⟨s₂, hF, o, hst⟩ := hsafe [] _ (Steps.refl _)
    cases hst with
    | done hg =>
      obtain ⟨t, -, hg⟩ := aGap_live hg
      exact ⟨s₂, t, hF, hg⟩
  failed := fun {_ s₁' _} hsafe ⟨lab, hsk⟩ atts o₁ hs =>
    hsafe (.failed lab :: atts) o₁ (Steps.step (s₁ := .live s₁')
      (show AttStep rc h₁ M N acts₁ view₁ (.live _) (.failed lab) (.live s₁') from hsk) hs)
  line := fun {_ s₁' _ ln} hsafe hw atts o₁ hs => by
    obtain ⟨s₂, hF, o, hst⟩ := hsafe (.line ln :: atts) o₁ (Steps.step (s₁ := .live s₁')
      (show AttStep rc h₁ M N acts₁ view₁ (.live _) (.line ln) (.live s₁') from hw) hs)
    cases hst with
    | step h₀ h₁ h₂ =>
      obtain ⟨u, t, rfl, rfl, hw₂⟩ := astep_line h₁
      exact ⟨t, ⟨s₂, hF, u, h₀, hw₂⟩, o, h₂⟩
  abort := fun {_ _ lab ops a} hsafe hd => by
    obtain ⟨s₂, hF, o, hst⟩ := hsafe [.abort lab ops a] .aborted
      (Steps.step (s₁ := .aborted)
        (show AttStep rc h₁ M N acts₁ view₁ (.live _) (.abort lab ops a) .aborted from hd)
        (Steps.refl _))
    cases hst with
    | step h₀ h₁ h₂ =>
      obtain ⟨u, rfl, -, hab⟩ := astep_abort h₁
      exact ⟨s₂, hF, u, h₀, hab⟩

/-- **Every such relation is inside `SafeF`**: `SafeF` is the greatest one. -/
theorem FClosed.safeF {Q : σ₁ → (σ₂ → Prop) → Prop}
    (hQ : FClosed rc h₁ M N acts₁ view₁ G₂ h₂ acts₂ view₂ Q) {s₁ : σ₁} {F : σ₂ → Prop}
    (hq : Q s₁ F) :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁ F := by
  intro atts o₁ hs
  generalize hst : AState.live s₁ = st at hs
  induction hs generalizing s₁ F with
  | refl _ =>
    obtain ⟨s₂, t, hF, hg⟩ := hQ.live hq
    exact ⟨s₂, hF, .live t, .done (show aGap G₂ (.live s₂) (.live t) from hg)⟩
  | @step _ st₁ o att rest hstep hrest ih =>
    subst hst
    cases att with
    | line ln =>
      cases st₁ with
      | aborted => exact hstep.elim
      | live s₁' =>
        obtain ⟨t, ⟨s₂, hF, u, hg, hw⟩, o₂, hst⟩ := ih (hQ.line hq hstep) rfl
        exact ⟨s₂, hF, o₂, .step (t := .live u) (s₁ := .live t)
          (show aGap G₂ (.live s₂) (.live u) from hg)
          (show AStep h₂ M N acts₂ view₂ (.live u) (.line ln) (.live t) from hw) hst⟩
    | failed lab =>
      cases st₁ with
      | aborted => exact hstep.elim
      | live s₁' => exact ih (hQ.failed hq ⟨lab, hstep⟩) rfl
    | abort lab ops a =>
      cases st₁ with
      | live _ => exact hstep.elim
      | aborted =>
        obtain ⟨s₂, hF, u, hg, hab⟩ := hQ.abort hq hstep
        cases hrest with
        | refl _ => exact ⟨s₂, hF, .aborted, hsteps_abort (lines := []) (.done hg) hab⟩
        | step h₃ _ =>
          obtain ⟨_, hl⟩ := attStep_live h₃
          cases hl

/-- **Never rejected, characterised.** The model explains every log of the driver from the
frontier `F` exactly when some relation between states of the driver and frontiers that every
attempt keeps (`FClosed`) relates the driver's state to `F`. -/
theorem safeF_iff {s₁ : σ₁} {F : σ₂ → Prop} :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁ F ↔
      ∃ Q, FClosed rc h₁ M N acts₁ view₁ G₂ h₂ acts₂ view₂ Q ∧ Q s₁ F :=
  ⟨fun h => ⟨_, safeF_closed, h⟩, fun ⟨_, hQ, hq⟩ => hQ.safeF hq⟩

/-- **A simulation is one way to give such a relation**: the frontier holds a state from which
a gap of the model reaches a state related to the driver's. The hypotheses are those of
`attempts_sim`. -/
theorem sim_fclosed {R : σ₁ → σ₂ → Prop} (hh : HSim R h₁ h₂) (M : Matcher E W)
    (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    (N : OpName E A) (hP : Pre G₂) (hF : GapSim R (Skip rc h₁ acts₁) G₂) :
    FClosed rc h₁ M N acts₁ view₁ G₂ h₂ acts₂ view₂
      fun s₁ F => ∃ s₂, F s₂ ∧ ∃ t, G₂ s₂ t ∧ R s₁ t where
  live := fun ⟨s₂, hF₂, _, hg, _⟩ => ⟨s₂, _, hF₂, hg⟩
  failed := fun ⟨s₂, hF₂, _, hg, hR⟩ hsk =>
    let ⟨t', hg', hR'⟩ := hF _ _ _ hR hsk
    ⟨s₂, hF₂, t', hP.trans hg hg', hR'⟩
  line := fun ⟨s₂, hF₂, t, hg, hR⟩ hw =>
    let ⟨t', hw₂, hR'⟩ := wStep_sim hh M ha hv hw hR
    ⟨t', ⟨s₂, hF₂, t, hg, hw₂⟩, t', hP.refl _, hR'⟩
  abort := fun ⟨s₂, hF₂, t, hg, hR⟩ hd => ⟨s₂, hF₂, t, hg, died_sim hh M N ha hR hd⟩

/-- **A simulating driver is safe** for every frontier that holds a state related to its own. -/
theorem sim_safeF {R : σ₁ → σ₂ → Prop} (hh : HSim R h₁ h₂) (M : Matcher E W)
    (ha : ∀ l, PSim R (acts₁ l) (acts₂ l)) (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view₂ s₂)
    (N : OpName E A) (hP : Pre G₂) (hF : GapSim R (Skip rc h₁ acts₁) G₂) {s₁ : σ₁} {s₂ : σ₂}
    (hR : R s₁ s₂) {F : σ₂ → Prop} (hF₂ : F s₂) :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁ F :=
  (sim_fclosed hh M ha hv N hP hF).safeF ⟨s₂, hF₂, s₂, hP.refl _, hR⟩

/-! ### The validator -/

variable {s₁ : σ₁} {front : List σ₂}

/-- **No log of a safe driver is rejected**, from the validator's frontier. -/
theorem safeF_not_rejected
    (hsafe : SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁
      (· ∈ front))
    {atts : List (Attempt Lab W Ob A)} {o₁ : AState σ₁}
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) {C : Closer σ₂ G₂} {n : Nat}
    {res : AEnd σ₂} (hver : acheck C n h₂ M N acts₂ view₂ front (logOf atts) = some res) :
    res.isRejected = false := by
  obtain ⟨s₂, hF, o₂, hst⟩ := hsafe _ _ hs
  exact Bool.eq_false_iff.2 fun hrej =>
    AEnd.isRejected_iff.1 hrej o₂ ((acheck_exact_gap _ _ res hver o₂).2 ⟨s₂, hF, hst⟩)

/-- **A driver that is not safe has an execution whose log is rejected**, whenever the
validator answers. -/
theorem unsafe_rejected
    (hns : ¬ SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁
      (· ∈ front)) :
    ∃ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ ∧
      ∀ (C : Closer σ₂ G₂) (n : Nat) (res : AEnd σ₂),
        acheck C n h₂ M N acts₂ view₂ front (logOf atts) = some res → res.isRejected = true := by
  obtain ⟨atts, hns⟩ := Classical.not_forall.1 hns
  obtain ⟨o₁, hns⟩ := Classical.not_forall.1 hns
  obtain ⟨hs, hne⟩ := Classical.not_imp.1 hns
  exact ⟨atts, o₁, hs, fun _ _ _ hver => acheck_rejects (fun s hs hex => hne ⟨s, hs, hex⟩) hver⟩

/-- **Safe is never rejected, for any exact searches**: the one statement behind
`safeF_iff_never_rejected` (searches with fuel) and `safeF_iff_never_rejectedF` (searches with
no fuel). The searches are exact on the frontiers in an invariant `P` that holds the frontier,
and the validator answers on every log from it. Then the driver is safe for the frontier
exactly when the validator answers on the log of every execution and does not reject it. -/
theorem safeF_iff_never_rejectedBy {P : σ₂ → Prop} {S : Search σ₂ Lab W Ob A}
    (C : Closer σ₂ G₂) (hS : S.ExactOn P h₂ M N acts₂ view₂)
    (hI : FrontInv P G₂ h₂ M acts₂ view₂) (hf : ∀ s ∈ front, P s)
    (hans : ∀ entries : List (ALine Lab W Ob A), ∃ res, acheckBy C S front entries = some res) :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁ (· ∈ front) ↔
      ∀ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ →
        ∃ res, acheckBy C S front (logOf atts) = some res ∧ res.isRejected = false := by
  constructor
  · intro hsafe atts o₁ hs
    obtain ⟨res, hres⟩ := hans (logOf atts)
    obtain ⟨s₂, hF, o₂, hst⟩ := hsafe _ _ hs
    exact ⟨res, hres, Bool.eq_false_iff.2 fun hrej =>
      AEnd.isRejected_iff.1 hrej o₂ ((acheckBy_exactOn hS hI _ _ res hf hres o₂).2 ⟨s₂, hF, hst⟩)⟩
  · intro hall atts o₁ hs
    obtain ⟨res, hres, hacc⟩ := hall atts o₁ hs
    refine Classical.byContradiction fun hne => ?_
    have hrej : res.isRejected = true := AEnd.isRejected_iff.2 fun o ho =>
      let ⟨s, hs, hst⟩ := (acheckBy_exactOn hS hI _ _ res hf hres o).1 ho
      hne ⟨s, hs, o, hst⟩
    rw [hacc] at hrej
    cases hrej

/-- **Safe is never rejected, when the validator answers.** For a closer `C` with which the
validator answers on every log from the frontier (`hans`; `acheck_answers` gives it for a
searchable model), the driver is safe for the frontier exactly when the validator, with any
fuel, answers on the log of every execution and does not reject it. With `safeF_iff`: no log
is rejected exactly when a relation that every attempt keeps relates the driver's state to the
frontier. The case of `safeF_iff_never_rejectedBy` for the searches with fuel, at every
fuel. -/
theorem safeF_iff_never_rejected (C : Closer σ₂ G₂)
    (hans : ∀ (n : Nat) (entries : List (ALine Lab W Ob A)),
      ∃ res, acheck C n h₂ M N acts₂ view₂ front entries = some res) :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains G₂ h₂ M N acts₂ view₂) s₁ (· ∈ front) ↔
      ∀ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ →
        ∀ n, ∃ res, acheck C n h₂ M N acts₂ view₂ front (logOf atts) = some res ∧
          res.isRejected = false :=
  have by' := fun n => safeF_iff_never_rejectedBy (rc := rc) (h₁ := h₁) (acts₁ := acts₁)
    (view₁ := view₁) (s₁ := s₁) C (Search.fuel_exact.on fun _ => True) FrontInv.top
    (fun _ (_ : _ ∈ front) => trivial) (hans n)
  ⟨fun hsafe atts o₁ hs n => (by' n).1 hsafe atts o₁ hs,
    fun hall => (by' 0).2 fun atts o₁ hs => hall atts o₁ hs 0⟩

/-- **Safe is never rejected, for a searchable model**, with no hidden steps: the validator
answers on every log (`acheck_answers_id`), so the hypothesis of `safeF_iff_never_rejected` is
met. -/
theorem safeF_iff_never_rejected_id (hS : Searchable h₂ acts₂) :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains Eq h₂ M N acts₂ view₂) s₁ (· ∈ front) ↔
      ∀ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ →
        ∀ n, ∃ res, acheck Closer.id n h₂ M N acts₂ view₂ front (logOf atts) = some res ∧
          res.isRejected = false :=
  safeF_iff_never_rejected Closer.id fun _ entries => acheck_answers_id hS entries front

end Frontier

end Prog

end Composed
