import Composed.Examples.NetAttemptLoop
import Composed.Examples.DecideFrom

/-!
# Example: a loop and a hidden step that are finite from the reachable states only

The validator with no fuel (`acheckF`) needs a witness that each loop of the model reaches
finitely many configurations, and the closer of the hidden reach needs a list that covers it.
Asked from every state, both can fail for a model whose reachable states are fine. Here both
are given from the states of an invariant of the validator's frontier (`FrontInv`), and are
shown to have no instance from every state.

* The bag model with `climb`: while the token is at a node other than 1, move it up one node.
  From a world in `Inv` (nodes 0 and 1) the loop goes round at most once (`climbInv`, a
  `LoopInv` relative to `Inv`, closed by the invariant); from a token at node 2 it reaches every
  larger node, so the model has no witness that covers such a world (`no_finModel_climb`) and
  none from every state (`no_finModel_climb_all`). It has `clModel`, a `FinModel` from `Inv`.
* The hidden step `bumpH`, one round of `climb` unobserved. Its reach is finite from a frontier
  in `Inv` (`bump_covers`) and infinite from a token at node 2 (`bump_no_cover`).
* `Inv` is an invariant of the frontier (`cl_frontInv`): every action keeps it (by the proofs
  against the contract, `Prog.soundness`), and so does the hidden step.
* So the validator with no fuel and the closer of the hidden reach answers on every log from a
  frontier in `Inv` (`cl_answers`), its answer is the model's (`cl_exact`), safe is never
  rejected (`cl_safeF_iff`), and no log of a driver that simulates the bag is rejected
  (`cl_attempts`, `flaky_cl`): a loop and hidden steps in one validator. Computed:
  `climb_log_accepted` (the loop goes round), `climb_log_rejected`, `pass_log_rejected_id` and
  `pass_climb_log_accepted` (the hidden step is needed, then a `climb`).
* The same for the reviewer's counterexample, one layer up: a model over `Nat` whose action is
  `while s ≠ 0 do s := s + 1` has no witness from every state (`no_finModel_up`) and has one
  from the state `0` (`upModel`), so the validator answers on every log from `[0]`
  (`up_answers`, `up_exact`), under any handler that lists its outcomes and has no loop.
-/

set_option linter.unusedSectionVars false

namespace Composed.Examples.NetEffect

open Composed.Prog

/-- One round of `climb`: a token at a node other than 1 moves up one node. -/
def climbBody : Unit → Prog Net St Unit (Unit ⊕ Unit) := fun _ =>
  .bind (.act Act.get) fun s =>
    match s.tok with
    | some m =>
      if m = 1 then .act (Act.pure (.inr ()))
      else .bind (.act (Act.set ⟨some (m + 1)⟩)) fun _ => .act (Act.pure (.inl ()))
    | none => .act (Act.pure (.inr ()))

/-- While the token is at a node other than 1, move it up one node. -/
def climb : Prog Net St Unit Unit := .loop climbBody ()

/-- One round of `climb` in the world. -/
abbrev wclimbBody (u : Unit) : Prog Net World Unit (Unit ⊕ Unit) :=
  lift (Lens.fst St (List Nat)) (climbBody u)

/-- What a round of `climb` does, as a weakest precondition: it exits and changes nothing, or
the token was at `m ≠ 1` and is now at `m + 1`. -/
theorem climbBody_wlp (t : St) (n : List Nat) :
    Prog.wlp spec (wclimbBody ()) (fun r w' =>
      match r with
      | .inl _ => ∃ m, t.tok = some m ∧ m ≠ 1 ∧ w' = (⟨some (m + 1)⟩, n)
      | .inr _ => w' = (t, n)) (fun _ _ => False) (t, n) := by
  obtain ⟨tok⟩ := t
  simp only [wclimbBody, climbBody, Prog.lift, Prog.wlp, Act.wlp_zoom, Act.wlp_get, Lens.fst]
  cases tok with
  | none => simp [Prog.lift, Prog.wlp, Act.wlp_zoom, Act.wlp_pure]
  | some m =>
    by_cases hm : m = 1
    · simp [hm, Prog.lift, Prog.wlp, Act.wlp_zoom, Act.wlp_pure]
    · simp [hm, Prog.lift, Prog.wlp, Act.wlp_zoom, Act.wlp_pure, Act.wlp_set]

/-- **A round of `climb` that goes round again moved the token up from a node other than 1.** -/
theorem climb_round {t t' : St} {n n' : List Nat} {tr : List (Event Net)}
    (hr : RunL (Handler.at net bag) (wclimbBody ()) (t, n) tr (.ok (.inl ()) (t', n'))) :
    ∃ m, t.tok = some m ∧ m ≠ 1 ∧ (t', n') = (⟨some (m + 1)⟩, n) :=
  soundness (Handler.refines_at net bag_refines) _ _ _ _ (climbBody_wlp t n) _ (run_of_runL hr)

/-- `climb` keeps the invariant of the token ring. -/
theorem climb_inv (w : World) (hw : Inv w) :
    Prog.wlp spec (inWorld (List Nat) climb) (fun _ => Inv) (fun _ _ => False) w := by
  refine ⟨fun _ => Inv, hw, fun _ w' hI => ?_⟩
  obtain ⟨t, n⟩ := w'
  refine Prog.wlp_mono _ _ ?_ (fun _ _ h => h) (climbBody_wlp t n)
  rintro (_ | _) w'' h
  · obtain ⟨m, hm, hm1, rfl⟩ := h
    refine ⟨fun x hx => ?_, hI.2⟩
    cases hx
    have := hI.1 m hm
    show m + 1 < 2
    omega
  · cases h
    exact hI

/-! ## The model, and its witness from the invariant -/

/-- The actions: `climb`, and `pass` and `deliver`. -/
inductive CLab where
  | climb
  | base (l : Lab)
  deriving DecidableEq

def clacts : CLab → Prog Net St Unit Unit
  | .climb => climb
  | .base l => acts l

/-- The actions in the world. -/
abbrev wcl (l : CLab) : Prog Net World Unit Unit := inWorld (List Nat) (clacts l)

/-- **From a world in `Inv`, `climb` reaches two configurations of the model**: the start, and
the start with the token at node 1. Closed because the token of a world in `Inv` is at node 0
or 1; from a token at node 2 the loop reaches every larger node. -/
def climbInv : LoopInv (Handler.at net bag) Inv wclimbBody () where
  cs w := [((), w), ((), (⟨some 1⟩, w.2))]
  start := fun _ _ => List.mem_cons_self ..
  closed := fun w c a' s' tr hw hc hr => by
    obtain ⟨⟨⟩, t, n⟩ := c
    obtain ⟨t', n'⟩ := s'
    obtain ⟨m, hm, hm1, he⟩ := climb_round hr
    rcases List.mem_cons.1 hc with h | h
    · cases h
      have := hw.1 m hm
      have h0 : m = 0 := by omega
      subst h0
      rw [he]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · cases List.mem_singleton.1 h
      cases hm
      exact absurd rfl hm1

theorem wclimbBody_listed (u : Unit) : Listed (wclimbBody u) :=
  listed_lift _ _ ⟨by simp [Prog.Listed, Act.Listed, Act.get, Act.det], fun s => by
    obtain ⟨tok⟩ := s
    cases tok with
    | none => simp [Prog.Listed, Act.Listed, Act.pure, Act.det]
    | some m =>
      by_cases hm : m = 1 <;>
        simp [hm, Prog.Listed, Act.Listed, Act.set, Act.pure, Act.det]⟩

theorem wclimbBody_noLoop (u : Unit) : NoLoop (wclimbBody u) :=
  noLoop_lift _ _ ⟨by simp [Prog.NoLoop, Act.NoLoop, Act.get, Act.det], fun s => by
    obtain ⟨tok⟩ := s
    cases tok with
    | none => simp [Prog.NoLoop, Act.NoLoop, Act.pure, Act.det]
    | some m =>
      by_cases hm : m = 1 <;>
        simp [hm, Prog.NoLoop, Act.NoLoop, Act.set, Act.pure, Act.det]⟩

/-- A witness on each action of the model, from the worlds in `Inv`. -/
def wcl_rfin : ∀ l, RFin (Handler.at net bag) Inv (wcl l)
  | .climb => .loop (k := wclimbBody) wclimbBody_listed wclimbBody_noLoop climbInv
  | .base l => .plain (wacts_listed l) (bag_searchable.actsNoLoop l)

/-- **The bag model with `climb` is one the validator searches with no fuel from the worlds in
`Inv`.** -/
def clModel : FinModel (Handler.at net bag) wireM netN wcl Inv :=
  FinModel.ofRFin bag_listed (fun β c => Act.noLoop_zoom _ _ (bag_noLoop β c)) wireM netN wcl_rfin

/-- Every action of the model keeps `Inv`, on its logged runs. -/
theorem wcl_inv (l : CLab) (w : World) (tr : List (Event Net)) (a : Unit) (w' : World)
    (hw : Inv w) (hr : RunL (Handler.at net bag) (wcl l) w tr (.ok a w')) : Inv w' := by
  have hs := soundness (Handler.refines_at net bag_refines) (wcl l) (fun _ => Inv)
    (fun _ _ => False) w
  refine hs ?_ _ (run_of_runL hr)
  cases l with
  | climb => exact climb_inv w hw
  | base l =>
    cases l with
    | pass i => exact pass_inv i w hw
    | deliver => exact deliver_inv w hw


/-! ## A hidden step of finite reach from the worlds in `Inv` only -/

/-- One round of `climb`, unobserved: a token at a node other than 1 moves up one node. -/
def bump (w w' : World) : Prop := ∃ m, w.1.tok = some m ∧ m ≠ 1 ∧ w' = (⟨some (m + 1)⟩, w.2)

/-- The hidden step, as one the validator can run. -/
def bumpH : Hidden World where
  rel := bump
  next _ w :=
    match w.1.tok with
    | some m => if m = 1 then [] else [(⟨some (m + 1)⟩, w.2)]
    | none => []
  gave _ _ := false
  mem := Member.dec
  sound := fun {_ w w'} h => by
    obtain ⟨⟨tok⟩, n⟩ := w
    cases tok with
    | none => cases h
    | some m =>
      by_cases hm : m = 1
      · simp [hm] at h
      · simp only [hm, ite_false, List.mem_singleton] at h
        exact ⟨m, rfl, hm, h⟩
  exact := fun {_ w w'} _ ⟨m, hm, hm1, he⟩ => by
    obtain ⟨⟨tok⟩, n⟩ := w
    cases hm
    simp [hm1, he]
  mono := fun _ h => h
  cong := fun he hr => ⟨_, he ▸ hr, rfl⟩

/-- Hidden steps keep `Inv`. -/
theorem bump_inv {w w' : World} (hw : Inv w) (hr : Reach bumpH.rel w w') : Inv w' := by
  induction hr with
  | refl _ => exact hw
  | step h _ ih =>
    obtain ⟨m, hm, hm1, rfl⟩ := h
    refine ih ⟨fun x hx => ?_, hw.2⟩
    cases hx
    have := hw.1 m hm
    show m + 1 < 2
    omega

/-- From a world in `Inv` hidden steps reach the world, or the world with the token at 1. -/
theorem bump_reach {w w' : World} (hw : Inv w) (hr : Reach bumpH.rel w w') :
    w' = w ∨ w' = (⟨some 1⟩, w.2) := by
  induction hr with
  | refl _ => exact Or.inl rfl
  | step h _ ih =>
    obtain ⟨m, hm, hm1, rfl⟩ := h
    have := hw.1 m hm
    have h0 : m = 0 := by omega
    subst h0
    rcases ih ⟨fun x hx => by cases hx; decide, hw.2⟩ with h | h
    · exact Or.inr h
    · exact Or.inr h

/-- A list for the hidden reach of a frontier. Only its length is used. -/
def bumpCov (front : List World) : List World :=
  front.flatMap fun w => [w, (⟨some 1⟩, w.2)]

/-- **The hidden reach of a frontier of worlds in `Inv` is finite.** -/
theorem bump_covers (front : List World) (hf : ∀ w ∈ front, Inv w) :
    bumpH.Covers front (bumpCov front) := fun w hw w' hr =>
  List.mem_flatMap.2 ⟨w, hw, by
    rcases bump_reach (hf w hw) hr with rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩

theorem tok_le_sum {l : List World} {c : World} (h : c ∈ l) :
    (c.1.tok.getD 0) ≤ (l.map fun w => w.1.tok.getD 0).sum := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem bump_far (n : List Nat) : ∀ k, Reach bumpH.rel ((⟨some 2⟩, n) : World) (⟨some (k + 2)⟩, n)
  | 0 => Reach.refl _
  | k + 1 => Reach.trans (bump_far n k)
      (Reach.step ⟨k + 2, rfl, by omega, rfl⟩ (Reach.refl _))

/-- **Not from every frontier**: from a token at node 2 hidden steps reach every larger node,
so no list covers that frontier, and no closer says ok on it (`no_closer_of_infinite`). The
hypothesis of `acheck_answers_closerFin`, a cover of every frontier, has no instance for this
hidden step; that of `acheck_answers_closerFinOn` has `bump_covers`. -/
theorem bump_no_cover (n : List Nat) : ¬ ∃ cs, bumpH.Covers [(⟨some 2⟩, n)] cs := by
  rintro ⟨cs, hc⟩
  have := tok_le_sum (hc _ (List.mem_singleton_self _) _
    (bump_far n ((cs.map fun w => w.1.tok.getD 0).sum)))
  simp only [Option.getD_some] at this
  omega

/-- **`Inv` is an invariant of the validator's frontier**, for this model and hidden step. -/
theorem cl_frontInv : FrontInv Inv (Reach bumpH.rel) (Handler.at net bag) wireM wcl view :=
  FrontInv.ofRunL (fun _ _ hw hr => bump_inv hw hr) fun l w tr a w' hw hr => wcl_inv l w tr a w' hw hr

theorem cl_frontInv_id : FrontInv Inv Eq (Handler.at net bag) wireM wcl view :=
  FrontInv.ofRunL (fun _ _ hw he => he ▸ hw) fun l w tr a w' hw hr => wcl_inv l w tr a w' hw hr

/-! ## The validator answers -/

/-- The closer of the hidden reach says ok on every frontier of worlds in `Inv`. -/
theorem bump_ok (front : List World) (hf : ∀ w ∈ front, Inv w) :
    (bumpH.closerFin 0 bumpCov).ok front = true :=
  Hidden.closerFin_ok Member.dec_complete (bump_covers front hf) fun _ _ => rfl

/-- **The validator with no fuel answers on every log of the model from a frontier in `Inv`,
with any number of hidden steps between entries**: a loop and hidden steps together, each
finite from the worlds in `Inv` and from no other. -/
theorem cl_answers (entries : List (ALine CLab Wire St NetOp)) (front : List World)
    (hf : ∀ w ∈ front, Inv w) :
    ∃ res, acheckF (bumpH.closerFin 0 bumpCov) clModel view front entries = some res :=
  acheckF_answers cl_frontInv bump_ok entries front hf

/-- **And its answer is the model's.** -/
theorem cl_exact {front : List World} {entries : List (ALine CLab Wire St NetOp)}
    {res : AEnd World} (hf : ∀ w ∈ front, Inv w)
    (hv : acheckF (bumpH.closerFin 0 bumpCov) clModel view front entries = some res)
    (o : AState World) :
    res.Has o ↔ ∃ w ∈ front, HSteps (aGap (Reach bumpH.rel))
      (AStep (Handler.at net bag) wireM netN wcl view) (.live w) entries o :=
  acheckF_exact cl_frontInv hf hv o

/-- One attempt of a network driver with state `τ` at an action of the model. -/
abbrev clAttempt {τ : Type} (rc : Recover Net (St × τ) Unit) (h : Handler Net τ Unit) :
    AState (St × τ) → Attempt CLab Wire St NetOp → AState (St × τ) → Prop :=
  AttStep rc (Handler.at (Lens.snd St τ) h) wireM netN (fun l => inWorld τ (clacts l)) (·.1)

/-- **Safe is never rejected**, for every network driver and harness against this model with
hidden steps, from a frontier in `Inv`. -/
theorem cl_safeF_iff {τ : Type} (rc : Recover Net (St × τ) Unit) (h : Handler Net τ Unit)
    (w : St × τ) (front : List World) (hf : ∀ v ∈ front, Inv v) :
    SafeF (clAttempt rc h) (Explains (Reach bumpH.rel) (Handler.at net bag) wireM netN wcl view)
        w (· ∈ front) ↔
      ∀ atts o₁, Steps (clAttempt rc h) (.live w) atts o₁ →
        ∃ res, acheckF (bumpH.closerFin 0 bumpCov) clModel view front (logOf atts) = some res ∧
          res.isRejected = false :=
  safeF_iff_never_rejectedF cl_frontInv bump_ok hf

/-- **No log of a network driver that simulates the bag, failed outcomes included, is
rejected**, and every log is answered, from a start in `Inv`: the driver theorem over attempts
for the model with the loop and the hidden steps. -/
theorem cl_attempts {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) {keep : Unit → Bool} (hf : FSim keep R Eq h) {w : St × τ} {v : World}
    (hR : Prog.World R w v) (hv : Inv v) {atts : List (Attempt CLab Wire St NetOp)}
    {o₁ : AState (St × τ)} (hs : Steps (clAttempt (Recover.world keep) h) (.live w) atts o₁) :
    ∃ res, acheckF (bumpH.closerFin 0 bumpCov) clModel view [v] (logOf atts) = some res ∧
      ∃ o₂, res.Has o₂ ∧ aGap (Prog.World R) o₁ o₂ :=
  acheckF_attempts (hsim_world hh) (fun l => psim_world R (clacts l)) (fun _ _ hR => hR.1)
    (pre_reach bumpH.rel)
    (fun u u' x hRu hsk =>
      let ⟨x', he, hR'⟩ := skip_world_eq hf clacts u u' x hRu hsk
      ⟨x', he ▸ Reach.refl _, hR'⟩)
    cl_frontInv bump_ok hR hv hs

/-- The flaky FIFO, for one. -/
theorem flaky_cl {w : World} (hw : Inv w) {atts : List (Attempt CLab Wire St NetOp)}
    {o₁ : AState World} (hs : Steps (clAttempt (retry _) flakyFifo) (.live w) atts o₁) :
    ∃ res, acheckF (bumpH.closerFin 0 bumpCov) clModel view [w] (logOf atts) = some res ∧
      res.isRejected = false := by
  obtain ⟨res, hres, o₂, hh, -⟩ :=
    cl_attempts flakyFifo_hsim (flakyFifo_fsim _) ⟨rfl, rfl⟩ hw hs
  exact ⟨res, hres, Bool.eq_false_iff.2 fun hrej => AEnd.isRejected_iff.1 hrej o₂ hh⟩

/-! ### Computed -/

/-- `climb` from a token at node 0: the loop goes round once and ends with the token at 1. -/
theorem climb_log_accepted :
    (acheckF Closer.id clModel view [(⟨some 0⟩, [])]
      [.line ⟨.climb, [], some ⟨some 1⟩⟩]).map AEnd.isRejected = some false := by
  decide +kernel

/-- A `climb` that says it left the token at node 0: rejected. -/
theorem climb_log_rejected :
    (acheckF Closer.id clModel view [(⟨some 0⟩, [])]
      [.line ⟨.climb, [], some ⟨some 0⟩⟩]).map AEnd.isRejected = some true := by
  decide +kernel

/-- With no hidden step, a `pass` by node 1 from a token at node 0 is rejected. -/
theorem pass_log_rejected_id :
    (acheckF Closer.id clModel view [(⟨some 0⟩, [])]
      [.line ⟨.base (.pass 1), [.sent 0], none⟩]).map AEnd.isRejected = some true := by
  decide +kernel

/-- **With the hidden step it is accepted**, and then a `climb` that does not go round: the
loop and the closure of the hidden reach in one log. -/
theorem pass_climb_log_accepted :
    (acheckF (bumpH.closerFin 0 bumpCov) clModel view [(⟨some 0⟩, [])]
      [.line ⟨.base (.pass 1), [.sent 0], none⟩, .line ⟨.base .deliver, [.got 0], none⟩,
        .line ⟨.climb, [], some ⟨some 1⟩⟩]).map AEnd.isRejected = some false := by
  decide +kernel

/-- Even with hidden steps, a `climb` cannot leave the token at node 0. -/
theorem climb_log_rejected_hidden :
    (acheckF (bumpH.closerFin 0 bumpCov) clModel view [(⟨some 0⟩, [])]
      [.line ⟨.climb, [], some ⟨some 0⟩⟩]).map AEnd.isRejected = some true := by
  decide +kernel


/-! ## No witness from every state -/

/-- A round of `climb` from a token at a node other than 1. -/
theorem climb_round_run {m : Nat} (hm : m ≠ 1) (n : List Nat) :
    RunL (Handler.at net bag) (wclimbBody ()) ((⟨some m⟩, n) : World) []
      (.ok (.inl ()) (⟨some (m + 1)⟩, n)) := by
  have h₁ : RunL (Handler.at net bag) (.act (Act.zoom (Lens.fst St (List Nat)) Act.get))
      ((⟨some m⟩, n) : World) [] (.ok ⟨some m⟩ (⟨some m⟩, n)) :=
    .act ((Act.run_zoom _ _ _ _).2 ⟨_, Act.run_get.2 rfl, rfl⟩)
  refine RunL.bindOk (tr₁ := []) (tr₂ := []) h₁ ?_
  simp only [hm, ite_false, Prog.lift]
  exact RunL.bindOk (tr₁ := []) (tr₂ := [])
    (.act ((Act.run_zoom _ _ _ _).2 ⟨_, Act.run_set.2 rfl, rfl⟩))
    (.act ((Act.run_zoom _ _ _ _).2 ⟨_, Act.run_pure.2 rfl, rfl⟩))

theorem climb_far (n : List Nat) : ∀ k,
    Act.Reach (fun a => replay (Handler.at net bag) wireM (wclimbBody a))
      ((), (((⟨some 2⟩, n) : World), ([] : List Wire))) ((), ((⟨some (k + 2)⟩, n), []))
  | 0 => .refl
  | k + 1 => .tail (climb_far n k)
      ((run_replay _ _ _ _ _ _).2 ⟨[], [], _, rfl, climb_round_run (by omega) n, rfl⟩)

theorem cfg_le_sum {l : List (Unit × World × List Wire)} {c : Unit × World × List Wire}
    (h : c ∈ l) : (c.2.1.1.tok.getD 0) ≤ (l.map fun c => c.2.1.1.tok.getD 0).sum := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- **No witness covers a world with the token at node 2**: the replay of `climb` reaches
infinitely many configurations from it. So the model has no witness from every state, the
`FinModel` of the global statement, and `clModel` is not such a witness restricted. -/
theorem no_finModel_climb {P : World → Prop} (F : FinModel (Handler.at net bag) wireM netN wcl P)
    (n : List Nat) : ¬ P (⟨some 2⟩, n) := by
  have key : ∀ {x : Act (World × List Wire) Unit Unit},
      Act.FinitaryOn (fun r : World × List Wire => P r.1) x →
      x = Act.loop (fun a => replay (Handler.at net bag) wireM (wclimbBody a)) () →
      ¬ P (⟨some 2⟩, n) := by
    intro x w
    cases w with
    | step h => intro h; cases h
    | bind hx hf hQ => intro h; cases h
    | loop hk cs reach =>
      intro h hp
      cases h
      have := cfg_le_sum (reach ((⟨some 2⟩, n), []) hp _
        (climb_far n ((cs ((⟨some 2⟩, n), [])).map fun c => c.2.1.1.tok.getD 0).sum)).1
      simp only [Option.getD_some] at this
      omega
  exact key (F.line .climb) rfl

theorem no_finModel_climb_all :
    FinModel (Handler.at net bag) wireM netN wcl (fun _ => True) → False :=
  fun F => no_finModel_climb F [] trivial

end Composed.Examples.NetEffect

/-! ## The loop `while s ≠ 0 do s := s + 1` as an action of a model

The counterexample to the global witness, one layer up: a model over the state `Nat` whose
action is `upLoop` (`Examples/DecideFrom.lean`), under any handler. It has no witness from
every state (`no_finModel_up`), and from the state `0`, which every line of the model keeps,
it has one (`upModel`): the validator with no fuel answers on every log from `[0]`, and its
answer is the model's (`up_answers`, `up_exact`). -/

namespace Composed.Examples.DecideFrom

open Composed.Prog

variable {E : Type → Type} {W : Type} [DecidableEq W] {Ob : Type} [DecidableEq Ob] {A : Type}
  [DecidableEq A]

/-- `upLoop` as a program: a loop of steps on the model's own state, with no operation. -/
def upP : Prog E Nat Empty Unit := .loop (fun u => .act (up u)) ()

theorem up_zreach (m : Nat) : ∀ n,
    Act.Reach (fun a => Act.zoom (Lens.fst Nat (List W)) (up a)) ((), (m + 1, ([] : List W)))
      ((), (m + n + 1, []))
  | 0 => .refl
  | n + 1 => .tail (up_zreach m n) ((Act.run_zoom _ _ _ _).2 ⟨_, up_next (m + n), rfl⟩)

theorem le_sum' {l : List (Unit × Nat × List W)} {c : Unit × Nat × List W} (h : c ∈ l) :
    c.2.1 ≤ (l.map (·.2.1)).sum := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- **No witness covers the state `1`**, for any handler, matcher and names. -/
theorem no_finModel_up_one {h : Handler E Nat Empty} {M : Matcher E W} {N : OpName E A}
    {P : Nat → Prop} (F : FinModel h M N (fun _ : Unit => upP (E := E)) P) : ¬ P 1 := by
  have key : ∀ {x : Act (Nat × List W) Empty Unit},
      Act.FinitaryOn (fun r : Nat × List W => P r.1) x →
      x = Act.loop (fun a => Act.zoom (Lens.fst Nat (List W)) (up a)) () → ¬ P 1 := by
    intro x w
    cases w with
    | step h => intro h; cases h
    | bind hx hf hQ => intro h; cases h
    | loop hk cs reach =>
      intro h hp
      cases h
      have := le_sum' (reach (1, []) hp _ (up_zreach 0 (((cs (1, [])).map (·.2.1)).sum))).1
      simp only at this
      omega
  exact key (F.line ()) rfl

/-- **The model has no witness from every state.** -/
theorem no_finModel_up {h : Handler E Nat Empty} {M : Matcher E W} {N : OpName E A} :
    FinModel h M N (fun _ : Unit => upP (E := E)) (fun _ => True) → False :=
  fun F => no_finModel_up_one F trivial

/-- From `0` the loop reaches the one configuration it starts in. -/
def upInv (h : Handler E Nat Empty) : LoopInv h (· = 0) (fun u => Prog.act (up u)) () where
  cs _ := [((), 0)]
  start := fun s hs => by subst hs; exact List.mem_singleton_self _
  closed := fun s c a' s' tr _ hc hr => by
    cases List.mem_singleton.1 hc
    exact absurd (runL_act_iff.1 hr).2 (up_no_next_zero (a', s'))

/-- **And it has one from the state `0`**, under any handler that lists its outcomes and has
no loop. -/
def upModel {h : Handler E Nat Empty} (hl : ∀ β (c : E β), (h β c).Listed)
    (hn : ∀ β (c : E β), (h β c).NoLoop) (M : Matcher E W) (N : OpName E A) :
    FinModel h M N (fun _ : Unit => upP (E := E)) (· = 0) :=
  FinModel.ofRFin hl hn M N fun _ =>
    .loop (k := fun u => Prog.act (up u)) (fun u => (upBody u).listed)
      (fun u => ⟨trivial, fun n => by
        cases n with
        | zero => exact trivial
        | succ m => exact ⟨trivial, fun _ => trivial⟩⟩)
      (upInv h)

/-- Every line of the model keeps the state `0`. -/
theorem up_frontInv {h : Handler E Nat Empty} {M : Matcher E W} {view : Nat → Ob} :
    FrontInv (· = 0) Eq h M (fun _ : Unit => upP (E := E)) view :=
  FrontInv.ofRunL (fun _ _ hs he => he ▸ hs) fun _ s tr a s' hs hr => by
    subst hs
    have hrun : upLoop.Run 0 (.ok a s') := run_of_runL hr
    cases (up_exact_zero.2 _).1 hrun
    rfl

/-- **The validator with no fuel answers on every log of this model from `[0]`.** -/
theorem up_answers {h : Handler E Nat Empty} (hl : ∀ β (c : E β), (h β c).Listed)
    (hn : ∀ β (c : E β), (h β c).NoLoop) (M : Matcher E W) (N : OpName E A) (view : Nat → Ob)
    (entries : List (ALine Unit W Ob A)) :
    ∃ res, acheckF Closer.id (upModel hl hn M N) view [0] entries = some res :=
  acheckF_answers up_frontInv (fun _ _ => rfl) entries [0] fun _ hs => List.mem_singleton.1 hs

/-- **And its answer is the model's.** -/
theorem up_exact {h : Handler E Nat Empty} (hl : ∀ β (c : E β), (h β c).Listed)
    (hn : ∀ β (c : E β), (h β c).NoLoop) (M : Matcher E W) (N : OpName E A) (view : Nat → Ob)
    {entries : List (ALine Unit W Ob A)} {res : AEnd Nat}
    (hv : acheckF Closer.id (upModel hl hn M N) view [0] entries = some res) (o : AState Nat) :
    res.Has o ↔ HSteps (aGap Eq) (AStep h M N (fun _ : Unit => upP (E := E)) view) (.live 0)
      entries o := by
  rw [acheckF_exact up_frontInv (fun _ hs => List.mem_singleton.1 hs) hv o]
  exact ⟨fun ⟨s, hs, hst⟩ => List.mem_singleton.1 hs ▸ hst,
    fun hst => ⟨0, List.mem_singleton_self _, hst⟩⟩

end Composed.Examples.DecideFrom
