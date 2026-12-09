import Composed.Examples.NetAttemptCycle
import Composed.EffectAnswerLoop

/-!
# Example: the validator answers for a model with loops

The bag model with two more actions: `drain`, which delivers until the network says nothing is
in flight, and `spin`, a loop that may go round any number of times, or forever, and does
nothing.

* The model has a witness (`dlModel`, from `RFin`): `drain` reaches finitely many
  configurations of the model, the token it started with or one for a message in flight, and
  the networks over the messages in flight that are no longer (`drainInv`); `spin` reaches one
  (`spinInv`).
* So the validator with no fuel answers on every log of the model, from every frontier
  (`dl_answers`); for every network driver and harness, safe is: every log is answered and not
  rejected (`dl_safeF_iff`); and no log of a driver that simulates the bag, failed outcomes
  included, is rejected (`dl_attempts`). Computed: `drain_log_accepted`, `drain_log_rejected`.
* The validator with fuel gives up on the `drain` line at fuel 0 (`drain_fuel0_none`), and on
  an `spin` line at every fuel, because `spin` can run forever (`spin_never_answered`); the
  validator with no fuel accepts that line (`spin_log_accepted`).
-/

namespace Composed.Examples.NetEffect

open Composed.Prog

/-- Go round any number of times, or forever, and do nothing. -/
def spin : Prog Net St Unit Unit :=
  .loop (fun _ => .act (Act.pick (.list [Sum.inl (), Sum.inr ()]))) ()

/-- The actions: `drain`, `spin`, and `pass` and `deliver`. -/
inductive DLab where
  | drain
  | spin
  | base (l : Lab)
  deriving DecidableEq

def dlacts : DLab → Prog Net St Unit Unit
  | .drain => drain
  | .spin => spin
  | .base l => acts l

/-- The actions in the world. -/
abbrev wdl (l : DLab) : Prog Net World Unit Unit := inWorld (List Nat) (dlacts l)

/-! ## `drain` reaches finitely many configurations -/

/-- One round of `drain`. -/
def drainBody : Unit → Prog Net St Unit (Unit ⊕ Unit) := fun _ =>
  .bind (.op .pending) fun b =>
    if b then .bind deliver fun _ => .act (Act.pure (.inl ()))
    else .act (Act.pure (.inr ()))

theorem drain_eq : drain = .loop drainBody () := rfl

/-- One round of `drain` in the world. -/
abbrev wdrainBody (u : Unit) : Prog Net World Unit (Unit ⊕ Unit) :=
  lift (Lens.fst St (List Nat)) (drainBody u)

theorem mem_words_iff {alph : List Nat} : ∀ {k : Nat} {l : List Nat},
    l ∈ words alph k ↔ l.length = k ∧ ∀ x ∈ l, x ∈ alph
  | 0, l => by
    simp only [words, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ h => nomatch h⟩
    · rintro ⟨hl, -⟩
      exact List.eq_nil_of_length_eq_zero hl
  | k + 1, l => by
    simp only [words, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, l', hl', rfl⟩
      obtain ⟨h1, h2⟩ := mem_words_iff.1 hl'
      refine ⟨by simp [h1], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact h2 y hy
    · rintro ⟨hl, h⟩
      cases l with
      | nil => cases hl
      | cons x l' =>
        exact ⟨x, h x (List.mem_cons_self ..), l', mem_words_iff.2
          ⟨by simpa using hl, fun y hy => h y (List.mem_cons_of_mem _ hy)⟩, rfl⟩

/-- A list that holds the configurations `drain` reaches from `w`: the token of `w` or one for
a message in flight, and a network no longer than that of `w`, over its messages. -/
def drainCs (w : World) : List (Unit × World) :=
  (w.1 :: w.2.map fun d => (⟨some d⟩ : St)).flatMap fun t =>
    (List.range (w.2.length + 1)).flatMap fun k => (words w.2 k).map fun n => ((), (t, n))

theorem mem_drainCs {w : World} {c : Unit × World} :
    c ∈ drainCs w ↔ (c.2.1 = w.1 ∨ ∃ d ∈ w.2, c.2.1 = ⟨some d⟩) ∧
      c.2.2.length ≤ w.2.length ∧ ∀ x ∈ c.2.2, x ∈ w.2 := by
  obtain ⟨⟨⟩, t, n⟩ := c
  simp only [drainCs, List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_range,
    Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨t', ht', k, hk, n', hn', rfl, rfl⟩
    obtain ⟨h1, h2⟩ := mem_words_iff.1 hn'
    refine ⟨?_, by omega, h2⟩
    rcases ht' with rfl | ⟨d, hd, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨d, hd, rfl⟩
  · rintro ⟨ht, hlen, hn⟩
    refine ⟨t, ?_, n.length, by omega, n, mem_words_iff.2 ⟨rfl, hn⟩, rfl, rfl⟩
    rcases ht with rfl | ⟨d, hd, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨d, hd, rfl⟩

/-- **A round of `drain` that goes round again delivered a message in flight.** -/
theorem drain_round {t t' : St} {n n' : List Nat} {tr : List (Event Net)}
    (hr : RunL (Handler.at net bag) (wdrainBody ()) (t, n) tr (.ok (.inl ()) (t', n'))) :
    ∃ d ∈ n, t' = ⟨some d⟩ ∧ n' = n.erase d := by
  rcases runL_bind_iff.1 hr with ⟨b, s₁, tr₁, tr₂, hx, hf, rfl⟩ | ⟨_, _, _, he⟩
  · obtain ⟨-, hx'⟩ := runL_op_iff.1 hx
    obtain ⟨o', ho', he⟩ := (Act.run_zoom _ _ _ _).1 hx'
    cases o' with
    | err _ _ => cases he
    | ok b' n₁ =>
      cases he
      simp [bag, Act.run_bind, Act.run_get, Act.run_pure] at ho'
      have hf' := run_of_runL hf
      cases b with
      | false =>
        simp [Prog.lift, handle, Act.run_zoom, Act.run_pure, Out.mapState] at hf'
      | true =>
        simp [deliver, Prog.lift, handle, Handler.at, bag, Act.run_bind, Act.run_zoom,
          Act.run_get, Act.run_set, Act.run_pure, Act.run_pick, Dom.Mem, Out.mapState, Lens.fst,
          Lens.snd] at hf'
        obtain ⟨_, ⟨-, hn₁⟩, -⟩ := ho'
        have hn₁' : n₁ = n := hn₁
        subst hn₁'
        obtain ⟨d, ⟨x, o', ⟨a, s', ⟨rfl, rfl⟩, a1, ⟨_, x1, hx1, rfl, rfl⟩, rfl⟩, heq⟩, rfl⟩ := hf'
        simp only [Out.ok.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, -, rfl⟩ := heq
        exact ⟨_, hx1, rfl, rfl⟩
  · cases he

/-- **`drain` reaches finitely many configurations of the model.** -/
def drainInv : LoopInv (Handler.at net bag) (fun _ => True) wdrainBody () where
  cs := drainCs
  start := fun _ _ => mem_drainCs.2 ⟨Or.inl rfl, Nat.le_refl _, fun _ h => h⟩
  closed := fun w c a' s' tr _ hc hr => by
    obtain ⟨ht, hlen, hsub⟩ := mem_drainCs.1 hc
    obtain ⟨⟨⟩, t, n⟩ := c
    obtain ⟨t', n'⟩ := s'
    obtain ⟨d, hd, rfl, rfl⟩ := drain_round hr
    refine mem_drainCs.2 ⟨Or.inr ⟨d, hsub d hd, rfl⟩, ?_, fun x hx => ?_⟩
    · exact Nat.le_trans List.length_erase_le hlen
    · exact hsub x (List.mem_of_mem_erase hx)

/-- One round of `spin` in the world. -/
abbrev wspinBody (_ : Unit) : Prog Net World Unit (Unit ⊕ Unit) :=
  .act (Act.zoom (Lens.fst St (List Nat)) (Act.pick (.list [Sum.inl (), Sum.inr ()])))

/-- `spin` reaches the configuration it starts in. -/
def spinInv : LoopInv (Handler.at net bag) (fun _ => True) wspinBody () where
  cs w := [((), w)]
  start := fun _ _ => List.mem_singleton_self _
  closed := fun w c a' s' tr _ hc hr => by
    cases List.mem_singleton.1 hc
    obtain ⟨-, hrun⟩ := runL_act_iff.1 hr
    obtain ⟨o', ho', he⟩ := (Act.run_zoom _ _ _ _).1 hrun
    obtain ⟨x, -, rfl⟩ := Act.run_pick.1 ho'
    cases he
    exact List.mem_singleton_self _

/-! ## The model has a witness -/

theorem wdrainBody_listed (u : Unit) : Listed (wdrainBody u) :=
  listed_lift _ _ ⟨trivial, fun b => by
    cases b <;> simp [deliver, Prog.Listed, Act.Listed, Act.set, Act.pure, Act.det]⟩

theorem wdrainBody_noLoop (u : Unit) : NoLoop (wdrainBody u) :=
  noLoop_lift _ _ ⟨trivial, fun b => by
    cases b <;> simp [deliver, Prog.NoLoop, Act.NoLoop, Act.set, Act.pure, Act.det]⟩

/-- A witness on each action of the model. -/
def wdl_rfin : ∀ l, RFin (Handler.at net bag) (fun _ => True) (wdl l)
  | .drain => .loop (k := wdrainBody) wdrainBody_listed wdrainBody_noLoop drainInv
  | .spin => .loop (k := wspinBody)
      (fun _ => Act.listed_zoom _ _ Act.listed_pick) (fun _ => Act.noLoop_zoom _ _ trivial) spinInv
  | .base l => .plain (wacts_listed l) (bag_searchable.actsNoLoop l)

/-- **The bag model with `drain` and `spin` is one the validator searches with no fuel.** -/
def dlModel : FinModel (Handler.at net bag) wireM netN wdl fun _ => True :=
  FinModel.ofRFin bag_listed (fun β c => Act.noLoop_zoom _ _ (bag_noLoop β c)) wireM netN wdl_rfin

/-! ## The validator answers -/

/-- **The validator with no fuel answers on every log of the model**, from every frontier. -/
theorem dl_answers (entries : List (ALine DLab Wire St NetOp)) (front : List World) :
    ∃ res, acheckF Closer.id dlModel view front entries = some res :=
  acheckF_answers FrontInv.top (fun _ _ => rfl) entries front fun _ _ => trivial

/-- One attempt of a network driver with state `τ` at an action of the model. -/
abbrev dlAttempt {τ : Type} (rc : Recover Net (St × τ) Unit) (h : Handler Net τ Unit) :
    AState (St × τ) → Attempt DLab Wire St NetOp → AState (St × τ) → Prop :=
  AttStep rc (Handler.at (Lens.snd St τ) h) wireM netN (fun l => inWorld τ (dlacts l)) (·.1)

/-- **Safe is never rejected, for every network driver against the model with loops**, under
every harness: the model explains every log of the driver from the frontier exactly when the
validator with no fuel answers on every log of the driver and does not reject it. -/
theorem dl_safeF_iff {τ : Type} (rc : Recover Net (St × τ) Unit) (h : Handler Net τ Unit)
    (w : St × τ) (front : List World) :
    SafeF (dlAttempt rc h) (Explains Eq (Handler.at net bag) wireM netN wdl view) w
        (· ∈ front) ↔
      ∀ atts o₁, Steps (dlAttempt rc h) (.live w) atts o₁ →
        ∃ res, acheckF Closer.id dlModel view front (logOf atts) = some res ∧
          res.isRejected = false :=
  safeF_iff_never_rejectedF FrontInv.top (fun _ _ => rfl) fun _ _ => trivial

/-- **No log of a network driver that simulates the bag, failed outcomes included, is
rejected**, and every log is answered: the driver theorem over attempts for the model with
loops, under the harness that goes on after the errors in `keep`. -/
theorem dl_attempts {τ : Type} {R : τ → List Nat → Prop} {h : Handler Net τ Unit}
    (hh : HSim R h bag) {keep : Unit → Bool} (hf : FSim keep R Eq h) {w : St × τ} {v : World}
    (hR : Prog.World R w v) {atts : List (Attempt DLab Wire St NetOp)} {o₁ : AState (St × τ)}
    (hs : Steps (dlAttempt (Recover.world keep) h) (.live w) atts o₁) :
    ∃ res, acheckF Closer.id dlModel view [v] (logOf atts) = some res ∧
      ∃ o₂, res.Has o₂ ∧ aGap (Prog.World R) o₁ o₂ :=
  acheckF_attempts (hsim_world hh) (fun l => psim_world R (dlacts l)) (fun _ _ hR => hR.1)
    Pre.eq (skip_world_eq hf dlacts) FrontInv.top (fun _ _ => rfl) hR trivial hs

/-- The flaky FIFO, for one: every log of it with `drain` and `spin` lines is answered and not
rejected. -/
theorem flaky_dl {w : World} {atts : List (Attempt DLab Wire St NetOp)} {o₁ : AState World}
    (hs : Steps (dlAttempt (retry _) flakyFifo) (.live w) atts o₁) :
    ∃ res, acheckF Closer.id dlModel view [w] (logOf atts) = some res ∧
      res.isRejected = false := by
  obtain ⟨res, hres, o₂, hh, -⟩ := dl_attempts flakyFifo_hsim (flakyFifo_fsim _) ⟨rfl, rfl⟩ hs
  exact ⟨res, hres, Bool.eq_false_iff.2 fun hrej => AEnd.isRejected_iff.1 hrej o₂ hh⟩

/-! ### Computed -/

/-- A `drain` of two messages: accepted. -/
theorem drain_log_accepted :
    (acheckF Closer.id dlModel view [(⟨none⟩, [0, 1])]
      [.line ⟨.drain, [.pending true, .got 0, .pending true, .got 1, .pending false],
        none⟩]).map AEnd.isRejected = some false := by
  decide +kernel

/-- A `drain` that says nothing is in flight while two messages are: rejected. -/
theorem drain_log_rejected :
    (acheckF Closer.id dlModel view [(⟨none⟩, [0, 1])]
      [.line ⟨.drain, [.pending false], none⟩]).map AEnd.isRejected = some true := by
  decide +kernel

/-- The validator with fuel gives up on the first of these at fuel 0. -/
theorem drain_fuel0_none :
    acheck Closer.id 0 (Handler.at net bag) wireM netN wdl view [(⟨none⟩, [0, 1])]
      [.line ⟨.drain, [.pending true, .got 0, .pending true, .got 1, .pending false],
        none⟩] = none := by
  decide +kernel

/-- `spin` can run forever. -/
theorem spin_diverges :
    (replay (Handler.at net bag) wireM (wdl .spin)).Diverges (((⟨none⟩, []) : World), []) :=
  (Act.diverges_iff_evalFOn (dlModel.line .spin) trivial).2 (by decide +kernel)

/-- **The validator with fuel never answers on a `spin` line**: the search gives up at every
fuel, because `spin` can run forever. Every statement of the form "when `acheck` answers" is
empty for this log. -/
theorem spin_never_answered (n : Nat) :
    acheck Closer.id n (Handler.at net bag) wireM netN wdl view [(⟨none⟩, [])]
      [.line ⟨.spin, [], none⟩] = none := by
  have hl : Listed (wdl .spin) := fun _ => Act.listed_zoom _ _ Act.listed_pick
  have hg : gaveUp n (Handler.at net bag) wireM (wdl .spin) (⟨none⟩, []) [] = true :=
    List.any_eq_true.2
      ⟨none, (Act.diverges_iff_eval (listed_replay wireM bag_listed hl)).1 spin_diverges n, rfl⟩
  simp [acheck, acheckBy, Search.fuel, exhaustive, Closer.id, hg]

/-- **The validator with no fuel answers on it, and accepts**: the line has a run, the one
that goes round no more. -/
theorem spin_log_accepted :
    (acheckF Closer.id dlModel view [(⟨none⟩, [])] [.line ⟨.spin, [], none⟩]).map
      AEnd.isRejected = some false := by
  decide +kernel

end Composed.Examples.NetEffect
