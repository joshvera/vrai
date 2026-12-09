import Composed.EffectFrontier
import Composed.Finite

/-!
# Hidden steps of finite reach: the validator answers, with no bound on their number

With failures matched by hidden steps the statement about the validator was the bounded one
(`acheck_attemptsK`): a closure of at most `k` hidden steps, for an execution with at most `k`
failed attempts in a row. `Hd.closer n k` closes under any number of hidden steps and says so
only when the search to depth `k` is saturated (`Hidden.closed`); it was not proved that it
ever is. This file proves when.

* The search behind `Hd.close` (`bfs`, `EffectHidden.lean`) keeps the states it has expanded
  and adds a state once, as far as `Hd.mem` tells. With a complete test (`Member.dec`) a round
  that finds a state adds a new one, so if the states hidden steps reach from the frontier are
  in a list `cs`, the frontier still to expand is empty after `cs.length` rounds
  (`bfs_last_nil`, by the pigeonhole `length_le_of_nodup`). So `Hd.closer n k` says ok for
  every `k ≥ cs.length`, when no search for successors gave up (`Hidden.closed_of_cover`).
* `Hd.closerFin n cov` takes the depth from a list `cov front`, of which only the length is
  used, as `Act.evalF` takes it from a `Bound`. Where `cov front` holds the states hidden steps
  reach from `front` it says ok (`closerFin_ok`) and lists exactly those states
  (`mem_closerFin`): sound and complete against `∃ s ∈ front, Reach Hd.rel s s'`.
* **The boundary.** Some closer for `Reach Hd.rel` says ok on a frontier exactly when the
  states hidden steps reach from it are in a list (`closer_ok_iff_finite`). Where they are in
  none, no closer says ok (`no_closer_of_infinite`), the validator does not answer, and the
  driver theorem is a statement about `Explains` (`attempts_sim`).
* **The validator** answers on every log of a searchable model with `Hd.closerFin n cov`, for a
  `cov` that covers every frontier (`acheck_answers_closerFin`), or only the frontiers of states
  in an invariant `P` of the frontier, from a frontier in `P` (`acheck_answers_closerFinOn`,
  `FrontInv`; `Examples/NetAttemptFrom.lean` has a hidden step whose reach is finite from the
  states the model reaches and from no other), so for such a model safe is
  never rejected (`safeF_iff_never_rejected_fin`), and the log of every execution of a driver
  whose failed attempts are matched by hidden steps is answered and not rejected, with no bound
  on the failed attempts in a row (`attempts_answered_fin`).
* Not covered: an `eqv` other than equality, and a test that is not complete.
-/

set_option linter.unusedSectionVars false

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob] {A : Type} [DecidableEq A]

/-! ## The search stops -/

section Bfs

variable (m : Member σ) (next : σ → List σ)

/-- With nothing to expand the search adds nothing. -/
theorem bfs_nil : ∀ (k : Nat) (seen : List σ), (bfs m next k seen []).2 = []
  | 0, _ => rfl
  | k + 1, seen => bfs_nil k (seen ++ [])

/-- **The search stops.** With a complete test, if every state the search lists is in `cs`,
nothing is left to expand after `cs.length` rounds: a round with something to expand moves at
least one state, not seen before, to the expanded ones. -/
theorem bfs_last_nil (hc : m.Complete) (cs : List σ) : ∀ (k : Nat) (seen front : List σ),
    (seen ++ front).Nodup →
    (∀ t ∈ (bfs m next k seen front).1 ++ (bfs m next k seen front).2, t ∈ cs) →
    cs.length ≤ seen.length + k → (bfs m next k seen front).2 = []
  | 0, seen, front, hn, hsub, hk => by
    have hle := length_le_of_nodup (seen ++ front) cs hn hsub
    rw [List.length_append] at hle
    show front = []
    exact List.eq_nil_of_length_eq_zero (by omega)
  | k + 1, seen, front, hn, hsub, hk => by
    cases front with
    | nil => exact bfs_nil m next (k + 1) seen
    | cons a front =>
      obtain ⟨hn', hd⟩ := m.fresh_nodup hc (seen ++ a :: front) ((a :: front).flatMap next)
      refine bfs_last_nil hc cs k _ _ (List.nodup_append.2 ⟨hn, hn', ?_⟩) hsub ?_
      · rintro x hx y hy rfl
        exact hd x hy hx
      · rw [List.length_append, List.length_cons]
        omega

end Bfs

/-! ## The closure of a finite reach -/

namespace Hidden

variable {Hd : Hidden σ}

/-- **The closure is seen to be saturated where the hidden reach is finite.** The states hidden
steps reach from the frontier are in `cs`, the search for the successors of a state of `cs`
does not give up, and the test is complete. Then the closure to any depth `k ≥ cs.length` is
closed: `Hd.closer n k` says ok on the frontier. -/
theorem closed_of_cover (hc : Hd.mem.Complete) {n k : Nat} {front cs : List σ}
    (hcov : ∀ s ∈ front, ∀ s', Reach Hd.rel s s' → s' ∈ cs)
    (hg : ∀ s ∈ cs, Hd.gave n s = false) (hk : cs.length ≤ k) :
    Hd.closed n k front = true := by
  have hsub : ∀ t ∈ Hd.close n k front, t ∈ cs := fun t ht =>
    let ⟨s, hs, hr⟩ := close_sound ht
    hcov s hs t hr
  have hlast : lastB Hd.mem (Hd.next n) k front = [] :=
    bfs_last_nil Hd.mem (Hd.next n) hc cs k [] _
      (by simpa using (Hd.mem.fresh_nodup hc [] front).1) hsub (by simpa using hk)
  simp only [closed, sure, hlast, List.all_nil, Bool.and_true, List.all_eq_true,
    Bool.not_eq_true']
  exact fun s hs => hg s (hsub s hs)

/-- **Any number of hidden steps, with the depth of the search taken from a list.** `cov front`
is to hold the states hidden steps reach from `front`; only its length is used, as the number
of rounds of the search. Where it holds them the closer says ok (`closerFin_ok`); where it
does not, the closer is still sound, and says ok only if the search is saturated. -/
def closerFin (Hd : Hidden σ) (n : Nat) (cov : List σ → List σ) : Closer σ (Reach Hd.rel) where
  list front := (Hd.closer n (cov front).length).list front
  ok front := (Hd.closer n (cov front).length).ok front
  pre := Hd.mem.pre
  sound := (Hd.closer n _).sound
  exact := (Hd.closer n _).exact

/-- `cs` holds the states hidden steps reach from `front`. -/
def Covers (Hd : Hidden σ) (front cs : List σ) : Prop :=
  ∀ s ∈ front, ∀ s', Reach Hd.rel s s' → s' ∈ cs

/-- **The closer answers where the hidden reach is finite**: `cov front` holds it, and no
search for successors gives up. -/
theorem closerFin_ok (hc : Hd.mem.Complete) {n : Nat} {cov : List σ → List σ} {front : List σ}
    (hcov : Hd.Covers front (cov front)) (hg : ∀ s ∈ cov front, Hd.gave n s = false) :
    (Hd.closerFin n cov).ok front = true :=
  closed_of_cover hc hcov hg (Nat.le_refl _)

/-- **And it lists exactly the states hidden steps reach from the frontier.** -/
theorem mem_closerFin (hc : Hd.mem.Complete) {n : Nat} {cov : List σ → List σ}
    {front : List σ} (hcov : Hd.Covers front (cov front))
    (hg : ∀ s ∈ cov front, Hd.gave n s = false) (s' : σ) :
    s' ∈ (Hd.closerFin n cov).list front ↔ ∃ s ∈ front, Reach Hd.rel s s' :=
  close_exact (closerFin_ok hc hcov hg) s'

/-- **The boundary.** Some closer for any number of hidden steps says ok on a frontier exactly
when the states hidden steps reach from it are in a list. The hidden relation is one whose
search for successors does not give up at fuel `n`, with a complete test. -/
theorem closer_ok_iff_finite (hc : Hd.mem.Complete) {n : Nat} (hg : ∀ s, Hd.gave n s = false)
    (front : List σ) :
    (∃ C : Closer σ (Reach Hd.rel), C.ok front = true) ↔ ∃ cs, Hd.Covers front cs :=
  ⟨fun ⟨C, hok⟩ => ⟨C.list front, fun _ hs _ hr => C.exact' hok hs hr⟩,
    fun ⟨cs, hcov⟩ => ⟨Hd.closer n cs.length,
      closed_of_cover hc hcov (fun s _ => hg s) (Nat.le_refl _)⟩⟩

end Hidden

/-- **No closer answers on an infinite reach**, for any gap: a closer that says ok lists what
the gap reaches. There the driver theorem is about `Explains` only. -/
theorem no_closer_of_infinite {G : σ → σ → Prop} {front : List σ}
    (hinf : ¬ ∃ cs : List σ, ∀ s ∈ front, ∀ s', G s s' → s' ∈ cs) (C : Closer σ G) :
    C.ok front = false :=
  Bool.eq_false_iff.2 fun hok => hinf ⟨C.list front, fun _ hs _ hr => C.exact' hok hs hr⟩

/-! ## The validator -/

section Validator

variable {Hd : Hidden σ} {h : Handler E σ ε} {M : Matcher E W} {N : OpName E A}
  {acts : Lab → Prog E σ ε α} {view : σ → Ob}

/-- **The validator answers on every log of a searchable model, with any number of hidden
steps between entries, from a frontier in an invariant `P`**: `cov` covers the hidden reach of
the frontiers of states in `P`, and no search for successors gives up. Nothing is asked of
`cov` on a frontier the validator cannot meet. No bound on the hidden steps, and no fuel for
them, is chosen. -/
theorem acheck_answers_closerFinOn (hS : Searchable h acts) (hc : Hd.mem.Complete) {q : Nat}
    {cov : List σ → List σ} {P : σ → Prop} (hI : FrontInv P (Reach Hd.rel) h M acts view)
    (hcov : ∀ front, (∀ s ∈ front, P s) → Hd.Covers front (cov front))
    (hg : ∀ s, Hd.gave q s = false) {n : Nat} (entries : List (ALine Lab W Ob A))
    (front : List σ) (hf : ∀ s ∈ front, P s) :
    ∃ res, acheck (Hd.closerFin q cov) n h M N acts view front entries = some res :=
  acheck_answersOn hS hI
    (fun front hf => Hidden.closerFin_ok hc (hcov front hf) fun s _ => hg s) entries front hf

/-- **The validator answers on every log of a searchable model, with any number of hidden
steps between entries**, when `cov` covers every frontier: `acheck_answers_closerFinOn` at
`P = True`. -/
theorem acheck_answers_closerFin (hS : Searchable h acts) (hc : Hd.mem.Complete) {q : Nat}
    {cov : List σ → List σ} (hcov : ∀ front, Hd.Covers front (cov front))
    (hg : ∀ s, Hd.gave q s = false) {n : Nat} (entries : List (ALine Lab W Ob A))
    (front : List σ) :
    ∃ res, acheck (Hd.closerFin q cov) n h M N acts view front entries = some res :=
  acheck_answers_closerFinOn hS hc FrontInv.top (fun front _ => hcov front) hg entries front
    fun _ _ => trivial

/-- **Safe is never rejected, with hidden steps of finite reach from the frontiers in an
invariant.** -/
theorem safeF_iff_never_rejected_finOn {σ₁ : Type} {rc : Recover E σ₁ ε} {h₁ : Handler E σ₁ ε}
    {acts₁ : Lab → Prog E σ₁ ε α} {view₁ : σ₁ → Ob} (hS : Searchable h acts)
    (hc : Hd.mem.Complete) {q : Nat} {cov : List σ → List σ} {P : σ → Prop}
    (hI : FrontInv P (Reach Hd.rel) h M acts view)
    (hcov : ∀ front, (∀ s ∈ front, P s) → Hd.Covers front (cov front))
    (hg : ∀ s, Hd.gave q s = false) {s₁ : σ₁} {front : List σ} (hf : ∀ s ∈ front, P s) :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains (Reach Hd.rel) h M N acts view) s₁
        (· ∈ front) ↔
      ∀ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ →
        ∀ n, ∃ res, acheck (Hd.closerFin q cov) n h M N acts view front (logOf atts) =
          some res ∧ res.isRejected = false :=
  safeF_iff_never_rejected (Hd.closerFin q cov) fun _ entries =>
    acheck_answers_closerFinOn hS hc hI hcov hg entries front hf

/-- **Safe is never rejected, with hidden steps of finite reach.** -/
theorem safeF_iff_never_rejected_fin {σ₁ : Type} {rc : Recover E σ₁ ε} {h₁ : Handler E σ₁ ε}
    {acts₁ : Lab → Prog E σ₁ ε α} {view₁ : σ₁ → Ob} (hS : Searchable h acts)
    (hc : Hd.mem.Complete) {q : Nat} {cov : List σ → List σ}
    (hcov : ∀ front, Hd.Covers front (cov front)) (hg : ∀ s, Hd.gave q s = false) {s₁ : σ₁}
    {front : List σ} :
    SafeF (AttStep rc h₁ M N acts₁ view₁) (Explains (Reach Hd.rel) h M N acts view) s₁
        (· ∈ front) ↔
      ∀ atts o₁, Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁ →
        ∀ n, ∃ res, acheck (Hd.closerFin q cov) n h M N acts view front (logOf atts) =
          some res ∧ res.isRejected = false :=
  safeF_iff_never_rejected_finOn hS hc FrontInv.top (fun front _ => hcov front) hg
    fun _ _ => trivial

/-- **The driver theorem over attempts, about the validator, with no bound on the failed
attempts, from a start in an invariant `P`.** Every failed attempt the harness goes on after
is matched by hidden steps of the model (`hF`), the model is searchable, and the hidden reach
of every frontier of states in `P` is covered. Then the validator with `Hd.closerFin q cov`
answers on the log of every execution, with any fuel, and its answer holds an end related to
the driver's. -/
theorem attempts_answered_finOn {σ₁ : Type} {R : σ₁ → σ → Prop} {h₁ : Handler E σ₁ ε}
    (hh : HSim R h₁ h) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    (ha : ∀ l, PSim R (acts₁ l) (acts l)) {view₁ : σ₁ → Ob}
    (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view s₂) {rc : Recover E σ₁ ε} (N : OpName E A)
    (hF : GapSim R (Skip rc h₁ acts₁) (Reach Hd.rel)) (hS : Searchable h acts)
    (hc : Hd.mem.Complete) {q : Nat} {cov : List σ → List σ} {P : σ → Prop}
    (hI : FrontInv P (Reach Hd.rel) h M acts view)
    (hcov : ∀ front, (∀ s ∈ front, P s) → Hd.Covers front (cov front))
    (hg : ∀ s, Hd.gave q s = false) {s₁ : σ₁} {s₂ : σ} (hR : R s₁ s₂) (hp : P s₂)
    {atts : List (Attempt Lab W Ob A)} {o₁ : AState σ₁}
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) (n : Nat) :
    ∃ res, acheck (Hd.closerFin q cov) n h M N acts view [s₂] (logOf atts) = some res ∧
      ∃ o₂, res.Has o₂ ∧ aGap R o₁ o₂ := by
  obtain ⟨res, hres⟩ := acheck_answers_closerFinOn (M := M) (N := N) (view := view) (n := n) hS
    hc hI hcov hg (logOf atts) [s₂] fun _ hm => List.mem_singleton.1 hm ▸ hp
  exact ⟨res, hres, acheck_attempts hh M ha hv N (pre_reach Hd.rel) hF _ hR hs hres⟩

/-- **The driver theorem over attempts, about the validator, with no bound on the failed
attempts**, when the hidden reach of every frontier is covered: `attempts_answered_finOn` at
`P = True`. -/
theorem attempts_answered_fin {σ₁ : Type} {R : σ₁ → σ → Prop} {h₁ : Handler E σ₁ ε}
    (hh : HSim R h₁ h) (M : Matcher E W) {acts₁ : Lab → Prog E σ₁ ε α}
    (ha : ∀ l, PSim R (acts₁ l) (acts l)) {view₁ : σ₁ → Ob}
    (hv : ∀ s₁ s₂, R s₁ s₂ → view₁ s₁ = view s₂) {rc : Recover E σ₁ ε} (N : OpName E A)
    (hF : GapSim R (Skip rc h₁ acts₁) (Reach Hd.rel)) (hS : Searchable h acts)
    (hc : Hd.mem.Complete) {q : Nat} {cov : List σ → List σ}
    (hcov : ∀ front, Hd.Covers front (cov front)) (hg : ∀ s, Hd.gave q s = false) {s₁ : σ₁}
    {s₂ : σ} (hR : R s₁ s₂) {atts : List (Attempt Lab W Ob A)} {o₁ : AState σ₁}
    (hs : Steps (AttStep rc h₁ M N acts₁ view₁) (.live s₁) atts o₁) (n : Nat) :
    ∃ res, acheck (Hd.closerFin q cov) n h M N acts view [s₂] (logOf atts) = some res ∧
      ∃ o₂, res.Has o₂ ∧ aGap R o₁ o₂ :=
  attempts_answered_finOn hh M ha hv N hF hS hc FrontInv.top (fun front _ => hcov front) hg hR
    trivial hs n

end Validator

end Prog

end Composed
