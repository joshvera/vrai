import Composed.EffectAbort
import Composed.EffectCommit

/-!
# When the validator answers

`acheck` returns `none` when a closure is not exact or a search gave up, and every theorem about
its verdict has the hypothesis that it answered. This file discharges that hypothesis for a
class of models, so that those theorems are not vacuous there.

* A model is `Searchable` when its handlers and actions list their outcomes and have no loop.
  The search for a line of such a model never gives up, with any fuel (`gaveUp_searchable`,
  from `Act.eval_noLoop`), nor does the search for a partial line: the interruptible action of
  a program without loops has none (`noLoop_cut`).
* **The validator answers on every log** of a searchable model, from every frontier and with
  any fuel, when its closer is exact on every frontier (`acheck_answers`). `Closer.id` is
  (`acheck_answers_id`), and so is the bounded closer `Hd.closerK n k` of a hidden relation
  whose successors are listed (`acheck_answers_closerK`).
* Models with loops are in `EffectAnswerLoop.lean`: there the validator searches with
  `Act.evalF` and no fuel (`acheckF`), and answers on every log, also where a loop of the model
  can run forever. For `acheck` itself, with loop fuel, one fuel for a whole log is not proved,
  and where a loop can diverge there is none (`spin_never_answered` in
  `Examples/NetAttemptLoop.lean`).
-/

namespace Composed

namespace Prog

variable {E : Type → Type} {σ ε α : Type} {W : Type} [DecidableEq W] {Lab Ob : Type}
  [DecidableEq Ob] {A : Type} [DecidableEq A]

/-- The program has no loop, of its own or in a step-layer part. -/
def NoLoop : {α : Type} → Prog E σ ε α → Prop
  | _, .act x => x.NoLoop
  | _, .op _ => True
  | _, .bind x f => NoLoop x ∧ ∀ a, NoLoop (f a)
  | _, .loop _ _ => False

theorem noLoop_handle {h : Handler E σ ε} (hh : ∀ β (c : E β), (h β c).NoLoop) :
    ∀ {α : Type} (x : Prog E σ ε α), NoLoop x → (handle h x).NoLoop
  | _, .act _, hn => hn
  | _, .op c, _ => hh _ c
  | _, .bind x f, hn => ⟨noLoop_handle hh x hn.1, fun a => noLoop_handle hh (f a) (hn.2 a)⟩
  | _, .loop _ _, hn => hn.elim

/-- Running through a lens adds no loop. -/
theorem noLoop_lift {ρ : Type} (L : Lens ρ σ) : ∀ {α : Type} (x : Prog E σ ε α), NoLoop x →
    NoLoop (lift L x)
  | _, .act x, hn => Act.noLoop_zoom L x hn
  | _, .op _, _ => trivial
  | _, .bind x f, hn => ⟨noLoop_lift L x hn.1, fun a => noLoop_lift L (f a) (hn.2 a)⟩
  | _, .loop _ _, hn => hn.elim

theorem noLoop_replay {h : Handler E σ ε} (M : Matcher E W)
    (hh : ∀ β (c : E β), (h β c).NoLoop) {x : Prog E σ ε α} (hx : NoLoop x) :
    (replay h M x).NoLoop :=
  noLoop_handle (fun β c => by
      show Act.NoLoop (Act.bind _ _)
      exact ⟨Act.noLoop_zoom _ _ (hh β c), fun _ => trivial⟩) _
    (noLoop_lift (Lens.fst σ (List W)) x hx)

/-- The interruptible action of a program without loops has none. -/
theorem noLoop_cut (stop : (β : Type) → E β → Bool) :
    ∀ {α : Type} (x : Prog E σ ε α), NoLoop x → NoLoop (cutP stop x)
  | _, .act _, hn => ⟨hn, fun _ => trivial⟩
  | _, .op _, _ => ⟨trivial, fun go => by
      cases go
      · exact trivial
      · exact ⟨trivial, fun _ => trivial⟩⟩
  | _, .bind x f, hn => And.intro (noLoop_cut stop x hn.1) fun r => by
      cases r with
      | none => exact trivial
      | some a => exact noLoop_cut stop (f a) (hn.2 a)
  | _, .loop _ _, hn => hn.elim

theorem noLoop_stopP (stop : (β : Type) → E β → Bool) {x : Prog E σ ε α} (hn : NoLoop x) :
    NoLoop (stopP stop x) :=
  ⟨noLoop_cut stop x hn, fun _ => trivial⟩

/-- **A model the validator can search without giving up**: its handlers and its actions list
their outcomes and have no loop. -/
structure Searchable (h : Handler E σ ε) (acts : Lab → Prog E σ ε α) : Prop where
  handlerListed : ∀ β (c : E β), (h β c).Listed
  handlerNoLoop : ∀ β (c : E β), (h β c).NoLoop
  actsListed : ∀ l, Listed (acts l)
  actsNoLoop : ∀ l, NoLoop (acts l)

section Answers

variable {h : Handler E σ ε} {M : Matcher E W} {N : OpName E A} {acts : Lab → Prog E σ ε α}
  {view : σ → Ob} {n : Nat}

/-- The search for a line of a listed program without loops, under such handlers, never gives
up. -/
theorem gaveUp_noLoop (hl : ∀ β (c : E β), (h β c).Listed) (hn : ∀ β (c : E β), (h β c).NoLoop)
    {γ : Type} {x : Prog E σ ε γ} (hxl : Listed x) (hxn : NoLoop x) (s : σ) (w : List W) :
    gaveUp n h M x s w = false :=
  Bool.eq_false_iff.2 fun hany => by
    obtain ⟨o, ho, hnone⟩ := List.any_eq_true.1 hany
    cases o with
    | some _ => cases hnone
    | none =>
      exact Act.eval_noLoop n _ (listed_replay M hl hxl) (noLoop_replay M hn hxn) (s, w) ho

variable (hS : Searchable h acts)

include hS

theorem gaveUp_searchable (l : Lab) (s : σ) (w : List W) :
    gaveUp n h M (acts l) s w = false :=
  gaveUp_noLoop hS.handlerListed hS.handlerNoLoop (hS.actsListed l) (hS.actsNoLoop l) s w

/-- No line search gives up, from any frontier. -/
theorem exhaustive_searchable : ∀ (lines : List (Line Lab W Ob)) (front : List σ),
    exhaustive n h M acts view front lines = true
  | [], _ => rfl
  | ln :: lines, front => by
    simp only [exhaustive, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    exact ⟨fun s _ => gaveUp_searchable hS ln.lab s ln.ops, exhaustive_searchable lines _⟩

/-- The plain verdict answers on every log of lines. -/
theorem verdict_answers (front : List σ) (lines : List (Line Lab W Ob)) :
    ∃ ends, verdict n h M acts view front lines = some ends :=
  ⟨_, by rw [verdict, ite_eq_left (exhaustive_searchable hS lines front)]⟩

omit hS in
theorem runsOk_answers (hl : ∀ β (c : E β), (h β c).Listed)
    (hn : ∀ β (c : E β), (h β c).NoLoop) {γ : Type} {x : Prog E σ ε γ} (hxl : Listed x)
    (hxn : NoLoop x) (front : List σ) (ops : List W) : ∃ b, runsOk n h M x front ops = some b :=
  ⟨_, by
    rw [runsOk, ite_eq_left]
    simp only [List.all_eq_true, Bool.not_eq_true']
    exact fun s _ => gaveUp_noLoop hl hn hxl hxn s ops⟩

/-- The search for a partial line answers. -/
theorem abortOk_answers (front : List σ) (lab : Lab) (ops : List W) (a : Option A) :
    ∃ b, abortOk n h M N acts front lab ops a = some b := by
  cases a with
  | some a =>
    exact runsOk_answers hS.handlerListed hS.handlerNoLoop
      (listed_stopP (N.is a) (hS.actsListed lab)) (noLoop_stopP (N.is a) (hS.actsNoLoop lab))
      front ops
  | none =>
    simp only [abortOk]
    split
    · exact ⟨false, rfl⟩
    · exact runsOk_answers hS.handlerListed hS.handlerNoLoop (hS.actsListed lab)
        (hS.actsNoLoop lab) front ops

/-- The searches with fuel answer from every frontier, for a searchable model. -/
theorem fuel_answers (P : σ → Prop) : (Search.fuel n h M N acts view).AnswersOn P where
  line front ln _ :=
    ⟨_, by simp only [Search.fuel]; rw [ite_eq_left (exhaustive_searchable hS [ln] front)]⟩
  abort front lab ops a _ := abortOk_answers hS front lab ops a

/-- **The validator answers on every log of a searchable model from a frontier in an invariant
`P`**, with any fuel, when its closer says ok on the frontiers of states in `P`. Nothing is
asked of the closer on other frontiers. -/
theorem acheck_answersOn {G : σ → σ → Prop} {C : Closer σ G} {P : σ → Prop}
    (hI : FrontInv P G h M acts view) (hok : ∀ front, (∀ s ∈ front, P s) → C.ok front = true)
    (entries : List (ALine Lab W Ob A)) (front : List σ) (hf : ∀ s ∈ front, P s) :
    ∃ res, acheck C n h M N acts view front entries = some res :=
  acheckBy_answersOn (Search.fuel_exact.on P) hI (fuel_answers hS P) hok entries front hf

/-- **The validator answers on every log of a searchable model**, from every frontier and with
any fuel, when its closer is exact on every frontier: `acheck_answersOn` at `P = True`. -/
theorem acheck_answers {G : σ → σ → Prop} {C : Closer σ G} (hok : ∀ front, C.ok front = true)
    (entries : List (ALine Lab W Ob A)) (front : List σ) :
    ∃ res, acheck C n h M N acts view front entries = some res :=
  acheck_answersOn hS FrontInv.top (fun front _ => hok front) entries front fun _ _ => trivial

/-- With no hidden steps the validator answers. -/
theorem acheck_answers_id (entries : List (ALine Lab W Ob A)) (front : List σ) :
    ∃ res, acheck Closer.id n h M N acts view front entries = some res :=
  acheck_answers hS (fun _ => rfl) entries front

/-- With at most `k` hidden steps between entries the validator answers, for a hidden relation
whose search for successors never gives up. -/
theorem acheck_answers_closerK {Hd : Hidden σ} (hg : ∀ m s, Hd.gave m s = false) (m k : Nat)
    (entries : List (ALine Lab W Ob A)) (front : List σ) :
    ∃ res, acheck (Hd.closerK m k) n h M N acts view front entries = some res :=
  acheck_answers hS (fun front => by
    show Hd.sure m k front = true
    simp [Hidden.sure, hg]) entries front

end Answers

end Prog

end Composed
