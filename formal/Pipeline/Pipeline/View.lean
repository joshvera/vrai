import Pipeline.Tree
import TypedTLA.Temporal

/-!
# A system as the checks read it

The liveness and refinement checks do not depend on what a state is. They read a system
through a `View X`: a comparison on the representations `X` of its states, and the lists of
initial states, of successors, and of successors by each fairness action. An answer `none` is
an evaluation error, and a check fails on it.

`View.Sound` says what the lists mean for a system with states `S`, initial states `I` and
steps `N`, where a state `s` that satisfies `C` is represented by `enc s`: each list holds
exactly the encodings of the states it stands for (`Lists`), and `enc` is injective on `C`.
The checks are proved once from it (`Pipeline/Live.lean`, `Pipeline/Refine.lean`). Typed TLA
values are the view with `enc` the identity (`Model.view`); IR values are the view of a
lowered program's context, with `enc` the encoding and `C` canonicity (`Pipeline/IR/Live.lean`).
-/

namespace Pipeline

open TypedTLA

/-- An action as a check reads it: the successors of a state, or an error. -/
abbrev Succ (X : Type) := X → Option (List X)

/-- A system on representations `X` of its states. -/
structure View (X : Type) where
  cmp : X → X → Ordering
  init : Option (List X)
  next : Succ X
  /-- The fairness conditions: whether strong, and the action. -/
  fair : List (Bool × Succ X)

/-- An oracle's `some true`. -/
def yes : Option Bool → Bool
  | some true => true
  | _ => false

/-- An oracle's `some false`. -/
def no : Option Bool → Bool
  | some false => true
  | _ => false

/-- Every answer, or `none` if one is. -/
def allOk {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: r => match allOk r with
    | some l => some (a :: l)
    | none => none

theorem allOk_some {α : Type} : ∀ {os : List (Option α)} {l : List α}, allOk os = some l →
    l.length = os.length ∧ ∀ (i : Nat) o, os[i]? = some o → ∃ a, o = some a ∧ l[i]? = some a
  | [], l, h => by cases h; exact ⟨rfl, fun i o h => by simp at h⟩
  | none :: _, _, h => by cases h
  | some a :: r, l, h => by
    simp only [allOk] at h
    split at h
    · next l' hl' =>
      cases h
      obtain ⟨h1, h2⟩ := allOk_some hl'
      refine ⟨by simp [h1], fun i o hi => ?_⟩
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; exact ⟨a, hi.symm, rfl⟩
      | succ i => simpa using h2 i o (by simpa using hi)
    · cases h

/-! ## What a view means -/

section Sound
variable {S X : Type}

/-- `l` lists the states of `P`: each is canonical with its encoding in `l`, and each element
of `l` is the encoding of one. -/
def Lists (enc : S → X) (C P : S → Prop) (l : List X) : Prop :=
  (∀ s, P s → C s ∧ enc s ∈ l) ∧ ∀ w ∈ l, ∃ s, P s ∧ enc s = w

/-- `o` answers with the successors of the action `act`. -/
def ActSound (enc : S → X) (C : S → Prop) (act : S → S → Prop) (o : Succ X) : Prop :=
  ∀ s l, C s → o (enc s) = some l → Lists enc C (act s) l

/-- `p` answers with the truth of `P`. -/
def PredSound (enc : S → X) (C P : S → Prop) (p : X → Option Bool) : Prop :=
  ∀ s b, C s → p (enc s) = some b → (P s ↔ b = true)

/-- **What a view means**, without its fairness conditions. -/
structure View.Sound (V : View X) (enc : S → X) (C I : S → Prop) (N : S → S → Prop) : Prop where
  cmp : Exact V.cmp
  inj : ∀ s s', C s → C s' → enc s = enc s' → s = s'
  init : ∀ l, V.init = some l → Lists enc C I l
  next : ActSound enc C N V.next

/-- The checked set `T` holds the encodings of the initial states and of the successors of the
states it holds, all canonical. A closure check (`checkTree`, `checkIR`) establishes it. -/
structure Closed (enc : S → X) (C I : S → Prop) (N : S → S → Prop) (T : X → Prop) : Prop where
  init : ∀ s, I s → C s ∧ T (enc s)
  step : ∀ s s', C s → T (enc s) → N s s' → C s' ∧ T (enc s')

theorem Closed.reach {enc : S → X} {C I : S → Prop} {N : S → S → Prop} {T : X → Prop}
    (h : Closed enc C I N T) {s : S} (hs : Reachable I N s) : C s ∧ T (enc s) := by
  induction hs with
  | init hi => exact h.init _ hi
  | step _ hstep ih =>
    rcases hstep with hn | rfl
    · exact h.step _ _ ih.1 ih.2 hn
    · exact ih

end Sound

namespace View

variable {X : Type} (V : View X)

/-- Equality of representations. -/
def eq (x y : X) : Bool := eqBy V.cmp x y

/-- Some element of `l`, the successors of `x` by an action, is not `x`. -/
def enabledIn (l : List X) (x : X) : Bool := l.any fun y => !V.eq y x

/-- The state-changing successors of `x`. -/
def moves (x : X) : Option (List X) :=
  match V.next x with
  | some l => some (l.filter fun y => !V.eq y x)
  | none => none

end View

section Lists
variable {S X : Type} {V : View X} {enc : S → X} {C I : S → Prop} {N : S → S → Prop}

theorem View.Sound.eq_iff (hV : V.Sound enc C I N) {x y : X} : V.eq x y = true ↔ x = y :=
  eqBy_iff hV.cmp

theorem View.Sound.mem_iff (hV : V.Sound enc C I N) {x : X} {l : List X} :
    memBy V.cmp x l = true ↔ x ∈ l := memBy_iff hV.cmp

/-- An element of a list of an action's successors is the encoding of a canonical one. -/
theorem Lists.dec {P : S → Prop} {l : List X} (h : Lists enc C P l) {w : X} (hw : w ∈ l) :
    ∃ s, P s ∧ C s ∧ enc s = w := by
  obtain ⟨s, hs, rfl⟩ := h.2 w hw
  exact ⟨s, hs, (h.1 s hs).1, rfl⟩

/-- Membership in a list of an action's successors is a step of the action. -/
theorem Lists.mem (hV : V.Sound enc C I N) {P : S → Prop} {l : List X} (h : Lists enc C P l)
    {s : S} (hs : C s) : memBy V.cmp (enc s) l = true ↔ P s := by
  rw [hV.mem_iff]
  refine ⟨fun hm => ?_, fun hp => (h.1 s hp).2⟩
  obtain ⟨s', hp, hc, he⟩ := h.dec hm
  exact hV.inj s' s hc hs he ▸ hp

/-- A list of an action's successors holds another state exactly when the action is enabled. -/
theorem Lists.enabled (hV : V.Sound enc C I N) {act : S → S → Prop} {s : S} {l : List X}
    (h : Lists enc C (act s) l) (hs : C s) :
    V.enabledIn l (enc s) = true ↔ Enabled act s := by
  simp only [View.enabledIn, List.any_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨w, hw, hne⟩
    obtain ⟨s', hp, -, rfl⟩ := h.dec hw
    exact ⟨s', hp, fun e => by rw [e, hV.eq_iff.2 rfl] at hne; cases hne⟩
  · rintro ⟨s', hp, hne⟩
    exact ⟨enc s', (h.1 s' hp).2, Bool.eq_false_iff.2 fun e =>
      hne (hV.inj s' s (h.1 s' hp).1 hs (hV.eq_iff.1 e))⟩

/-- The moves of a state are its state-changing successors. -/
theorem View.Sound.moves (hV : V.Sound enc C I N) {s : S} (hs : C s) {ms : List X}
    (h : V.moves (enc s) = some ms) :
    (∀ s', N s s' → s' ≠ s → C s' ∧ enc s' ∈ ms) ∧
      ∀ w ∈ ms, ∃ s', N s s' ∧ s' ≠ s ∧ C s' ∧ enc s' = w := by
  unfold View.moves at h
  split at h
  · next l hl =>
    cases h
    have hL := hV.next s l hs hl
    refine ⟨fun s' hn hne => ⟨(hL.1 s' hn).1, List.mem_filter.2 ⟨(hL.1 s' hn).2, ?_⟩⟩,
      fun w hw => ?_⟩
    · simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.2 fun e => hne (hV.inj s' s (hL.1 s' hn).1 hs (hV.eq_iff.1 e))
    · obtain ⟨hw, hne⟩ := List.mem_filter.1 hw
      obtain ⟨s', hn, hc, rfl⟩ := hL.dec hw
      exact ⟨s', hn, (fun e => by rw [e, hV.eq_iff.2 rfl] at hne; cases hne), hc, rfl⟩
  · cases h

end Lists

end Pipeline
