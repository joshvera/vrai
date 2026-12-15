import Certificate273.IRClosure

/-! Experimental #273. This state layout and predicate slot belong only to
the pinned one_proc export. The certificate is an untrusted list of full IR values. -/

namespace Certificate273
open SpockIR

/-- Singleton total maps on Proc.a. Keep the tags, i64 bounds and nullary
constructor check explicit. Val's BEq alone ignores some type IDs. -/
def fields : Val → Option (Int × Nat × Int)
  | .struct 2 [.int x, .map [(.atom 0 0, .ctor 1 pc [])], .map [(.atom 0 0, .int r)]] =>
    if i64min ≤ x ∧ x ≤ i64max ∧ pc < 3 ∧ i64min ≤ r ∧ r ≤ i64max then some (x, pc, r)
    else none
  | _ => none

def safe (c : Ctx) (x : Val) : Bool :=
  (fields x).isSome && holds (c.predicate 0 x)

/-- Never turn a constraint error into an exclusion. An excluded value
still has to pass the type and invariant check, but need not be expanded. -/
def candidate (c : Ctx) (x : Val) : M Bool → Bool
  | .ok true => true
  | .ok false => safe c x
  | .error _ => false

def initial (c : Ctx) : Bool :=
  match c.initStates with
  | .error _ => false
  | .ok xs => xs.any c.stateOk && xs.all fun x => candidate c x (c.stateIn x)

def atState (c : Ctx) (x : Val) : Bool :=
  c.stateOk x && safe c x &&
    match c.successors x with
    | .error _ => false
    | .ok ys => (!c.prog.model.deadlock || !ys.isEmpty) &&
      ys.all fun y => candidate c y (c.inModel x y)

/-- No assumptions, step properties or terminal exemption in this profile.
The byte pin independently fixes the rest of the request and the program. -/
def check (c : Ctx) (states : List Val) : Bool :=
  let m := c.prog.model
  m.assumptions.isEmpty && m.stepProperties.isEmpty && m.terminal.isNone &&
    m.invariants == [0] && initial c && states.all (atState c) && closure c states

def Good (c : Ctx) (x : Val) : Prop :=
  (fields x).isSome = true ∧ c.predicate 0 x = .ok true

def Covered (c : Ctx) (states : List Val) (x : Val) (r : M Bool) : Prop :=
  (r = .ok true ∧ x ∈ states) ∨ (r = .ok false ∧ Good c x)

structure Checked (c : Ctx) (states : List Val) : Prop where
  closed : closure c states = true
  start : ∃ xs, c.initStates = .ok xs ∧ (∃ x ∈ xs, c.stateIn x = .ok true) ∧
    ∀ x ∈ xs, Covered c states x (c.stateIn x)
  expand : ∀ x ∈ states, c.stateIn x = .ok true ∧ Good c x ∧
    ∃ ys, c.successors x = .ok ys ∧ (c.prog.model.deadlock = true → ys ≠ []) ∧
      ∀ y ∈ ys, Covered c states y (c.inModel x y)

variable {c : Ctx} {states : List Val} {x : Val}

theorem fields_shape {k} (h : fields x = some k) :
    x = .struct 2 [.int k.1, .map [(.atom 0 0, .ctor 1 k.2.1 [])],
      .map [(.atom 0 0, .int k.2.2)]] ∧ k.2.1 < 3 := by
  unfold fields at h
  split at h
  · split at h
    · next hb => cases h; exact ⟨rfl, hb.2.2.1⟩
    · cases h
  · cases h

theorem candidate_sound {r : M Bool} (h : candidate c x r = true)
    (hm : r = .ok true → x ∈ states) : Covered c states x r := by
  unfold candidate at h
  cases r with
  | error _ => cases h
  | ok b =>
    cases b with
    | true => exact Or.inl ⟨rfl, hm rfl⟩
    | false => exact Or.inr ⟨rfl, by simpa [safe, Good, holds_iff] using h⟩

theorem check_sound (h : check c states = true) : Checked c states := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨_, hi⟩, hs⟩, hc⟩ := h
  refine ⟨hc, ?_, ?_⟩
  · unfold initial at hi
    split at hi
    · cases hi
    · next xs hx =>
      simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Ctx.stateOk, holds_iff] at hi
      exact ⟨xs, hx, hi.1, fun x hmem => candidate_sound (hi.2 x hmem)
        (fun h => initial_mem hc ⟨xs, hx, hmem, h⟩)⟩
  · intro x hm
    have ha := hs x hm
    simp only [atState, Bool.and_eq_true, Ctx.stateOk, holds_iff, safe] at ha
    obtain ⟨⟨hin, hg⟩, he⟩ := ha
    refine ⟨hin, hg, ?_⟩
    split at he
    · cases he
    · next ys hy =>
      simp only [Bool.and_eq_true, List.all_eq_true] at he
      refine ⟨ys, hy, ?_, fun y hy' => candidate_sound (he.2 y hy')
        (fun h => successor_mem hc hm ⟨ys, hy, hy', h⟩)⟩
      intro hd hempty
      simp [hd, hempty] at he

theorem Checked.covers (h : Checked c states) (hr : TypedTLA.Reachable (Init c) (Next c) x) :
    x ∈ states := closure_covers h.closed hr

end Certificate273
