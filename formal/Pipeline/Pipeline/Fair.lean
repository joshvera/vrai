import Pipeline.Live

/-!
# Fair behaviours leave a region: weak and strong fairness on the `Rep` pattern

`fair_exit` is the one liveness theorem under per-action fairness. A system has steps `N` and
fairness conditions `fair`, each weak or strong, on an action. A behaviour that is fair cannot,
from some point on, stay among the states `U`, take only `Edge` steps and still visit `Rec`
infinitely often, when the checked set carries an `ExitRep`.

**The criterion.** Each checked `x` has a rank, a non-empty list of naturals of length at most
`depth`. A prefix of a rank is a class, and `tag` gives each class a fairness condition or
`dead`. Along an `Edge` step between `U` states no position of the rank rises below an equal
prefix (`NoUp`), and a step of the action that a class of `x` is tagged with leaves that class.
At `x`, each prefix `q` of its rank is one of:

* the whole rank, tagged `dead`: `Rec` fails at `x`;
* the whole rank, tagged with a condition whose action is enabled at `x`;
* a proper prefix, tagged with a *strong* condition whose action is not enabled at `x`.

So a class tagged with a weak condition has that action enabled throughout and loses every
step of it: weak fairness forbids staying. A class tagged with a strong condition loses every
step of its action, so strong fairness forces the action to be disabled from some point on:
the behaviour then stays among the states whose rank is longer, where the next position of the
rank decides. This is the recursion of fair-cycle detection for Streett conditions (strongly
connected components, then components again without the states that enable an untaken strong
action), flattened into a rank that is checked state by state. Ranks alone do not handle
strong fairness; the classes and their nesting do.

`stab_rep` and `leadsTo_rep` are the case of one weak condition on `N`.
-/

namespace Pipeline

open TypedTLA

/-- A fairness condition on an action: weak or strong. -/
structure FairOn (S : Type) where
  strong : Bool
  act : S → S → Prop

/-- The condition holds on a behaviour: `SF(act)` or `WF(act)`. -/
def FairOn.Holds {S : Type} (a : FairOn S) (σ : Behavior S) : Prop :=
  if a.strong = true then StrongFair a.act σ else WeakFair a.act σ

/-- What discharges a class: nothing recurs in it, or fairness condition `i` empties it. -/
inductive Tag where
  | dead
  | fair (i : Nat)
  deriving DecidableEq, Repr

/-- No position of `a` is above `b`'s below an equal prefix. -/
def NoUp (a b : List Nat) : Prop :=
  ∀ d u v, a.take d = b.take d → a[d]? = some u → b[d]? = some v → u ≤ v

/-- What holds of the class of `x` at level `d`, where `x` has rank `r` and represents `s`. -/
def LevelOK {S : Type} (fair : List (FairOn S)) (Rec : S → Prop) (tag : List Nat → Tag)
    (r : List Nat) (s : S) (d : Nat) : Prop :=
  match tag (r.take (d + 1)) with
  | .dead => d + 1 = r.length ∧ ¬ Rec s
  | .fair i => ∃ a, fair[i]? = some a ∧
      (if d + 1 = r.length then Enabled a.act s else a.strong = true ∧ ¬ Enabled a.act s)

/-- The criterion of `fair_exit`, on a checked set `T` of representations. -/
structure ExitRep {S X : Type} (N : S → S → Prop) (fair : List (FairOn S))
    (U Rec : S → Prop) (Edge : S → S → Prop) (R : S → X → Prop) (T : X → Prop) where
  depth : Nat
  rk : X → List Nat
  tag : List Nat → Tag
  level : ∀ s x, R s x → T x → U s →
    0 < (rk x).length ∧ (rk x).length ≤ depth ∧
      ∀ d, d < (rk x).length → LevelOK fair Rec tag (rk x) s d
  step : ∀ s x s', R s x → T x → U s → U s' → N s s' → s' ≠ s → Edge s s' →
    ∃ x', R s' x' ∧ T x' ∧ NoUp (rk x') (rk x) ∧
      ∀ d i a, d < (rk x).length → tag ((rk x).take (d + 1)) = .fair i → fair[i]? = some a →
        a.act s s' → (rk x').take (d + 1) ≠ (rk x).take (d + 1)

/-- A sequence of naturals that never increases is constant from some point on. -/
theorem mono_const (c : Nat → Nat) (hm : ∀ j, c (j + 1) ≤ c j) :
    ∃ j1, ∀ j, j1 ≤ j → c j = c j1 := by
  obtain ⟨j1, h1⟩ := mono_fin c (fun j => c (j + 1) < c j) hm (fun _ h => h)
  refine ⟨j1, fun j hj => ?_⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction e with
  | zero => rfl
  | succ e ih =>
    have := h1 (j1 + e) (by omega); have := hm (j1 + e)
    rw [show j1 + (e + 1) = j1 + e + 1 from rfl, ← ih (by omega)]; omega

theorem take_succ_eq {a b : List Nat} {d : Nat} (h : a.take d = b.take d)
    (ha : d < a.length) (hb : d < b.length) (he : a[d] = b[d]) :
    a.take (d + 1) = b.take (d + 1) := by
  rw [List.take_add_one, List.take_add_one, h, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb, he]

theorem take_of_take_succ {a b : List Nat} {d : Nat} (h : a.take (d + 1) = b.take (d + 1)) :
    a.take d = b.take d := by
  have := congrArg (List.take d) h
  simpa [List.take_take, Nat.min_eq_left (Nat.le_succ d)] using this

/-- **Fair behaviours leave.** With an `ExitRep`, no behaviour that satisfies every fairness
condition stays in `U` on `Edge` steps from `k0` on while visiting `Rec` infinitely often. -/
theorem fair_exit {S X : Type} {N : S → S → Prop} {fair : List (FairOn S)}
    {U Rec : S → Prop} {Edge : S → S → Prop} {R : S → X → Prop} {T : X → Prop}
    (E : ExitRep N fair U Rec Edge R T)
    (σ : Behavior S) (hN : NextOrStutter N σ) (hF : ∀ a ∈ fair, a.Holds σ)
    (k0 : Nat) (x0 : X) (hx0 : R (σ k0) x0 ∧ T x0)
    (hU : ∀ m, k0 ≤ m → U (σ m) ∧ (σ (m + 1) ≠ σ m → Edge (σ m) (σ (m + 1))))
    (hR : ∀ k, ∃ m, m ≥ k ∧ Rec (σ m)) : False := by
  let Sub := fun j => {x : X // R (σ (k0 + j)) x ∧ T x}
  have hnext : ∀ j (x : Sub j), ∃ y : Sub (j + 1),
      (σ (k0 + j + 1) = σ (k0 + j) → y.1 = x.1) ∧
      (σ (k0 + j + 1) ≠ σ (k0 + j) → NoUp (E.rk y.1) (E.rk x.1) ∧
        ∀ d i a, d < (E.rk x.1).length → E.tag ((E.rk x.1).take (d + 1)) = .fair i →
          fair[i]? = some a → a.act (σ (k0 + j)) (σ (k0 + j + 1)) →
          (E.rk y.1).take (d + 1) ≠ (E.rk x.1).take (d + 1)) := by
    intro j x
    by_cases he : σ (k0 + j + 1) = σ (k0 + j)
    · exact ⟨⟨x.1, by show R (σ (k0 + j + 1)) _ ∧ _; rw [he]; exact x.2⟩, fun _ => rfl,
        fun h => absurd he h⟩
    · rcases hN (k0 + j) with h | h
      · obtain ⟨x', h1, h2, h3, h4⟩ := E.step _ x.1 _ x.2.1 x.2.2 (hU (k0 + j) (by omega)).1
          (hU (k0 + j + 1) (by omega)).1 h he ((hU (k0 + j) (by omega)).2 he)
        exact ⟨⟨x', h1, h2⟩, fun h => absurd h he, fun _ => ⟨h3, h4⟩⟩
      · exact absurd h he
  let g : (j : Nat) → Sub j := fun j =>
    Nat.rec (motive := Sub) ⟨x0, hx0⟩ (fun j x => Classical.choose (hnext j x)) j
  have hg : ∀ j, (σ (k0 + j + 1) = σ (k0 + j) → (g (j + 1)).1 = (g j).1) ∧
      (σ (k0 + j + 1) ≠ σ (k0 + j) → NoUp (E.rk (g (j + 1)).1) (E.rk (g j).1) ∧
        ∀ d i a, d < (E.rk (g j).1).length → E.tag ((E.rk (g j).1).take (d + 1)) = .fair i →
          fair[i]? = some a → a.act (σ (k0 + j)) (σ (k0 + j + 1)) →
          (E.rk (g (j + 1)).1).take (d + 1) ≠ (E.rk (g j).1).take (d + 1)) :=
    fun j => Classical.choose_spec (hnext j (g j))
  let r : Nat → List Nat := fun j => E.rk (g j).1
  have hlev : ∀ j, 0 < (r j).length ∧ (r j).length ≤ E.depth ∧
      ∀ d, d < (r j).length → LevelOK fair Rec E.tag (r j) (σ (k0 + j)) d :=
    fun j => E.level _ (g j).1 (g j).2.1 (g j).2.2 (hU (k0 + j) (by omega)).1
  -- From `j0` on, every rank is longer than `d` and has the same first `d` positions.
  suffices key : ∀ n d j0, d + n = E.depth →
      (∀ j, j0 ≤ j → d < (r j).length ∧ (r j).take d = (r j0).take d) → False from
    key E.depth 0 0 (by omega) fun j _ => ⟨(hlev j).1, by simp⟩
  intro n
  induction n with
  | zero =>
    intro d j0 hd h
    have := (h j0 (Nat.le_refl _)).1; have := (hlev j0).2.1; omega
  | succ n ih =>
    intro d j0 hd h
    -- Position `d` never rises, so it is constant from some `J` on.
    have hmono : ∀ j, (r (j0 + (j + 1))).getD d 0 ≤ (r (j0 + j)).getD d 0 := by
      intro j
      have h1 := h (j0 + j) (by omega); have h2 := h (j0 + (j + 1)) (by omega)
      by_cases he : σ (k0 + (j0 + j) + 1) = σ (k0 + (j0 + j))
      · have : r (j0 + (j + 1)) = r (j0 + j) := congrArg E.rk ((hg (j0 + j)).1 he)
        rw [this]; exact Nat.le_refl _
      · have hnu := ((hg (j0 + j)).2 he).1
        have := hnu d ((r (j0 + (j + 1)))[d]'h2.1) ((r (j0 + j))[d]'h1.1) (h2.2.trans h1.2.symm)
          (List.getElem?_eq_getElem h2.1) (List.getElem?_eq_getElem h1.1)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2.1,
          List.getElem?_eq_getElem h1.1] using this
    obtain ⟨j1, hj1⟩ := mono_const (fun j => (r (j0 + j)).getD d 0) hmono
    have hq : ∀ j, j0 + j1 ≤ j → (r j).take (d + 1) = (r (j0 + j1)).take (d + 1) := by
      intro j hj
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
      have h1 := h (j0 + j1 + e) (by omega); have h2 := h (j0 + j1) (by omega)
      have hc := hj1 (j1 + e) (by omega)
      simp only [List.getD_eq_getElem?_getD, ← Nat.add_assoc, List.getElem?_eq_getElem h1.1,
        List.getElem?_eq_getElem h2.1, Option.getD_some] at hc
      exact take_succ_eq (h1.2.trans h2.2.symm) h1.1 h2.1 hc
    have hlv : ∀ j, j0 + j1 ≤ j →
        LevelOK fair Rec E.tag (r j) (σ (k0 + j)) d := fun j hj =>
      (hlev j).2.2 d (h j (by omega)).1
    cases htag : E.tag ((r (j0 + j1)).take (d + 1)) with
    | dead =>
      obtain ⟨m, hm, hrec⟩ := hR (k0 + (j0 + j1))
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
      have := hlv (j0 + j1 + e) (by omega)
      unfold LevelOK at this
      rw [hq _ (by omega), htag] at this
      exact this.2 (by rw [show k0 + (j0 + j1 + e) = k0 + (j0 + j1) + e by omega]; exact hrec)
    | fair i =>
      have hl : ∀ j, j0 + j1 ≤ j → ∃ a, fair[i]? = some a ∧
          (if d + 1 = (r j).length then Enabled a.act (σ (k0 + j))
           else a.strong = true ∧ ¬ Enabled a.act (σ (k0 + j))) := by
        intro j hj
        have := hlv j hj
        unfold LevelOK at this
        rwa [hq j hj, htag] at this
      obtain ⟨a, ha, -⟩ := hl (j0 + j1) (Nat.le_refl _)
      -- No step of `a` from `J` on: it would leave the class.
      have hno : ∀ m, m ≥ k0 + (j0 + j1) → ¬ NonStutterStep a.act (σ m) (σ (m + 1)) := by
        intro m hm ⟨hact, hne⟩
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
        have hj : j0 + j1 ≤ j0 + j1 + e := by omega
        have he : σ (k0 + (j0 + j1 + e) + 1) ≠ σ (k0 + (j0 + j1 + e)) := by
          rw [show k0 + (j0 + j1 + e) = k0 + (j0 + j1) + e by omega]; exact hne
        have := ((hg (j0 + j1 + e)).2 he).2 d i a (h _ (by omega)).1
          (by show E.tag ((r (j0 + j1 + e)).take (d + 1)) = _; rw [hq _ hj, htag]) ha
          (by rw [show k0 + (j0 + j1 + e) = k0 + (j0 + j1) + e by omega]; exact hact)
        exact this ((hq (j0 + j1 + e + 1) (by omega)).trans (hq _ hj).symm)
      have hfair := hF a (List.mem_of_getElem? ha)
      unfold FairOn.Holds at hfair
      have often : (∀ k, ∃ m, m ≥ k ∧ NonStutterStep a.act (σ m) (σ (m + 1))) → False := by
        intro hs
        obtain ⟨m, hm, hstep⟩ := hs (k0 + (j0 + j1))
        exact hno m hm hstep
      by_cases hst : a.strong = true
      · simp only [hst, ↓reduceIte] at hfair
        rcases hfair with ⟨k, hk⟩ | hs
        · -- `a` is disabled from `k` on: every rank is longer than `d + 1`.
          refine ih (d + 1) (j0 + j1 + k) (by omega) fun j hj => ?_
          obtain ⟨a', ha', hc⟩ := hl j (by omega)
          have haa : a' = a := Option.some.inj (ha'.symm.trans ha)
          subst haa
          have hlen : d + 1 ≠ (r j).length := by
            intro heq
            simp only [heq, ↓reduceIte] at hc
            exact hk (k0 + j) (by omega) hc
          have := (h j (by omega)).1
          exact ⟨by omega, (hq j (by omega)).trans (hq _ (by omega)).symm⟩
        · exact often hs
      · simp only [hst] at hfair
        rcases hfair with hd' | hs
        · obtain ⟨m, hm, hdis⟩ := hd' (k0 + (j0 + j1))
          obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
          obtain ⟨a', ha', hc⟩ := hl (j0 + j1 + e) (by omega)
          have haa : a' = a := Option.some.inj (ha'.symm.trans ha)
          subst haa
          by_cases heq : d + 1 = (r (j0 + j1 + e)).length
          · simp only [heq, ↓reduceIte] at hc
            exact hdis (by rw [show k0 + (j0 + j1) + e = k0 + (j0 + j1 + e) by omega]; exact hc)
          · simp only [heq, ↓reduceIte] at hc; exact hst hc.1
        · exact often hs

/-- **The criterion with one level and one helper**, on the states themselves: every state
of `U` in the invariant `T` enables the fairness condition `i`, and a state-changing `Edge`
step between `U` states keeps `T`, does not raise `rank`, and changes it if it is a step of
that condition's action. With a weak condition this is the ranking of `leadsTo_rep`, for a
helper that need not be the whole of `N`. -/
def ExitRep.single {S : Type} {N : S → S → Prop} {fair : List (FairOn S)} {U Rec : S → Prop}
    {Edge : S → S → Prop} {T : S → Prop} (i : Nat) (a : FairOn S) (ha : fair[i]? = some a)
    (rank : S → Nat) (en : ∀ s, T s → U s → Enabled a.act s)
    (edge : ∀ s s', T s → U s → U s' → N s s' → s' ≠ s → Edge s s' →
      T s' ∧ rank s' ≤ rank s ∧ (a.act s s' → rank s' ≠ rank s)) :
    ExitRep N fair U Rec Edge (fun s x => x = s) T where
  depth := 1
  rk x := [rank x]
  tag _ := .fair i
  level := by
    rintro s x rfl hT hU
    refine ⟨by simp, by simp, fun d hd => ?_⟩
    have hd0 : d = 0 := by simpa using hd
    subst hd0
    exact ⟨a, ha, by simpa using en _ hT hU⟩
  step := by
    rintro s x s' rfl hT hU hU' hN hne hE
    obtain ⟨h1, h2, h3⟩ := edge _ _ hT hU hU' hN hne hE
    refine ⟨s', rfl, h1, ?_, ?_⟩
    · intro d u v _ hu hv
      cases d with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hu hv
        omega
      | succ d => simp at hu
    · intro d j b hd htag hb hact
      have hj : j = i := by cases htag; rfl
      subst hj
      have hb' : b = a := Option.some.inj (hb.symm.trans ha)
      subst hb'
      have hd0 : d = 0 := by simpa using hd
      subst hd0
      simpa using h3 hact

end Pipeline

#print axioms Pipeline.fair_exit
