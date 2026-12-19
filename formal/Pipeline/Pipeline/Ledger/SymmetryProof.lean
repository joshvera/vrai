import Pipeline.Ledger.SymmetryCheck

/-! Experimental F0023. A successful finite check induces an action on the
closed cover. Extend it by identity elsewhere and disable outgoing edges there.
This leaves exactly the original reachable states, including stuttering. -/
namespace Pipeline.Ledger.Symmetry
open TypedTLA
variable {M : Model} {t : VTree} {gs : List Swap}

def system (M : Model) (t : VTree) : TransitionSystem Val :=
  ⟨M.InitC, fun s v => s ∈ t.toList ∧ M.NextC s v⟩

def move (t : VTree) (g : Swap) (s : Val) : Val :=
  if memB s t.toList then exchange g s else s

theorem onCover {s : Val} (hs : s ∈ t.toList) (g : Swap) :
    move t g s = exchange g s := by simp [move, memB_iff.mpr hs]

theorem covered (h : check M t gs = true) :
    (∀ s, M.InitC s → s ∈ t.toList) ∧
    (∀ s ∈ t.toList, ∀ v, M.NextC s v → t.mem v = true) := by
  simp only [check, closed, Bool.and_eq_true] at h
  obtain ⟨⟨_, hi⟩, hn⟩ := h.1.2
  constructor
  · intro s hs
    exact VTree.mem_sound (List.all_eq_true.mp hi s
      (List.mem_filter.mpr ⟨hs.1, beq_iff_eq.mpr hs.2⟩))
  · intro s hs v hv
    exact List.all_eq_true.mp (VTree.all_sound hn s hs) v
      (List.mem_filter.mpr ⟨hv.1, beq_iff_eq.mpr hv.2⟩)

abbrev Gen (gs : List Swap) := {g // g ∈ gs}

theorem facts (h : check M t gs = true) (g : Gen gs) (s : Val) (hs : s ∈ t.toList) :
    exchange g.val s ∈ t.toList ∧ exchange g.val (exchange g.val s) = s ∧
    (∀ v, M.NextC s v → M.NextC (exchange g.val s) (exchange g.val v)) ∧
    (checkAtC M t s = checkAtC M t (exchange g.val s)) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  have hg := (h.2 g.val g.property).2
  simp only [stable, Bool.and_eq_true] at hg
  have ht := VTree.all_sound hg.2 s hs
  simp only [Bool.and_eq_true, eqBy_iff Val.cmp_exact, beq_iff_eq] at ht
  refine ⟨VTree.mem_sound ht.1.1.1, ht.1.1.2, ?_, ht.2⟩
  intro v hv
  exact mem_succsC (memB_sound (List.all_eq_true.mp ht.1.2 v
    (List.mem_filter.mpr ⟨hv.1, beq_iff_eq.mpr hv.2⟩)))

theorem twice (h : check M t gs = true) (g : Gen gs) (s : Val) :
    move t g.val (move t g.val s) = s := by
  by_cases hs : s ∈ t.toList
  · have f := facts h g s hs
    rw [onCover hs, onCover f.1, f.2.1]
  · simp [move, memB_iff, hs]

def word (t : VTree) (w : List (Gen gs)) (s : Val) : Val :=
  w.foldr (fun g => move t g.val) s

theorem appendWord (a b : List (Gen gs)) (s : Val) :
    word t (a ++ b) s = word t a (word t b s) := by simp [word]

theorem undo (h : check M t gs = true) (w : List (Gen gs)) (s : Val) :
    word t w.reverse (word t w s) = s := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.reverse_cons, appendWord]
    change word t w.reverse (move t g.val (move t g.val (word t w s))) = s
    rw [twice h g, ih]

def action (h : check M t gs = true) : SymmetryAction (List (Gen gs)) Val where
  id := []
  inv := List.reverse
  comp := List.append
  act := word t
  act_id _ := rfl
  act_comp := appendWord
  act_inv_left := undo h
  act_inv_right w s := by simpa using undo h w.reverse s

theorem liftWord {P : Val → Prop} (step : ∀ (g : Gen gs) s, P s → P (move t g.val s))
    (w : List (Gen gs)) (s : Val) (hs : P s) : P (word t w s) := by
  induction w with
  | nil => exact hs
  | cons g _ ih => exact step g _ ih

theorem checkedSpec (h : check M t gs = true) :
    SymmetricSpec (action h) (system M t) (fun s => checkAtC M t s = true) := by
  constructor
  · apply liftWord
    intro g s hs
    rw [onCover ((covered h).1 s hs)]
    simp only [check, Bool.and_eq_true, List.all_eq_true] at h
    have hg := (h.2 g.val g.property).2
    simp only [stable, Bool.and_eq_true, List.all_eq_true] at hg
    exact mem_initsC (memB_sound (hg.1 s (List.mem_filter.mpr ⟨hs.1, beq_iff_eq.mpr hs.2⟩)))
  · intro w s v hv
    change (system M t).next (word t w s) (word t w v)
    induction w with
    | nil => exact hv
    | cons g w ih =>
      have f := facts h g _ ih.1
      have hx := VTree.mem_sound ((covered h).2 _ ih.1 _ ih.2)
      change (system M t).next (move t g.val (word t w s)) (move t g.val (word t w v))
      rw [onCover ih.1, onCover hx]
      exact ⟨f.1, f.2.2.1 _ ih.2⟩
  · apply liftWord
    intro g s hs
    by_cases hm : s ∈ t.toList
    · rw [onCover hm, ← (facts h g s hm).2.2.2]
      exact hs
    · simpa [move, memB_iff, hm] using hs

theorem restrictReach (h : check M t gs = true) {s : Val} :
    Reachable M.InitC M.NextC s ↔ Reachable (system M t).init (system M t).next s := by
  constructor
  · intro hr
    suffices s ∈ t.toList ∧ Reachable (system M t).init (system M t).next s from this.2
    induction hr with
    | init hi => exact ⟨(covered h).1 _ hi, .init hi⟩
    | step _ hv ih =>
      rcases hv with hn | rfl
      · exact ⟨VTree.mem_sound ((covered h).2 _ ih.1 _ hn), .step ih.2 (.inl ⟨ih.1, hn⟩)⟩
      · exact ih
  · intro hr
    induction hr with
    | init hi => exact .init hi
    | step _ hv ih => exact .step ih (hv.imp_left And.right)

theorem localCheck (h : check M t gs = true) {s : Val} (hs : s ∈ t.toList) :
    checkAtC M t s = true ↔ M.LocalC s := by
  refine ⟨fun ok => (checkAtC_sound ok).1, ?_⟩
  rintro ⟨he, hi, hq, ha⟩
  simp only [checkAtC, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, isTrue_iff]
  refine ⟨⟨⟨he, hi⟩, ?_⟩, ?_⟩
  · by_cases hd : M.deadlock = true
    · by_cases hn : (M.evA (Model.env s) M.next).1 = []
      · obtain ⟨p, hp, ok⟩ := hq hd hn
        right
        rw [hp]
        exact isTrue_iff.mpr ok
      · exact .inl (.inr (by simp [hn]))
    · exact .inl (.inl (by simpa using hd))
  · intro v hv
    obtain ⟨valid, excluded, prop⟩ := ha v hv
    simp only [checkStepC, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, isTrue_iff]
    constructor
    · cases e : M.inModel s v with
      | none => exact absurd e valid
      | some b =>
        cases b with
        | false => exact List.all_eq_true.mpr fun φ hm => isTrue_iff.mpr (excluded e φ hm)
        | true => exact (covered h).2 _ hs _ ⟨hv, e⟩
    · by_cases eq : v = s
      · exact .inl (beq_iff_eq.mpr ((Val.cmp_eq_iff v s).mpr eq))
      · exact .inr (prop eq)

/-- A violation of any local safety obligation exists on the original graph
iff one exists on the quotient. Global obligations stay outside the reduction. -/
theorem quotient (h : check M t gs = true) {rep : Val → Val}
    (hq : OrbitQuotient (action h) rep) :
    SafeC M ↔ M.GlobalC ∧ ∀ q, QuotientReachable (system M t) rep q → M.LocalC q := by
  have eq := symmetry_quotient_sound_and_complete hq (checkedSpec h)
  have inside : ∀ s, Reachable (system M t).init (system M t).next s → s ∈ t.toList := by
    intro s hr
    induction hr with
    | init hi => exact (covered h).1 _ hi
    | step _ hv ih =>
      rcases hv with hn | rfl
      · exact VTree.mem_sound ((covered h).2 _ ih _ hn.2)
      · exact ih
  have back := (reachable_orbit_quotient hq (checkedSpec h)).2
  constructor
  · intro ok
    exact ⟨ok.1, fun q hq' => ok.2 _ ((restrictReach h).mpr (back q hq'))⟩
  · rintro ⟨global, localOk⟩
    refine ⟨global, fun s hs => ?_⟩
    have hr := (restrictReach h).mp hs
    apply (localCheck h (inside s hr)).mp
    apply Classical.byContradiction
    intro bad
    obtain ⟨q,hq',fail⟩ := eq.mp ⟨s,hr,bad⟩
    exact fail ((localCheck h (inside q (back q hq'))).mpr (localOk q hq'))

/-- The selector hypothesis is inhabited even if no search algorithm is trusted. -/
theorem hasSelector (h : check M t gs = true) : ∃ rep, OrbitQuotient (action h) rep := by
  let orbit := OrbitEquiv (action h)
  have ex : ∀ s, ∃ v, orbit s v := fun s => ⟨s, OrbitEquiv.refl _ s⟩
  refine ⟨fun s => Classical.choose (ex s), fun s => Classical.choose_spec (ex s), ?_⟩
  intro s u hu
  have e : orbit s = orbit u := by
    funext x
    exact propext ⟨fun hx => hu.symm.trans hx, fun hx => hu.trans hx⟩
  exact (show ∀ (p q : Val → Prop) (a : ∃ v, p v) (b : ∃ v, q v), p = q →
      Classical.choose a = Classical.choose b from by
        intro p q a b he; subst q; rfl) _ _ (ex s) (ex u) e

/-- Raw per-predicate results are stronger than agreement on LocalC. In
particular a false invariant cannot hide an asymmetric second invariant. -/
def Same (M : Model) (a b : ValEnv) (p : Expr) : Prop :=
  ∃ v, M.ev a p = .ok (.bool v) ∧ M.ev b p = .ok (.bool v)

theorem same_of_agrees {a b : ValEnv} {p : Expr} (h : agrees M a b p = true) :
    Same M a b p := by
  unfold agrees at h
  split at h
  · next x y e f =>
      have eq := beq_iff_eq.mp h
      exact ⟨x, e, eq.symm ▸ f⟩
  · contradiction

theorem predicates (h : check M t gs = true) (g : Gen gs) (s : Val) (hs : s ∈ t.toList) :
    (∀ p ∈ M.invs ++ M.constraints ++ M.terminal.toList,
      Same M (Model.env s) (Model.env (exchange g.val s)) p) ∧
    (∀ v, M.Next s v → M.Next (exchange g.val s) (exchange g.val v) ∧
      ∀ p ∈ M.stepProps ++ M.stepConstraints,
        Same M (Model.env2 s v) (Model.env2 (exchange g.val s) (exchange g.val v)) p) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  have tests := (h.2 g.val g.property).1
  have state := VTree.all_sound tests.1.2 s hs
  have raw := VTree.all_sound tests.2 s hs
  simp only [rawTests, actionTests, image, Bool.and_eq_true, List.all_eq_true] at raw
  refine ⟨fun p hp => same_of_agrees (List.all_eq_true.mp state p hp), ?_⟩
  intro v hv
  exact ⟨memB_sound ((raw.1.1.2 v hv).1),
    fun p hp => same_of_agrees ((raw.2 v hv).1 p hp)⟩

end Pipeline.Ledger.Symmetry
