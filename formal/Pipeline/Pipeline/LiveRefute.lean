import Pipeline.Lasso
import Pipeline.Refine

/-!
# Liveness violations: a fair lasso, checked against the source semantics

A violated liveness verdict is a `Lasso` of states. `fairLassoB` decides that its run is a
fair behaviour of a model, on `M.evA`: the first state is initial, every edge is a step of
`next` or a stutter, and every fairness condition of the model holds on the cycle
(`fairLassoB_iff`, with `Lasso.fairBehavior_iff`). The lasso is the witness and nothing about
how it was found is trusted.

* `refuteStab`: the run is also `WF(next)`, which `Stab` assumes, and `P` is not `true` at a
  state of the cycle. So `P` fails infinitely often: `¬ Stab M P`.
* `refuteLeads`: the run is also `WF(next)`, `P` is `true` at some point, and `Q` is not
  `true` from there on: `¬ LeadsTo M P Q`.
* `refuteRefine`: the mapping errs at a state of the run, or the image of the lasso is not a
  fair behaviour of the spec (its first state is not initial, an edge is neither a step nor a
  stutter, or a fairness condition fails on the image of the cycle). `Refines` asks for some
  `τ` with `M.ev f (σ k) = τ k`; the mapping is a function, so `τ` is the image and no other
  behaviour can stand in for it: `¬ Refines M A f`.

Each `…_run` theorem states the witness; `…_sound` is the negated verdict. The checks are
sound. Their completeness is not proved: a rejected lasso means nothing.
-/

namespace Pipeline

open TypedTLA

/-! ## A fair behaviour of a model, decided on a lasso -/

/-- Typed TLA values, for the conditions a lasso is checked by: they are stated on lists of
successors, without a `View` (`enabledIn`). -/
instance : StateEq Val := ⟨eqBy Val.cmp, memB, eqBy_iff Val.cmp_exact, memB_iff⟩

theorem enabledIn_succs {M : Model} {a : Action} {s : Val} :
    enabledIn (succs M a s) s = true ↔ Enabled (M.Act a) s := by
  rw [enabledIn_true]
  exact ⟨fun ⟨v, hv, hne⟩ => ⟨v, mem_succs.1 hv, hne⟩, fun ⟨v, hv, hne⟩ => ⟨v, mem_succs.2 hv, hne⟩⟩

/-- `FairOn.OnCycle` of a model's fairness condition, decided. -/
def fairB (M : Model) (a : Fair) (es : List (Val × Val)) : Bool :=
  (if a.strong then es.all (fun e => !enabledIn (succs M a.act e.1) e.1)
   else es.any (fun e => !enabledIn (succs M a.act e.1) e.1)) ||
    es.any (fun e => memB e.2 (succs M a.act e.1) && !StateEq.eq e.2 e.1)

theorem fairB_iff {M : Model} {a : Fair} {es : List (Val × Val)} :
    fairB M a es = true ↔ (a.on M).OnCycle es := by
  have hen : ∀ s, (!enabledIn (succs M a.act s) s) = true ↔ ¬ Enabled (M.Act a.act) s :=
    fun s => by rw [Bool.not_eq_true', ← Bool.not_eq_true, enabledIn_succs]
  have hst : ∀ e : Val × Val, (memB e.2 (succs M a.act e.1) && !StateEq.eq e.2 e.1) = true ↔
      NonStutterStep (M.Act a.act) e.1 e.2 := fun e => by
    rw [Bool.and_eq_true, memB_iff, mem_succs, Bool.not_eq_true', ← Bool.not_eq_true,
      StateEq.eq_iff]; rfl
  unfold fairB FairOn.OnCycle
  simp only [Bool.or_eq_true, List.any_eq_true, hst, Fair.on]
  refine or_congr ?_ Iff.rfl
  by_cases hs : a.strong = true
  · simp only [hs, ↓reduceIte, List.all_eq_true, hen]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, hen]

/-- `WF(next)`, the fairness `Stab` and `LeadsTo` assume. -/
def Model.nextFair (M : Model) : Fair := ⟨false, M.next⟩

theorem nextFair_holds {M : Model} {σ : Behavior Val} :
    (M.nextFair.on M).Holds σ ↔ WeakFair M.Next σ := Iff.rfl

/-- The lasso starts at an initial state and its edges are steps of `next` or stutters. -/
def behaviorB (M : Model) (l : Lasso Val) : Bool :=
  memB (l.run 0) (M.evA (fun _ => none) M.init).1 &&
    l.edges.all (fun e => memB e.2 (succs M M.next e.1) || StateEq.eq e.2 e.1)

/-- The lasso's run is a fair behaviour of `M`. -/
def fairLassoB (M : Model) (l : Lasso Val) : Bool :=
  behaviorB M l && M.fairness.all (fairB M · l.cycEdges)

theorem fairLassoB_iff {M : Model} {l : Lasso Val} :
    fairLassoB M l = true ↔ M.FairBehavior l.run := by
  unfold Model.FairBehavior
  rw [l.fairBehavior_iff]
  simp only [fairLassoB, behaviorB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    succs, StateEq.eq_iff, memB_iff,  fairB_iff, and_assoc, Model.Fairness, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

/-! ## `¬ Stab` -/

/-- A fair lasso, also `WF(next)`, with a state on its cycle where `P` is not `true`. -/
def refuteStab (M : Model) (P : Expr) (l : Lasso Val) : Bool :=
  fairLassoB M l && fairB M M.nextFair l.cycEdges && l.cycEdges.any (fun e => !holdsB M P e.1)

/-- **What `refuteStab` accepts**: a behaviour of the model that satisfies its fairness
conditions and `WF(next)`, on which `P` fails infinitely often. -/
theorem refuteStab_run {M : Model} {P : Expr} {l : Lasso Val} (h : refuteStab M P l = true) :
    M.FairBehavior l.run ∧ WeakFair M.Next l.run ∧
      ∀ k, ∃ m, m ≥ k ∧ M.ev (Model.env (l.run m)) P ≠ .ok (.bool true) := by
  simp only [refuteStab, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hb, hw⟩, e, he, hp⟩ := h
  refine ⟨fairLassoB_iff.1 hb, nextFair_holds.1 ((l.holds_iff _).2 (fairB_iff.1 hw)), ?_⟩
  exact (l.infOften_state_iff fun s => M.ev (Model.env s) P ≠ .ok (.bool true)).2
    ⟨e, he, fun hq => by rw [holdsB_iff.2 hq] at hp; cases hp⟩

/-- **`◇□P` is violated.** -/
theorem refuteStab_sound {M : Model} {P : Expr} {l : Lasso Val} (h : refuteStab M P l = true) :
    ¬ Stab M P := by
  obtain ⟨hb, hw, hp⟩ := refuteStab_run h
  intro hs
  obtain ⟨k, hk⟩ := hs l.run hb.1 hb.2.1 hw
  obtain ⟨m, hm, hne⟩ := hp k
  exact hne (hk m hm)

/-! ## `¬ LeadsTo` -/

/-- A fair lasso, also `WF(next)`, with a point where `P` is `true` and from which `Q` is not
`true`: at the later states of the stem and at every state of the cycle. -/
def refuteLeads (M : Model) (P Q : Expr) (l : Lasso Val) : Bool :=
  fairLassoB M l && fairB M M.nextFair l.cycEdges &&
    (List.range l.len).any fun k => holdsB M P (l.run k) &&
      (List.range l.len).all fun i =>
        (decide (i < k) && decide (i < l.pre.length)) || !holdsB M Q (l.run i)

/-- **What `refuteLeads` accepts**: a behaviour of the model that satisfies its fairness
conditions and `WF(next)`, with a point where `P` is `true` and `Q` is never `true` again. -/
theorem refuteLeads_run {M : Model} {P Q : Expr} {l : Lasso Val}
    (h : refuteLeads M P Q l = true) :
    M.FairBehavior l.run ∧ WeakFair M.Next l.run ∧
      ∃ k, M.ev (Model.env (l.run k)) P = .ok (.bool true) ∧
        ∀ m, m ≥ k → M.ev (Model.env (l.run m)) Q ≠ .ok (.bool true) := by
  simp only [refuteLeads, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hb, hw⟩, k, -, hp, hq⟩ := h
  refine ⟨fairLassoB_iff.1 hb, nextFair_holds.1 ((l.holds_iff _).2 (fairB_iff.1 hw)), k,
    holdsB_iff.1 hp, fun m hm hQ => ?_⟩
  obtain ⟨i, hi, hni, he⟩ := l.run_from hm
  rcases hq i hi with h | h
  · exact hni h
  · rw [← he, holdsB_iff.2 hQ] at h; cases h

/-- **`P ~> Q` is violated.** -/
theorem refuteLeads_sound {M : Model} {P Q : Expr} {l : Lasso Val}
    (h : refuteLeads M P Q l = true) : ¬ LeadsTo M P Q := by
  obtain ⟨hb, hw, k, hp, hq⟩ := refuteLeads_run h
  intro hl
  obtain ⟨m, hm, hQ⟩ := hl l.run hb.1 hb.2.1 hw k hp
  exact hq m hm hQ

/-! ## `¬ Refines` -/

/-- A fair lasso of `M` at a state of which the mapping errs, or whose image is not a fair
behaviour of `A`. -/
def refuteRefine (M A : Model) (f : Expr) (l : Lasso Val) : Bool :=
  fairLassoB M l &&
    ((List.range l.len).any (fun i => (mapOf M f (l.run i)).isNone) ||
      !fairLassoB A (l.map (mapAt M f)))

/-- **What `refuteRefine` accepts**: a fair behaviour of the model that no behaviour of the
mapping's values, fair for the spec, goes with. -/
theorem refuteRefine_run {M A : Model} {f : Expr} {l : Lasso Val}
    (h : refuteRefine M A f l = true) :
    M.FairBehavior l.run ∧
      ¬ ∃ τ : Behavior Val, (∀ k, M.ev (Model.env (l.run k)) f = .ok (τ k)) ∧ A.FairBehavior τ := by
  simp only [refuteRefine, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h
  refine ⟨fairLassoB_iff.1 h.1, ?_⟩
  rintro ⟨τ, hτ, hA⟩
  have hmap : ∀ k, mapAt M f (l.run k) = τ k := fun k => by simp only [mapAt, hτ k]
  rcases h.2 with ⟨i, -, he⟩ | hn
  · simp [mapOf, hτ i] at he
  · have : τ = (l.map (mapAt M f)).run := funext fun k => by rw [Lasso.run_map, hmap k]
    rw [this] at hA
    rw [fairLassoB_iff.2 hA] at hn; cases hn

/-- **The refinement is violated.** -/
theorem refuteRefine_sound {M A : Model} {f : Expr} {l : Lasso Val}
    (h : refuteRefine M A f l = true) : ¬ Refines M A f := by
  obtain ⟨hb, hn⟩ := refuteRefine_run h
  exact fun hr => hn (hr l.run hb)

end Pipeline

#print axioms Pipeline.refuteStab_sound
#print axioms Pipeline.refuteLeads_sound
#print axioms Pipeline.refuteRefine_sound
