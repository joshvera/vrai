import Pipeline.Closure

/-!
# Refinement under weak and strong fairness

`Refines M A f`: every fair behaviour of `M`, read through the mapping expression `f`, is a fair
behaviour of `A`. A behaviour is `Init`, then `Next` steps or stutters, so a step of `M` that
`f` maps to no change is a stutter of `A`. Fairness is per action, weak or strong
(`Model.fairness`), with `TypedTLA.Temporal`'s `WeakFair` and `StrongFair`, which count only
state-changing steps.

`refines_rep` proves it once, over a representation relation, as `rep_sound` does for safety:

* **safety**: initial states map to initial states, and a step from a represented state maps
  to a step of `A` or to no change, and is represented again;
* **liveness**: for each fairness condition `b` of `A`, an `ExitRep` (`Pipeline/Fair.lean`) for
  the behaviours that would violate it. Weak `b`: stay where `b` is enabled on the image and
  take no step of `b`. Strong `b`: take no step of `b`, with `b` enabled infinitely often.

`checkRefine` is its instance on Typed TLA values with `R` equality. Its hints are untrusted:
`checkRefine_sound` holds for all of them.
-/

namespace Pipeline

open TypedTLA

/-! ## The statement -/

/-- A model's fairness condition, on its states. -/
def Fair.on (f : Fair) : FairOn Val := ⟨f.strong, Model.Act f.act⟩

def Model.Fairness (M : Model) : List (FairOn Val) := M.fairness.map Fair.on

/-- The fair behaviours of a model. -/
def Model.FairBehavior (M : Model) (σ : Behavior Val) : Prop :=
  Pipeline.FairBehavior M.Init M.Next M.Fairness σ

/-- **The verdict "refines"**: on every fair behaviour of `M`, the mapping `f` evaluates at
every state, and the behaviour of its values is a fair behaviour of `A`. -/
def Refines (M A : Model) (f : Expr) : Prop :=
  ∀ σ, M.FairBehavior σ →
    ∃ τ : Behavior Val, (∀ k, eval (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ

/-- **Machine closure**: every finite prefix of a behaviour of `M` (`Init`, then `Next` steps
or stutters) extends to a fair behaviour of `M`. So the fairness conditions constrain no
finite behaviour, and `Refines` is not vacuous. -/
def MachineClosed (M : Model) : Prop :=
  ∀ σ0 : Behavior Val, M.Init (σ0 0) → NextOrStutter M.Next σ0 → ∀ n,
    ∃ σ, (∀ k, k ≤ n → σ k = σ0 k) ∧ M.FairBehavior σ

/-- The sub-action condition of a model, at its reachable states (`Pipeline.SubAction`). -/
def Model.SubAction (M : Model) : Prop :=
  Pipeline.SubAction M.Next M.Fairness (Reachable M.Init M.Next)

/-- **The sub-action rule**, for weak and strong fairness, on any state space. -/
theorem machineClosed_of_subAction {M : Model} (h : M.SubAction) : MachineClosed M :=
  fun σ0 h0 hN n => fair_extends h σ0 h0 hN n

/-- A machine-closed model with an initial state (as `Safe` says) has a fair behaviour. -/
theorem fairBehavior_exists {M : Model} (hm : MachineClosed M) (hs : Safe M) :
    ∃ σ, M.FairBehavior σ := by
  obtain ⟨s, hs⟩ := hs.1.2.2
  obtain ⟨σ, -, hσ⟩ := hm (fun _ => s) hs (fun _ => Or.inr rfl) 0
  exact ⟨σ, hσ⟩

/-- Every reachable state of a machine-closed model is a state of a fair behaviour. -/
theorem fairBehavior_through {M : Model} (hm : MachineClosed M) {s : Val}
    (hs : Reachable M.Init M.Next s) : ∃ σ k, M.FairBehavior σ ∧ σ k = s := by
  suffices ∃ σ0 : Behavior Val, ∃ n, M.Init (σ0 0) ∧ NextOrStutter M.Next σ0 ∧ σ0 n = s by
    obtain ⟨σ0, n, h0, hN, rfl⟩ := this
    obtain ⟨σ, hpre, hσ⟩ := hm σ0 h0 hN n
    exact ⟨σ, n, hσ, hpre n (Nat.le_refl n)⟩
  induction hs with
  | init h => exact ⟨fun _ => _, 0, h, fun _ => Or.inr rfl, rfl⟩
  | @step s s' _ hstep ih =>
    obtain ⟨σ0, n, h0, hN, rfl⟩ := ih
    refine ⟨fun k => if k ≤ n then σ0 k else s', n + 1, by simpa using h0, fun k => ?_,
      by simp only [show ¬ n + 1 ≤ n by omega, ↓reduceIte]⟩
    show M.Next (if k ≤ n then σ0 k else s') (if k + 1 ≤ n then σ0 (k + 1) else s') ∨
      (if k + 1 ≤ n then σ0 (k + 1) else s') = (if k ≤ n then σ0 k else s')
    by_cases hk : k < n
    · simp only [show k ≤ n by omega, show k + 1 ≤ n by omega, ↓reduceIte]; exact hN k
    · by_cases hk' : k = n
      · subst hk'
        simp only [Nat.le_refl, show ¬ k + 1 ≤ k by omega, ↓reduceIte]; exact hstep
      · simp only [show ¬ k ≤ n by omega, show ¬ k + 1 ≤ n by omega, ↓reduceIte]
        exact Or.inr trivial

/-- **What a passing refinement check proves**: the model is safe, its fairness is machine
closed, and it refines the spec under the mapping. -/
def ClosedRefines (M A : Model) (f : Expr) : Prop :=
  Safe M ∧ MachineClosed M ∧ Refines M A f

/-- **A proved refinement is not vacuous**: the model has a fair behaviour, and its image is a
fair behaviour of the spec. -/
theorem ClosedRefines.nonvacuous {M A : Model} {f : Expr} (h : ClosedRefines M A f) :
    ∃ σ, M.FairBehavior σ ∧
      ∃ τ : Behavior Val, (∀ k, eval (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ := by
  obtain ⟨σ, hσ⟩ := fairBehavior_exists h.2.1 h.1
  exact ⟨σ, hσ, h.2.2 σ hσ⟩

/-! ## The generic theorem -/

/-- Where a violation of `b` on the image stays: anywhere if `b` is strong, where `b` is
enabled if it is weak. -/
def ObU {S Sa : Type} (b : FairOn Sa) (F : S → Sa) (s : S) : Prop :=
  b.strong = true ∨ Enabled b.act (F s)

/-- What a violation of `b` visits infinitely often: for strong `b`, states that enable it. -/
def ObRec {S Sa : Type} (b : FairOn Sa) (F : S → Sa) (s : S) : Prop :=
  b.strong = false ∨ Enabled b.act (F s)

/-- The steps a violation of `b` takes: those whose image is not a step of `b`. -/
def ObEdge {S Sa : Type} (b : FairOn Sa) (F : S → Sa) (s s' : S) : Prop :=
  ¬ NonStutterStep b.act (F s) (F s')

/-- **Refinement on the `Rep` pattern.** -/
theorem refines_rep {S Sa X : Type} {I : S → Prop} {N : S → S → Prop} {fair : List (FairOn S)}
    {Ia : Sa → Prop} {Na : Sa → Sa → Prop} {fairA : List (FairOn Sa)} {F : S → Sa}
    {R : S → X → Prop} {T : X → Prop}
    (hI : ∀ s, I s → Ia (F s) ∧ ∃ x, R s x ∧ T x)
    (hS : ∀ s x s', R s x → T x → N s s' →
      (Na (F s) (F s') ∨ F s' = F s) ∧ ∃ x', R s' x' ∧ T x')
    (hL : ∀ b ∈ fairA, Nonempty (ExitRep N fair (ObU b F) (ObRec b F) (ObEdge b F) R T))
    (σ : Behavior S) (h : FairBehavior I N fair σ) :
    FairBehavior Ia Na fairA (fun k => F (σ k)) := by
  obtain ⟨h0, hN, hF⟩ := h
  have hrep : ∀ k, ∃ x, R (σ k) x ∧ T x := by
    intro k
    induction k with
    | zero => exact (hI _ h0).2
    | succ k ih =>
      obtain ⟨x, hx, hT⟩ := ih
      rcases hN k with h | h
      · exact (hS _ x _ hx hT h).2
      · rw [h]; exact ⟨x, hx, hT⟩
  refine ⟨(hI _ h0).1, fun k => ?_, fun b hb => ?_⟩
  · obtain ⟨x, hx, hT⟩ := hrep k
    rcases hN k with h | h
    · exact (hS _ x _ hx hT h).1
    · exact Or.inr (congrArg F h)
  · obtain ⟨E⟩ := hL b hb
    apply Classical.byContradiction
    intro hnot
    unfold FairOn.Holds at hnot
    by_cases hst : b.strong = true
    · simp only [hst, ↓reduceIte, StrongFair, not_or] at hnot
      obtain ⟨hen, hstep⟩ := hnot
      obtain ⟨k0, hk0⟩ := not_inf_often hstep
      obtain ⟨x0, hx0⟩ := hrep k0
      refine fair_exit E σ hN hF k0 x0 hx0 (fun m hm => ⟨Or.inl hst, fun _ => hk0 m hm⟩)
        fun k => ?_
      apply Classical.byContradiction
      intro hno
      exact hen ⟨k, fun m hm he => hno ⟨m, hm, Or.inr he⟩⟩
    · have hst' : b.strong = false := by simpa using hst
      simp only [hst', Bool.false_eq_true, ↓reduceIte, WeakFair, not_or] at hnot
      obtain ⟨hen, hstep⟩ := hnot
      obtain ⟨k1, hk1⟩ := not_inf_often hen
      obtain ⟨k2, hk2⟩ := not_inf_often hstep
      obtain ⟨x0, hx0⟩ := hrep (k1 + k2)
      exact fair_exit E σ hN hF (k1 + k2) x0 hx0
        (fun m hm => ⟨Or.inr (Classical.not_not.1 (hk1 m (by omega))), fun _ => hk2 m (by omega)⟩)
        (fun k => ⟨k, Nat.le_refl _, Or.inl hst'⟩)

/-! ## What the check evaluates -/

/-- The value of the mapping at `s` (a default where it errs; the check finds no such state). -/
def mapAt (f : Expr) (s : Val) : Val :=
  match eval (Model.env s) f with
  | .ok v => v
  | .err => default

/-- `r` is `.ok v`. -/
def isOkEq (r : EvalRes) (v : Val) : Bool :=
  match r with
  | .ok w => eqB w v
  | .err => false

theorem isOkEq_iff {r : EvalRes} {v : Val} : isOkEq r v = true ↔ r = .ok v := by
  cases r <;> simp [isOkEq, eqB_iff]

/-- The successors of `s` by the action `a`. -/
def succs (a : Action) (s : Val) : List Val := (evA (Model.env s) a).1

theorem mem_succs {a : Action} {s s' : Val} : memB s' (succs a s) = true ↔ Model.Act a s s' := by
  rw [memB_iff, succs, evA_eq]; rfl

/-- Decided equality and membership of states. The checks of fairness below are written once
for the two kinds of state a check runs on: Typed TLA values (`Val.cmp`), and the IR values of
orbit representatives (`Pipeline.IR.RefineSym`). -/
class StateEq (V : Type) where
  eq : V → V → Bool
  mem : V → List V → Bool
  eq_iff : ∀ {x y : V}, eq x y = true ↔ x = y
  mem_iff : ∀ {x : V} {l : List V}, mem x l = true ↔ x ∈ l

instance : StateEq Val := ⟨eqB, memB, eqB_iff, memB_iff⟩

section StateEq
variable {V : Type} [StateEq V]

/-- Some element of `l`, the successors of `s` by an action, changes the state. -/
def enabledIn (l : List V) (s : V) : Bool := l.any (fun v => !StateEq.eq v s)

theorem enabledIn_true {l : List V} {s : V} : enabledIn l s = true ↔ ∃ v ∈ l, v ≠ s := by
  simp only [enabledIn, List.any_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨v, hv, hne⟩
    exact ⟨v, hv, fun h => by rw [StateEq.eq_iff.2 h] at hne; cases hne⟩
  · rintro ⟨v, hv, hne⟩
    exact ⟨v, hv, Bool.eq_false_iff.2 fun h => hne (StateEq.eq_iff.1 h)⟩

end StateEq

theorem enabledIn_iff {a : Action} {s : Val} :
    enabledIn (succs a s) s = true ↔ Enabled (Model.Act a) s := by
  rw [enabledIn_true]
  simp only [succs, evA_eq, Enabled, NonStutterStep, Model.Act]

/-- The tag of a class is in its last position: the remainder by one more than the number of
the model's fairness conditions, `0` for `dead` and `i + 1` for condition `i`. So two states of
one class agree on its tag, whatever the hints say. -/
def tagOf (nf : Nat) (q : List Nat) : Tag :=
  match q.getLast? with
  | none => .dead
  | some r => match r % (nf + 1) with
    | 0 => .dead
    | i + 1 => .fair i

/-- `NoUp`, decided. -/
def noUpB : List Nat → List Nat → Bool
  | a :: as, b :: bs => decide (a < b) || (a == b && noUpB as bs)
  | _, _ => true

theorem noUpB_sound : ∀ {a b : List Nat}, noUpB a b = true → NoUp a b
  | [], _, _ => fun d u v _ hu _ => by simp at hu
  | _ :: _, [], _ => fun d u v _ _ hv => by simp at hv
  | x :: as, y :: bs, h => by
    simp only [noUpB, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    intro d u v ht hu hv
    cases d with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu hv
      subst hu hv
      rcases h with h | h
      · exact Nat.le_of_lt h
      · exact Nat.le_of_eq h.1
    | succ d =>
      simp only [List.take_succ_cons, List.cons.injEq] at ht
      simp only [List.getElem?_cons_succ] at hu hv
      rcases h with h | h
      · exact absurd ht.1 (Nat.ne_of_lt h)
      · exact noUpB_sound h.2 d u v ht.2 hu hv

/-- The untrusted part of a refinement check. -/
structure Hints where
  /-- The mapping's value at each state. Checked at every state of the tree. -/
  map : Val → Val
  /-- Per fairness condition of `A`: whether it is enabled at the state's image. Checked at
  every state of the tree. -/
  en : Val → List Bool
  /-- Per fairness condition of `A`, the rank of each state. Not checked: any rank is sound. -/
  rk : Nat → Val → List Nat
  /-- A bound on the ranks' lengths. -/
  depth : Nat

section StateEq
variable {V : Type} [StateEq V]

/-- `LevelOK`, decided. `cs` are the successors of `s` by each fairness action of `M`. -/
def levelB (fairM : List Fair) (cs : List (List V)) (recS : Bool) (r : List Nat) (s : V)
    (d : Nat) : Bool :=
  match tagOf fairM.length (r.take (d + 1)) with
  | .dead => d + 1 == r.length && !recS
  | .fair i => match fairM[i]?, cs[i]? with
    | some a, some l =>
      if d + 1 == r.length then enabledIn l s else a.strong && !enabledIn l s
    | _, _ => false

/-- A step to `s'` (rank `r'`) of the action that the class of level `d` is tagged with
leaves the class. -/
def leaveB (nf : Nat) (cs : List (List V)) (r r' : List Nat) (s' : V) (d : Nat) : Bool :=
  match tagOf nf (r.take (d + 1)) with
  | .dead => true
  | .fair i => match cs[i]? with
    | some l => !StateEq.mem s' l || decide (r'.take (d + 1) ≠ r.take (d + 1))
    | none => true

/-- What `levelB` decides, by the tag of the class. -/
theorem levelB_sound {fairM : List Fair} {cs : List (List V)} {recS : Bool} {r : List Nat}
    {s : V} {d : Nat} (h : levelB fairM cs recS r s d = true) :
    match tagOf fairM.length (r.take (d + 1)) with
    | .dead => d + 1 = r.length ∧ recS = false
    | .fair i => ∃ a l, fairM[i]? = some a ∧ cs[i]? = some l ∧
        if d + 1 = r.length then enabledIn l s = true
        else a.strong = true ∧ enabledIn l s = false := by
  unfold levelB at h
  split
  · next ht =>
    rw [ht] at h
    simpa using h
  · next i ht =>
    rw [ht] at h
    simp only at h
    split at h
    · next a l ha hl =>
      refine ⟨a, l, ha, hl, ?_⟩
      by_cases hd : d + 1 = r.length
      · simpa [hd] using h
      · simpa [hd] using h
    · cases h

/-- A step of the action that tags the class of level `d` leaves the class. -/
theorem leaveB_sound {nf : Nat} {cs : List (List V)} {r r' : List Nat} {s' : V} {d i : Nat}
    {l : List V} (h : leaveB nf cs r r' s' d = true) (ht : tagOf nf (r.take (d + 1)) = .fair i)
    (hl : cs[i]? = some l) (hm : s' ∈ l) : r'.take (d + 1) ≠ r.take (d + 1) := by
  unfold leaveB at h
  rw [ht] at h
  simp only [hl, StateEq.mem_iff.2 hm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact h

/-- The sub-action condition at `s`, decided: each fairness action of the model that is enabled
(successors `cs`) has a state-changing step among the successors `nx` of `next`. -/
def subB (nx : List V) (cs : List (List V)) (s : V) : Bool :=
  cs.all fun l => !enabledIn l s || l.any fun v => !StateEq.eq v s && StateEq.mem v nx

theorem subB_iff {nx : List V} {cs : List (List V)} {s : V} :
    subB nx cs s = true ↔ ∀ l ∈ cs, (∃ v ∈ l, v ≠ s) → ∃ v ∈ l, v ≠ s ∧ v ∈ nx := by
  simp only [subB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    Bool.and_eq_true, StateEq.mem_iff]
  refine forall₂_congr fun l _ => ⟨fun h he => ?_, fun h => ?_⟩
  · rcases h with h | ⟨v, hv, hne, hn⟩
    · rw [enabledIn_true.2 he] at h; cases h
    · exact ⟨v, hv, fun e => (by rw [StateEq.eq_iff.2 e] at hne; cases hne), hn⟩
  · by_cases he : enabledIn l s = true
    · obtain ⟨v, hv, hne, hn⟩ := h (enabledIn_true.1 he)
      exact Or.inr ⟨v, hv, Bool.eq_false_iff.2 fun e => hne (StateEq.eq_iff.1 e), hn⟩
    · exact Or.inl (by simpa using he)

end StateEq

/-- The `ExitRep` obligations of `A`'s condition `j` (`b`, with successors `bl` at the image
`u` of `s`) at `s`, whose state-changing successors are `ms`. -/
def obAt (M : Model) (h : Hints) (cs : List (List Val)) (s u : Val) (ms : List Val) (j : Nat)
    (b : Fair) (bl : List Val) : Bool :=
  let en := enabledIn bl u
  !(b.strong || en) ||
    (let r := h.rk j s
     decide (0 < r.length) && decide (r.length ≤ h.depth) &&
     (List.range r.length).all (levelB M.fairness cs (!b.strong || en) r s) &&
     ms.all fun s' =>
       let u' := h.map s'
       !(b.strong || (h.en s').getD j false) || (memB u' bl && !eqB u' u) ||
         (let r' := h.rk j s'
          noUpB r' r && (List.range r.length).all (leaveB M.fairness.length cs r r' s')))

theorem subB_sound {M : Model} {s : Val}
    (h : subB (succs M.next s) (M.fairness.map fun a => succs a.act s) s = true) :
    ∀ a ∈ M.Fairness, Enabled a.act s → ∃ s', NonStutterStep a.act s s' ∧ M.Next s s' := by
  intro a ha he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  obtain ⟨v, hv, hne, hn⟩ := subB_iff.1 h _ (List.mem_map_of_mem hb)
    (enabledIn_true.1 (enabledIn_iff.2 he))
  exact ⟨v, ⟨mem_succs.1 (memB_iff.2 hv), hne⟩, mem_succs.1 (memB_iff.2 hn)⟩

/-- What `checkRefine` checks at one state. -/
def refineAt (M A : Model) (f : Expr) (h : Hints) (s : Val) : Bool :=
  let u := h.map s
  let nx := succs M.next s
  let bs := A.fairness.map (fun b => succs b.act u)
  let cs := M.fairness.map (fun a => succs a.act s)
  let ms := nx.filter (fun s' => !eqB s' s)
  isOkEq (eval (Model.env s) f) u &&
  (let an := succs A.next u
   nx.all fun s' => let u' := h.map s'; eqB u' u || memB u' an) &&
  decide (h.en s = bs.map (fun l => enabledIn l u)) &&
  ((List.range A.fairness.length).all fun j =>
    match A.fairness[j]?, bs[j]? with
    | some b, some bl => obAt M h cs s u ms j b bl
    | _, _ => false) &&
  subB nx cs s

/-- `checkTree` on `t`; initial states map to initial states of `A`; `refineAt` at every state,
which includes the sub-action condition of `M`'s fairness. -/
def checkRefine (M A : Model) (f : Expr) (t : VTree) (h : Hints) : Bool :=
  checkTree M t &&
  (let ai := (evA (fun _ => none) A.init).1
   (evA (fun _ => none) M.init).1.all fun s => memB (h.map s) ai) &&
  t.all (refineAt M A f h)

/-! ## Soundness -/

section Sound

variable {M A : Model} {f : Expr} {t : VTree} {h : Hints}

/-- What `refineAt` gives at a state, with the hints still in it. -/
structure AtFacts (M A : Model) (f : Expr) (h : Hints) (s : Val) : Prop where
  map : eval (Model.env s) f = .ok (h.map s)
  step : ∀ s', M.Next s s' → h.map s' = h.map s ∨ A.Next (h.map s) (h.map s')
  en : h.en s = A.fairness.map (fun b => enabledIn (succs b.act (h.map s)) (h.map s))
  ob : ∀ j b, A.fairness[j]? = some b →
    obAt M h (M.fairness.map (fun a => succs a.act s)) s (h.map s)
      ((succs M.next s).filter (fun s' => !eqB s' s)) j b (succs b.act (h.map s)) = true
  sub : subB (succs M.next s) (M.fairness.map fun a => succs a.act s) s = true

theorem refineAt_facts {s : Val} (hc : refineAt M A f h s = true) : AtFacts M A f h s := by
  simp only [refineAt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, isOkEq_iff,
    Bool.or_eq_true, List.mem_range, List.map_map] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  refine ⟨h1, fun s' hs' => ?_, by rw [h3]; rfl, fun j b hb => ?_, h5⟩
  · rcases h2 s' (memB_iff.1 (mem_succs.2 hs')) with h | h
    · exact Or.inl (eqB_iff.1 h)
    · exact Or.inr (mem_succs.1 h)
  · have hj : j < A.fairness.length := (List.getElem?_eq_some_iff.1 hb).1
    have := h4 j hj
    rw [hb, List.getElem?_map, hb] at this
    exact this

theorem en_getD {s : Val} (hs : AtFacts M A f h s) {j : Nat} {b : Fair}
    (hb : A.fairness[j]? = some b) :
    (h.en s).getD j false = enabledIn (succs b.act (h.map s)) (h.map s) := by
  rw [hs.en, List.getD_eq_getElem?_getD, List.getElem?_map, hb]; rfl

theorem checkRefine_sound (hc : checkRefine M A f t h = true) : ClosedRefines M A f := by
  simp only [checkRefine, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨hT, hI⟩, hA⟩ := hc
  obtain ⟨hInit, hClosed⟩ := checkTree_closed hT
  have hat : ∀ s, s ∈ t.toList → AtFacts M A f h s := fun s hs =>
    refineAt_facts (VTree.all_sound hA s hs)
  have hmap : ∀ s, s ∈ t.toList → mapAt f s = h.map s := fun s hs => by
    unfold mapAt; rw [(hat s hs).map]
  refine ⟨checkTree_sound M t hT, machineClosed_of_subAction fun s hs =>
    subB_sound (hat s (checkTree_reach hT s hs)).sub, fun σ hσ => ?_⟩
  have hfb : A.FairBehavior (fun k => mapAt f (σ k)) := by
    refine refines_rep (X := Val) (R := (· = ·)) (T := (· ∈ t.toList)) ?_ ?_ ?_ σ hσ
    · intro s hs
      refine ⟨?_, s, rfl, hInit s hs⟩
      rw [hmap s (hInit s hs)]
      have := memB_sound (hI s (by rw [evA_eq]; exact hs))
      rw [evA_eq] at this; exact this
    · rintro s x s' rfl hx hn
      have hx' := hClosed s s' hx hn
      refine ⟨?_, s', rfl, hx'⟩
      rw [hmap s hx, hmap s' hx']
      rcases (hat s hx).step s' hn with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro b' hb'
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hb'
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hbm
      have hbj : A.fairness[j]? = some A.fairness[j] := List.getElem?_eq_getElem hj
      generalize A.fairness[j] = b at hbj
      -- What `obAt` gives at a state of the tree in the region.
      have hob : ∀ s, s ∈ t.toList → ObU b.on (mapAt f) s →
          (0 < (h.rk j s).length ∧ (h.rk j s).length ≤ h.depth ∧
            ∀ d, d < (h.rk j s).length →
              levelB M.fairness (M.fairness.map (fun a => succs a.act s))
                (!b.strong || enabledIn (succs b.act (h.map s)) (h.map s)) (h.rk j s) s d = true) ∧
          ∀ s', M.Next s s' → s' ≠ s → ObU b.on (mapAt f) s' → ObEdge b.on (mapAt f) s s' →
            noUpB (h.rk j s') (h.rk j s) = true ∧ ∀ d, d < (h.rk j s).length →
              leaveB M.fairness.length (M.fairness.map (fun a => succs a.act s)) (h.rk j s)
                (h.rk j s') s' d = true := by
        intro s hs hu
        have hin : (b.strong || enabledIn (succs b.act (h.map s)) (h.map s)) = true := by
          rcases hu with hu | hu
          · simp [show b.strong = true from hu]
          · rw [hmap s hs] at hu
            simp [enabledIn_iff.2 hu]
        have := (hat s hs).ob j b hbj
        simp only [obAt, hin, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, List.mem_range, Bool.or_eq_true, List.mem_filter,
          Bool.not_eq_true'] at this
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
        refine ⟨⟨h1, h2, h3⟩, fun s' hn hne hu' hedge => ?_⟩
        have hs' := hClosed s s' hs hn
        have hmem : s' ∈ succs M.next s := memB_iff.1 (mem_succs.2 hn)
        have hneB : eqB s' s = false := Bool.eq_false_iff.2 fun he => hne (eqB_iff.1 he)
        rcases h4 s' ⟨hmem, hneB⟩ with (hout | hstep) | hgood
        · rw [en_getD (hat s' hs') hbj] at hout
          rcases hu' with hu' | hu'
          · simp [show b.strong = true from hu'] at hout
          · rw [hmap s' hs'] at hu'
            simp [enabledIn_iff.2 hu'] at hout
        · exfalso
          apply hedge
          rw [hmap s hs, hmap s' hs']
          exact ⟨mem_succs.1 hstep.1, fun he => by rw [eqB_iff.2 he] at hstep; cases hstep.2⟩
        · exact hgood
      refine ⟨{ depth := h.depth, rk := h.rk j, tag := tagOf M.fairness.length,
                level := ?_, step := ?_ }⟩
      · rintro s x rfl hx hu
        obtain ⟨⟨h1, h2, h3⟩, -⟩ := hob s hx hu
        refine ⟨h1, h2, fun d hd => ?_⟩
        have hl := h3 d hd
        unfold levelB at hl
        unfold LevelOK
        have hlen : (M.Fairness).length = M.fairness.length := by simp [Model.Fairness]
        cases htag : tagOf M.fairness.length ((h.rk j s).take (d + 1)) with
        | dead =>
          rw [htag] at hl
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
            Bool.not_eq_false'] at hl
          refine ⟨hl.1, ?_⟩
          rintro (hr | hr)
          · have : b.strong = false := hr
            rw [this] at hl; cases hl.2.1
          · rw [hmap s hx] at hr
            rw [enabledIn_iff.2 hr] at hl; cases hl.2.2
        | fair i =>
          rw [htag] at hl
          simp only at hl
          cases hfa : M.fairness[i]? with
          | none => rw [hfa] at hl; cases hl
          | some a =>
            rw [hfa, List.getElem?_map, hfa] at hl
            simp only [Option.map_some] at hl
            refine ⟨a.on, by simp [Model.Fairness, List.getElem?_map, hfa], ?_⟩
            by_cases hd' : d + 1 = (h.rk j s).length
            · simp only [hd', beq_self_eq_true, ↓reduceIte] at hl ⊢
              exact enabledIn_iff.1 hl
            · have hbeq : (d + 1 == (h.rk j s).length) = false := by simpa using hd'
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                Bool.not_eq_true'] at hl
              simp only [hd', ↓reduceIte]
              exact ⟨hl.1, fun he => by
                rw [enabledIn_iff.2 he] at hl; cases hl.2⟩
      · rintro s x s' rfl hx hu hu' hn hne hedge
        obtain ⟨-, h4⟩ := hob s hx hu
        obtain ⟨hnu, hlv⟩ := h4 s' hn hne hu' hedge
        refine ⟨s', rfl, hClosed s s' hx hn, noUpB_sound hnu, fun d i a hd htag ha hact => ?_⟩
        have hl := hlv d hd
        simp only [Model.Fairness, List.getElem?_map] at ha
        cases hfa : M.fairness[i]? with
        | none => rw [hfa] at ha; cases ha
        | some a' =>
          rw [hfa] at ha
          simp only [Option.map_some, Option.some.injEq] at ha
          subst ha
          exact leaveB_sound hl htag (by rw [List.getElem?_map, hfa]; rfl)
            (memB_iff.1 (mem_succs.2 hact))
  have hreach : ∀ k, σ k ∈ t.toList := fun k =>
    checkTree_reach hT _ (reachable_of_behavior hσ.1 hσ.2.1 k)
  exact ⟨fun k => mapAt f (σ k), fun k => by
      show eval _ f = .ok (mapAt f (σ k))
      rw [hmap _ (hreach k)]; exact (hat _ (hreach k)).map,
    hfb⟩

end Sound

/-! ## What the sub-action condition excludes

A fairness action that is always enabled and that no step of the model takes leaves the model
without a fair behaviour. `Refines` then holds of every spec and every mapping, and
`checkRefine` rejects the model all the same. -/

/-- A model without a fair behaviour refines every spec under every mapping. -/
theorem refines_of_no_fairBehavior {M : Model} (h : ¬ ∃ σ, M.FairBehavior σ) (A : Model)
    (f : Expr) : Refines M A f :=
  fun σ hσ => absurd ⟨σ, hσ⟩ h

/-- Fairness condition `i` of `M` is enabled at every state of `t` and no step of `next` there
is a step of it, on a tree that `checkTree` accepts. -/
def phantomB (M : Model) (t : VTree) (i : Nat) : Bool :=
  checkTree M t &&
  match M.fairness[i]? with
  | some a => t.all fun s =>
    let l := succs a.act s
    enabledIn l s && (succs M.next s).all fun s' => eqB s' s || !memB s' l
  | none => false

theorem phantomB_sound {M : Model} {t : VTree} {i : Nat} (h : phantomB M t i = true) :
    ¬ ∃ σ, M.FairBehavior σ := by
  simp only [phantomB, Bool.and_eq_true] at h
  obtain ⟨hT, h⟩ := h
  split at h
  · next a ha =>
    rintro ⟨σ, h0, hN, hF⟩
    have hat : ∀ k, Enabled (Model.Act a.act) (σ k) ∧
        ¬ NonStutterStep (Model.Act a.act) (σ k) (σ (k + 1)) := by
      intro k
      have := VTree.all_sound h _ (checkTree_reach hT _ (reachable_of_behavior h0 hN k))
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
      refine ⟨enabledIn_iff.1 this.1, fun hs => ?_⟩
      rcases hN k with hn | he
      · rcases this.2 _ (memB_iff.1 (mem_succs.2 hn)) with he | hm
        · exact hs.2 (eqB_iff.1 he)
        · rw [mem_succs.2 hs.1] at hm; cases hm
      · exact hs.2 he
    have hf := hF a.on (List.mem_map_of_mem (List.mem_of_getElem? ha))
    unfold FairOn.Holds at hf
    have hstep : ¬ ∀ k, ∃ m, m ≥ k ∧ NonStutterStep a.on.act (σ m) (σ (m + 1)) := fun hs => by
      obtain ⟨m, -, hm⟩ := hs 0
      exact (hat m).2 hm
    split at hf
    · rcases hf with ⟨k, hk⟩ | hs
      · exact hk k (Nat.le_refl k) (hat k).1
      · exact hstep hs
    · rcases hf with hd | hs
      · obtain ⟨m, -, hm⟩ := hd 0
        exact hm (hat m).1
      · exact hstep hs
  · cases h

end Pipeline
