import Pipeline.MachineClosure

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

The check is written once, on `View`s of the two systems (`View.refineOK`), and proved once
(`View.refine_sound`) with `R s x := C s ∧ enc s = x`. Its hints are untrusted: the theorem
holds for all of them. `checkRefine` is the check on Typed TLA values (`Model.view`), where
`enc` is the identity; `Pipeline/IR/Refine.lean` has it on IR values.

Machine closure of the model's fairness is part of the verdict (`ClosedRefines`). The check on
views takes a flag for the sub-action condition at every state (`View.subB`); `checkRefine`
runs it with the flag and, where that fails, without it and with the exact test on the graph
of the states (`closedB`, `Pipeline/MachineClosure.lean`).
-/

namespace Pipeline

open TypedTLA

/-! ## The statement -/

/-- **The verdict "refines"**: on every fair behaviour of `M`, the mapping `f` evaluates at
every state, and the behaviour of its values is a fair behaviour of `A`. -/
def Refines (M A : Model) (f : Expr) : Prop :=
  ∀ σ, M.FairBehavior σ →
    ∃ τ : Behavior Val, (∀ k, M.ev (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ

/-- A machine-closed model with an initial state (as `Safe` says) has a fair behaviour. -/
theorem fairBehavior_exists {M : Model} (hm : MachineClosed M) (hs : Safe M) :
    ∃ σ, M.FairBehavior σ := by
  obtain ⟨s, hs⟩ := hs.1.2.2
  obtain ⟨σ, -, hσ⟩ := hm (fun _ => s) hs (fun _ => Or.inr rfl) 0
  exact ⟨σ, hσ⟩

/-- **What a passing refinement check proves**: the model is safe, its fairness is machine
closed, and it refines the spec under the mapping. -/
def ClosedRefines (M A : Model) (f : Expr) : Prop :=
  Safe M ∧ MachineClosed M ∧ Refines M A f

/-- **A proved refinement is not vacuous**: the model has a fair behaviour, and its image is a
fair behaviour of the spec. -/
theorem ClosedRefines.nonvacuous {M A : Model} {f : Expr} (h : ClosedRefines M A f) :
    ∃ σ, M.FairBehavior σ ∧
      ∃ τ : Behavior Val, (∀ k, M.ev (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ := by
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

/-! ### The same conditions without a view

`Pipeline.IR.RefineSym` checks a tree of orbit representatives, where a step is classified at
its target before renaming and the rank is read at the target's representative. That check is
not a `View` (`View.Sound` takes a function `enc`, injective on canonical states), so it
shares these conditions as functions of lists. They repeat `View.enabledIn`, `View.levelB`,
`View.leaveB` and `View.subB` below; one representation needs `View.Sound` over a relation. -/

/-- Decided equality and membership of states that are not read through a `View`: the IR
values of orbit representatives (`Pipeline.IR.RefineSym`). -/
class StateEq (V : Type) where
  eq : V → V → Bool
  mem : V → List V → Bool
  eq_iff : ∀ {x y : V}, eq x y = true ↔ x = y
  mem_iff : ∀ {x : V} {l : List V}, mem x l = true ↔ x ∈ l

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

/-- The untrusted part of a refinement check, on representations `X` of the model's states and
`Xa` of the spec's. -/
structure Hints (X Xa : Type) where
  /-- The mapping's value at each state. Checked at every state of the tree. -/
  map : X → Xa
  /-- Per fairness condition of the spec: whether it is enabled at the state's image. Checked
  at every state of the tree. -/
  en : X → List Bool
  /-- Per fairness condition of the spec, the rank of each state. Not checked: any rank is
  sound. -/
  rk : Nat → X → List Nat
  /-- A bound on the ranks' lengths. -/
  depth : Nat
  /-- The position of a state in the tree's list, for the exact machine-closure test. Not
  checked: an edge to a state it misnames is a stutter (`closureGraph`). -/
  ix : X → Nat := fun _ => 0

namespace View

variable {X Xa : Type} (V : View X) (W : View Xa)

/-- The successors of `x` by each fairness action. -/
def fairSuccs (x : X) : Option (List (List X)) := allOk (V.fair.map fun a => a.2 x)

/-- `LevelOK`, decided. `cs` are the successors of `x` by each fairness action. -/
def levelB (cs : List (List X)) (recS : Bool) (r : List Nat) (x : X) (d : Nat) : Bool :=
  match tagOf V.fair.length (r.take (d + 1)) with
  | .dead => d + 1 == r.length && !recS
  | .fair i => match V.fair[i]?, cs[i]? with
    | some a, some l =>
      if d + 1 == r.length then V.enabledIn l x else a.1 && !V.enabledIn l x
    | _, _ => false

/-- A step to `x'` (rank `r'`) of the action that the class of level `d` is tagged with
leaves the class. -/
def leaveB (cs : List (List X)) (r r' : List Nat) (x' : X) (d : Nat) : Bool :=
  match tagOf V.fair.length (r.take (d + 1)) with
  | .dead => true
  | .fair i => match cs[i]? with
    | some l => !memBy V.cmp x' l || decide (r'.take (d + 1) ≠ r.take (d + 1))
    | none => true

/-- The `ExitRep` obligations of the spec's condition `j` (strong or not, with successors `bl`
at the image `u` of `x`) at `x`, whose state-changing successors are `ms`. -/
def obAt (h : Hints X Xa) (cs : List (List X)) (x : X) (u : Xa) (ms : List X) (j : Nat)
    (strong : Bool) (bl : List Xa) : Bool :=
  let en := W.enabledIn bl u
  !(strong || en) ||
    (let r := h.rk j x
     decide (0 < r.length) && decide (r.length ≤ h.depth) &&
     (List.range r.length).all (V.levelB cs (!strong || en) r x) &&
     ms.all fun x' =>
       let u' := h.map x'
       !(strong || (h.en x').getD j false) || (memBy W.cmp u' bl && !W.eq u' u) ||
         (let r' := h.rk j x'
          noUpB r' r && (List.range r.length).all (V.leaveB cs r r' x')))

/-- The sub-action condition at `x`, decided: each fairness action that is enabled (successors
`cs`) has a state-changing step among the successors `nx` of `next`. -/
def subB (nx : List X) (cs : List (List X)) (x : X) : Bool :=
  cs.all fun l => !V.enabledIn l x || l.any fun y => !V.eq y x && memBy V.cmp y nx

/-- What the refinement check checks at one state; with `sub`, the sub-action condition too.
`mapv` is the mapping. -/
def refineAt (mapv : X → Option Xa) (h : Hints X Xa) (sub : Bool) (x : X) : Bool :=
  let u := h.map x
  match V.next x, V.fairSuccs x, mapv x, W.next u, W.fairSuccs u with
  | some nx, some cs, some u0, some an, some bs =>
    W.eq u0 u &&
    (nx.all fun x' => let u' := h.map x'; W.eq u' u || memBy W.cmp u' an) &&
    decide (h.en x = bs.map (fun l => W.enabledIn l u)) &&
    ((List.range bs.length).all fun j =>
      match W.fair[j]?, bs[j]? with
      | some b, some bl => V.obAt W h cs x u (nx.filter fun x' => !V.eq x' x) j b.1 bl
      | _, _ => false) &&
    (!sub || V.subB nx cs x)
  | _, _, _, _, _ => false

/-- Initial states map to initial states of the spec; `refineAt` at every state, which with
`sub` includes the sub-action condition of the model's fairness. Without it the caller shows
machine closure another way (`closedB`). -/
def refineOK (mapv : X → Option Xa) (t : Tree X) (h : Hints X Xa) (sub : Bool := true) : Bool :=
  (match V.init, W.init with
   | some i, some ai => i.all fun x => memBy W.cmp (h.map x) ai
   | _, _ => false) &&
  t.all (V.refineAt W mapv h sub)

/-- **The view's fairness conditions are the system's**, in order. -/
def FairSound {S : Type} (V : View X) (enc : S → X) (C : S → Prop) (fair : List (FairOn S)) :
    Prop :=
  V.fair.length = fair.length ∧ ∀ (i : Nat) a o, fair[i]? = some a → V.fair[i]? = some o →
    o.1 = a.strong ∧ ActSound enc C a.act o.2

end View

/-! ## Soundness -/

section Sound

variable {S Sa X Xa : Type} {V : View X} {W : View Xa} {enc : S → X} {C I : S → Prop}
  {N : S → S → Prop} {fair : List (FairOn S)} {encA : Sa → Xa} {Ca Ia : Sa → Prop}
  {Na : Sa → Sa → Prop} {fairA : List (FairOn Sa)} {F : S → Sa} {mapv : X → Option Xa}
  {t : Tree X} {h : Hints X Xa} {sub : Bool}

/-- The successors by fairness condition `i`, among those of all of them. -/
theorem View.FairSound.lists (hf : V.FairSound enc C fair) {s : S} {cs : List (List X)}
    (hc : C s) (hcs : V.fairSuccs (enc s) = some cs) {i : Nat} {a : FairOn S}
    (ha : fair[i]? = some a) :
    ∃ o l, V.fair[i]? = some o ∧ o.1 = a.strong ∧ cs[i]? = some l ∧ Lists enc C (a.act s) l := by
  have hi : i < V.fair.length := by rw [hf.1]; exact (List.getElem?_eq_some_iff.1 ha).1
  have ho : V.fair[i]? = some V.fair[i] := List.getElem?_eq_getElem hi
  obtain ⟨hst, hact⟩ := hf.2 i a _ ha ho
  obtain ⟨l, hl, hcl⟩ := (allOk_some hcs).2 i (V.fair[i].2 (enc s)) (by
    rw [List.getElem?_map, ho]; rfl)
  exact ⟨_, l, ho, hst, hcl, hact s l hc hl⟩

/-- What `refineAt` read at a state, and what it checked there, with the hints still in it. -/
structure AtFacts (V : View X) (W : View Xa) (mapv : X → Option Xa) (h : Hints X Xa)
    (sub : Bool) (x : X) (nx : List X) (cs : List (List X)) (an : List Xa)
    (bs : List (List Xa)) : Prop where
  next : V.next x = some nx
  fair : V.fairSuccs x = some cs
  map : mapv x = some (h.map x)
  nextA : W.next (h.map x) = some an
  fairA : W.fairSuccs (h.map x) = some bs
  step : ∀ x' ∈ nx, h.map x' = h.map x ∨ h.map x' ∈ an
  en : h.en x = bs.map (fun l => W.enabledIn l (h.map x))
  ob : ∀ j b bl, W.fair[j]? = some b → bs[j]? = some bl →
    V.obAt W h cs x (h.map x) (nx.filter fun x' => !V.eq x' x) j b.1 bl = true
  sub : sub = true → V.subB nx cs x = true

theorem View.refineAt_facts (hW : Exact W.cmp) {x : X}
    (hc : V.refineAt W mapv h sub x = true) :
    ∃ nx cs an bs, AtFacts V W mapv h sub x nx cs an bs := by
  dsimp only [View.refineAt] at hc
  split at hc
  · next nx cs u0 an bs h1 h2 h3 h4 h5 =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      List.mem_range] at hc
    obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := hc
    refine ⟨nx, cs, an, bs, h1, h2, ?_, h4, h5, fun x' hx' => ?_, e3, fun j b bl hb hbl => ?_,
      fun e => by subst e; simpa using e5⟩
    · rw [h3, (eqBy_iff hW).1 e1]
    · rcases e2 x' hx' with e | e
      · exact Or.inl ((eqBy_iff hW).1 e)
      · exact Or.inr ((memBy_iff hW).1 e)
    · have := e4 j (List.getElem?_eq_some_iff.1 hbl).1
      rw [hb, hbl] at this
      exact this
  · cases hc

/-- **Refinement on views**: `refines_rep` with a state represented by its encoding, and (with
`sub`) the sub-action condition of the model's fairness at its reachable states. `F` is the
mapping, which `mapv` computes on representations. -/
theorem View.refine_sound (hV : V.Sound enc C I N) (hVf : V.FairSound enc C fair)
    (hW : W.Sound encA Ca Ia Na) (hWf : W.FairSound encA Ca fairA)
    (hF : ∀ s u, C s → mapv (enc s) = some u → Ca (F s) ∧ encA (F s) = u)
    (hT : Closed enc C I N (· ∈ t.toList)) (hc : V.refineOK W mapv t h sub = true) :
    (sub = true → SubAction N fair (Reachable I N)) ∧
      ∀ σ, FairBehavior I N fair σ → FairBehavior Ia Na fairA (fun k => F (σ k)) := by
  simp only [View.refineOK, Bool.and_eq_true] at hc
  obtain ⟨hI, hA⟩ := hc
  have hat : ∀ s, enc s ∈ t.toList →
      ∃ nx cs an bs, AtFacts V W mapv h sub (enc s) nx cs an bs :=
    fun s hs => View.refineAt_facts hW.cmp (Tree.all_sound hA _ hs)
  have hmap : ∀ s, C s → enc s ∈ t.toList → Ca (F s) ∧ h.map (enc s) = encA (F s) := by
    intro s hc hs
    obtain ⟨_, _, _, _, f⟩ := hat s hs
    exact ⟨(hF s _ hc f.map).1, (hF s _ hc f.map).2.symm⟩
  refine ⟨fun hsb s hr a ha he => ?_, fun σ hσ => ?_⟩
  · obtain ⟨hc, hs⟩ := hT.reach hr
    obtain ⟨nx, cs, _, _, f⟩ := hat s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨o, l, -, -, hcl, hL⟩ := hVf.lists hc f.fair (List.getElem?_eq_getElem hi)
    have hsub := f.sub hsb
    simp only [View.subB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
      Bool.and_eq_true] at hsub
    rcases hsub l (List.mem_of_getElem? hcl) with hd | ⟨y, hy, hne, hn⟩
    · rw [(hL.enabled hV hc).2 he] at hd; cases hd
    · obtain ⟨s', hact, hc', rfl⟩ := hL.dec hy
      exact ⟨s', ⟨hact, fun e => by rw [e, hV.eq_iff.2 rfl] at hne; cases hne⟩,
        ((hV.next s nx hc f.next).mem hV hc').1 hn⟩
  · refine refines_rep (R := fun s x => C s ∧ enc s = x) (T := (· ∈ t.toList)) ?_ ?_ ?_ σ hσ
    · intro s hs
      obtain ⟨hc, ht⟩ := hT.init s hs
      refine ⟨?_, enc s, ⟨hc, rfl⟩, ht⟩
      split at hI
      · next i ai hi hai =>
        have := List.all_eq_true.1 hI _ ((hV.init i hi).1 s hs).2
        rw [(hmap s hc ht).2] at this
        exact ((hW.init ai hai).mem hW (hmap s hc ht).1).1 this
      · cases hI
    · rintro s x s' ⟨hc, rfl⟩ hx hn
      obtain ⟨hc', hx'⟩ := hT.step s s' hc hx hn
      refine ⟨?_, enc s', ⟨hc', rfl⟩, hx'⟩
      obtain ⟨nx, _, an, _, f⟩ := hat s hx
      have hLa : Lists encA Ca (Na (F s)) an :=
        hW.next (F s) an (hmap s hc hx).1 (by rw [← (hmap s hc hx).2]; exact f.nextA)
      rcases f.step _ ((hV.next s nx hc f.next).1 s' hn).2 with e | e
      · rw [(hmap s hc hx).2, (hmap s' hc' hx').2] at e
        exact Or.inr (hW.inj _ _ (hmap s' hc' hx').1 (hmap s hc hx).1 e)
      · rw [(hmap s' hc' hx').2] at e
        exact Or.inl ((hLa.mem hW (hmap s' hc' hx').1).1 (hW.mem_iff.2 e))
    · intro b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
      have hbj : fairA[j]? = some fairA[j] := List.getElem?_eq_getElem hj
      generalize fairA[j] = b at hbj
      -- The spec's condition `j` at the image of a state of the tree.
      have hB : ∀ s, C s → enc s ∈ t.toList → ∃ nx cs an bs o bl,
          AtFacts V W mapv h sub (enc s) nx cs an bs ∧ W.fair[j]? = some o ∧ o.1 = b.strong ∧
          bs[j]? = some bl ∧ (h.en (enc s)).getD j false = W.enabledIn bl (h.map (enc s)) ∧
          (W.enabledIn bl (h.map (enc s)) = true ↔ Enabled b.act (F s)) ∧
          ∀ s', C s' → enc s' ∈ t.toList →
            (memBy W.cmp (h.map (enc s')) bl = true ↔ b.act (F s) (F s')) := by
        intro s hc hs
        obtain ⟨nx, cs, an, bs, f⟩ := hat s hs
        obtain ⟨hca, hm⟩ := hmap s hc hs
        obtain ⟨o, bl, ho, hst, hbl, hL⟩ := hWf.lists hca (by rw [← hm]; exact f.fairA) hbj
        refine ⟨nx, cs, an, bs, o, bl, f, ho, hst, hbl, ?_, ?_, fun s' hc' hs' => ?_⟩
        · rw [f.en, List.getD_eq_getElem?_getD, List.getElem?_map, hbl]; rfl
        · rw [hm]; exact hL.enabled hW hca
        · rw [(hmap s' hc' hs').2]; exact hL.mem hW (hmap s' hc' hs').1
      -- What `obAt` gives at a state of the tree in the region.
      have hob : ∀ s, C s → enc s ∈ t.toList → ObU b F s → ∃ cs recS,
          V.fairSuccs (enc s) = some cs ∧ (ObRec b F s → recS = true) ∧
          (0 < (h.rk j (enc s)).length ∧ (h.rk j (enc s)).length ≤ h.depth ∧
            ∀ d, d < (h.rk j (enc s)).length →
              V.levelB cs recS (h.rk j (enc s)) (enc s) d = true) ∧
          ∀ s', N s s' → s' ≠ s → ObU b F s' → ObEdge b F s s' →
            noUpB (h.rk j (enc s')) (h.rk j (enc s)) = true ∧
              ∀ d, d < (h.rk j (enc s)).length →
                V.leaveB cs (h.rk j (enc s)) (h.rk j (enc s')) (enc s') d = true := by
        intro s hc hs hu
        obtain ⟨nx, cs, an, bs, o, bl, f, ho, hst, hbl, -, hen, hstep⟩ := hB s hc hs
        have hin : (o.1 || W.enabledIn bl (h.map (enc s))) = true := by
          rcases hu with hu | hu
          · simp [hst, show b.strong = true from hu]
          · simp [hen.2 hu]
        have := f.ob j o bl ho hbl
        simp only [View.obAt, hin, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.mem_filter,
          Bool.not_eq_true'] at this
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
        refine ⟨cs, _, f.fair, fun hr => ?_, ⟨h1, h2, h3⟩, fun s' hn hne hu' hedge => ?_⟩
        · rcases hr with hr | hr
          · simp [hst, show b.strong = false from hr]
          · simp [hen.2 hr]
        · obtain ⟨hc', hs'⟩ := hT.step s s' hc hs hn
          have hmem : enc s' ∈ nx := ((hV.next s nx hc f.next).1 s' hn).2
          have hneB : V.eq (enc s') (enc s) = false :=
            Bool.eq_false_iff.2 fun he => hne (hV.inj _ _ hc' hc (hV.eq_iff.1 he))
          rcases h4 _ ⟨hmem, hneB⟩ with (hout | hst') | hgood
          · obtain ⟨_, _, _, _, o', bl', -, ho', -, -, hget, hen', -⟩ := hB s' hc' hs'
            cases ho.symm.trans ho'
            rw [hget] at hout
            rcases hu' with hu' | hu'
            · simp [hst, show b.strong = true from hu'] at hout
            · simp [hen'.2 hu'] at hout
          · exfalso
            exact hedge ⟨(hstep s' hc' hs').1 hst'.1, fun he => by
              rw [(hmap s' hc' hs').2, (hmap s hc hs).2, he, hW.eq_iff.2 rfl] at hst'
              cases hst'.2⟩
          · exact hgood
      refine ⟨{ depth := h.depth, rk := h.rk j, tag := tagOf V.fair.length,
                level := ?_, step := ?_ }⟩
      · rintro s x ⟨hc, rfl⟩ hx hu
        obtain ⟨cs, recS, hcs, hrec, ⟨h1, h2, h3⟩, -⟩ := hob s hc hx hu
        refine ⟨h1, h2, fun d hd => ?_⟩
        have hl := h3 d hd
        unfold View.levelB at hl
        unfold LevelOK
        cases htag : tagOf V.fair.length ((h.rk j (enc s)).take (d + 1)) with
        | dead =>
          rw [htag] at hl
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hl
          exact ⟨hl.1, fun hr => by rw [hrec hr] at hl; cases hl.2⟩
        | fair i =>
          rw [htag] at hl
          simp only at hl
          split at hl
          · next o l ho hl' =>
            have hi : i < fair.length := by rw [← hVf.1]; exact (List.getElem?_eq_some_iff.1 ho).1
            have ha : fair[i]? = some fair[i] := List.getElem?_eq_getElem hi
            obtain ⟨o', l', ho', hst', hcl', hL⟩ := hVf.lists hc hcs ha
            cases ho.symm.trans ho'
            cases hl'.symm.trans hcl'
            refine ⟨fair[i], ha, ?_⟩
            by_cases hd' : d + 1 = (h.rk j (enc s)).length
            · simp only [hd', beq_self_eq_true, ↓reduceIte] at hl ⊢
              exact (hL.enabled hV hc).1 hl
            · have hbeq : (d + 1 == (h.rk j (enc s)).length) = false := by simpa using hd'
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                Bool.not_eq_true'] at hl
              simp only [hd', ↓reduceIte]
              exact ⟨by rw [← hst']; exact hl.1, fun he => by
                rw [(hL.enabled hV hc).2 he] at hl; cases hl.2⟩
          · cases hl
      · rintro s x s' ⟨hc, rfl⟩ hx hu hu' hn hne hedge
        obtain ⟨cs, recS, hcs, -, -, h4⟩ := hob s hc hx hu
        obtain ⟨hnu, hlv⟩ := h4 s' hn hne hu' hedge
        obtain ⟨hc', hx'⟩ := hT.step s s' hc hx hn
        refine ⟨enc s', ⟨hc', rfl⟩, hx', noUpB_sound hnu, fun d i a hd htag ha hact => ?_⟩
        have hl := hlv d hd
        unfold View.leaveB at hl
        rw [htag] at hl
        obtain ⟨o, l, -, -, hcl, hL⟩ := hVf.lists hc hcs ha
        simp only [hcl, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hl
        rcases hl with hl | hl
        · rw [(hL.mem hV hc').2 hact] at hl; cases hl
        · exact hl

end Sound

/-! ## The verdict, from views of two models -/

/-- The value of the mapping at `s` (a default where it errs; the check finds no such state). -/
def mapAt (M : Model) (f : Expr) (s : Val) : Val :=
  match M.ev (Model.env s) f with
  | .ok v => v
  | .err => default

/-- **`Refines` from the refinement check on any views of the two models**, and with `sub` the
sub-action condition of the model. `mapv` computes the mapping `f` on representations; `hT` is
the closure check's. -/
theorem View.refines {X Xa : Type} {V : View X} {W : View Xa} {M A : Model} {f : Expr}
    {enc : Val → X} {encA : Val → Xa} {C Ca : Val → Prop} {mapv : X → Option Xa} {t : Tree X}
    {h : Hints X Xa} {sub : Bool}
    (hV : V.Sound enc C M.Init M.Next) (hVf : V.FairSound enc C M.Fairness)
    (hW : W.Sound encA Ca A.Init A.Next) (hWf : W.FairSound encA Ca A.Fairness)
    (hF : ∀ s u, C s → mapv (enc s) = some u →
      ∃ v, M.ev (Model.env s) f = .ok v ∧ Ca v ∧ encA v = u)
    (hT : Closed enc C M.Init M.Next (· ∈ t.toList)) (hc : V.refineOK W mapv t h sub = true) :
    (sub = true → M.SubAction) ∧ Refines M A f := by
  have hF' : ∀ s u, C s → mapv (enc s) = some u →
      M.ev (Model.env s) f = .ok (mapAt M f s) ∧ Ca (mapAt M f s) ∧ encA (mapAt M f s) = u := by
    intro s u hs hu
    obtain ⟨v, hv, hcv, he⟩ := hF s u hs hu
    have : mapAt M f s = v := by unfold mapAt; rw [hv]
    rw [this]; exact ⟨hv, hcv, he⟩
  obtain ⟨hsub, hfb⟩ := View.refine_sound hV hVf hW hWf (F := mapAt M f)
    (fun s u hs hu => (hF' s u hs hu).2) hT hc
  refine ⟨hsub, fun σ hσ => ⟨fun k => mapAt M f (σ k), fun k => ?_, hfb σ hσ⟩⟩
  obtain ⟨hk, ht⟩ := hT.reach (reachable_of_behavior hσ.1 hσ.2.1 k)
  simp only [View.refineOK, Bool.and_eq_true] at hc
  obtain ⟨_, _, _, _, hf⟩ := View.refineAt_facts hW.cmp (Tree.all_sound hc.2 _ ht)
  exact (hF' _ _ hk hf.map).1

/-- **Every image steps in the spec without error**: at each reachable state of `M` the spec's
`next`, at the mapping's value, does not err. `Refines` reads the spec's `next` as the
successors it lists and is silent on an error; spock's engine takes the first branch of the
spec that matches a step. The verdict rejects a step whose image matches one branch while
another errs, and an image where the spec's `next` errs at all (F0019 S4b). The spec's `init`
does not err either: the initial states' check reads it the same way. -/
def ImagesOk (M A : Model) (f : Expr) : Prop :=
  (A.evA (fun _ => none) A.init).2 = false ∧
  ∀ s, Reachable M.Init M.Next s → ∀ u, M.ev (Model.env s) f = .ok u →
    (A.evA (Model.env u) A.next).2 = false

/-- A view of `A` whose `init` and `next` answer only where `A`'s do not err. -/
def NextOk {Xa : Type} (W : View Xa) (encA : Val → Xa) (Ca : Val → Prop) (A : Model) : Prop :=
  (∀ l, W.init = some l → (A.evA (fun _ => none) A.init).2 = false) ∧
  ∀ u l, Ca u → W.next (encA u) = some l → (A.evA (Model.env u) A.next).2 = false

/-- **`ImagesOk` from the refinement check on any views of the two models**: the check reads
the spec's `next` at the image of every state of the tree. -/
theorem View.imagesOk {X Xa : Type} {V : View X} {W : View Xa} {M A : Model} {f : Expr}
    {enc : Val → X} {encA : Val → Xa} {C Ca : Val → Prop} {mapv : X → Option Xa} {t : Tree X}
    {h : Hints X Xa} {sub : Bool} (hWc : Exact W.cmp) (hWok : NextOk W encA Ca A)
    (hF : ∀ s u, C s → mapv (enc s) = some u →
      ∃ v, M.ev (Model.env s) f = .ok v ∧ Ca v ∧ encA v = u)
    (hT : Closed enc C M.Init M.Next (· ∈ t.toList)) (hc : V.refineOK W mapv t h sub = true) :
    ImagesOk M A f := by
  simp only [View.refineOK, Bool.and_eq_true] at hc
  refine ⟨?_, fun s hs u hu => ?_⟩
  · have h1 := hc.1
    split at h1
    · next ai _ hai => exact hWok.1 ai hai
    · cases h1
  obtain ⟨hk, ht⟩ := hT.reach hs
  obtain ⟨_, _, an, _, hf⟩ := View.refineAt_facts hWc (Tree.all_sound hc.2 _ ht)
  obtain ⟨v, hv, hcv, he⟩ := hF s _ hk hf.map
  rw [hu] at hv
  cases hv
  exact hWok.2 u an hcv (he ▸ hf.nextA)

/-- **`ClosedRefines` from the refinement check on any views of the two models.** `mapv`
computes the mapping `f` on representations; `hSafe` and `hT` are the closure check's. -/
theorem View.closedRefines {X Xa : Type} {V : View X} {W : View Xa} {M A : Model} {f : Expr}
    {enc : Val → X} {encA : Val → Xa} {C Ca : Val → Prop} {mapv : X → Option Xa} {t : Tree X}
    {h : Hints X Xa} (hSafe : Safe M)
    (hV : V.Sound enc C M.Init M.Next) (hVf : V.FairSound enc C M.Fairness)
    (hW : W.Sound encA Ca A.Init A.Next) (hWf : W.FairSound encA Ca A.Fairness)
    (hF : ∀ s u, C s → mapv (enc s) = some u →
      ∃ v, M.ev (Model.env s) f = .ok v ∧ Ca v ∧ encA v = u)
    (hT : Closed enc C M.Init M.Next (· ∈ t.toList)) (hc : V.refineOK W mapv t h = true) :
    ClosedRefines M A f :=
  have hr := View.refines hV hVf hW hWf hF hT hc
  ⟨hSafe, machineClosed_of_subAction (hr.1 rfl), hr.2⟩

/-! ## On Typed TLA values -/

/-- The mapping as the check reads it. -/
def mapOf (M : Model) (f : Expr) (s : Val) : Option Val :=
  match M.ev (Model.env s) f with
  | .ok v => some v
  | .err => none

theorem mapOf_some {M : Model} {f : Expr} {s u : Val} (h : mapOf M f s = some u) :
    M.ev (Model.env s) f = .ok u := by
  unfold mapOf at h
  split at h
  · next v hv => cases h; exact hv
  · cases h

theorem Model.view_fair (M : Model) : M.view.FairSound id (fun _ => True) M.Fairness := by
  refine ⟨by simp [Model.view, Model.Fairness], fun i a o ha ho => ?_⟩
  simp only [Model.Fairness, Model.view, List.getElem?_map] at ha ho
  cases hf : M.fairness[i]? with
  | none => rw [hf] at ha; cases ha
  | some b =>
    rw [hf] at ha ho
    cases ha; cases ho
    exact ⟨rfl, actSound_succs M b.act⟩

/-- `checkTree` on `t`, the refinement check on the two models' views, and machine closure of
`M`'s fairness: the sub-action condition at every state, or else the exact test on the graph
of the states (`closedB`). -/
def checkRefine (M A : Model) (f : Expr) (t : VTree) (h : Hints Val Val) : Bool :=
  checkTree M t &&
  (M.view.refineOK A.view (mapOf M f) t h ||
    (M.view.refineOK A.view (mapOf M f) t h false && closedB M t.toList h.ix))

theorem checkRefine_sound {M A : Model} {f : Expr} {t : VTree} {h : Hints Val Val}
    (hc : checkRefine M A f t h = true) : ClosedRefines M A f := by
  simp only [checkRefine, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hT, hc⟩ := hc
  have hr : ∀ {sub}, M.view.refineOK A.view (mapOf M f) t h sub = true →
      (sub = true → M.SubAction) ∧ Refines M A f := fun hc =>
    View.refines M.view_sound M.view_fair A.view_sound A.view_fair
      (fun s u _ hu => ⟨u, mapOf_some hu, trivial, rfl⟩) (checkTree_closed hT) hc
  rcases hc with hc | ⟨hc, hcl⟩
  · exact ⟨checkTree_sound M t hT, machineClosed_of_subAction ((hr hc).1 rfl), (hr hc).2⟩
  · exact ⟨checkTree_sound M t hT, closedB_sound (checkTree_reach hT) hcl, (hr hc).2⟩

theorem Model.view_nextOk (A : Model) : NextOk A.view id (fun _ => True) A :=
  ⟨fun _ h => (initOk_some h).2, fun _ _ _ h => (nextOk_some h).2⟩

/-- **A passing refinement check also proves `ImagesOk`.** -/
theorem checkRefine_imagesOk {M A : Model} {f : Expr} {t : VTree} {h : Hints Val Val}
    (hc : checkRefine M A f t h = true) : ImagesOk M A f := by
  simp only [checkRefine, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hT, hc⟩ := hc
  have hF : ∀ s u, (fun _ => True) s → mapOf M f (id s) = some u →
      ∃ v, M.ev (Model.env s) f = .ok v ∧ (fun _ => True) v ∧ id v = u :=
    fun s u _ hu => ⟨u, mapOf_some hu, trivial, rfl⟩
  rcases hc with hc | ⟨hc, -⟩
  · exact View.imagesOk Val.cmp_exact A.view_nextOk hF (checkTree_closed hT) hc
  · exact View.imagesOk Val.cmp_exact A.view_nextOk hF (checkTree_closed hT) hc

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
    let l := succs M a.act s
    M.view.enabledIn l s && (succs M M.next s).all fun s' => M.view.eq s' s || !memB s' l
  | none => false

theorem phantomB_sound {M : Model} {t : VTree} {i : Nat} (h : phantomB M t i = true) :
    ¬ ∃ σ, M.FairBehavior σ := by
  simp only [phantomB, Bool.and_eq_true] at h
  obtain ⟨hT, h⟩ := h
  split at h
  · next a ha =>
    rintro ⟨σ, h0, hN, hF⟩
    have hat : ∀ k, Enabled (M.Act a.act) (σ k) ∧
        ¬ NonStutterStep (M.Act a.act) (σ k) (σ (k + 1)) := by
      intro k
      have := VTree.all_sound h _ (checkTree_reach hT _ (reachable_of_behavior h0 hN k))
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
      refine ⟨enabledIn_iff.1 this.1, fun hs => ?_⟩
      rcases hN k with hn | he
      · rcases this.2 _ (mem_succs.2 hn) with he | hm
        · exact hs.2 (M.view_sound.eq_iff.1 he)
        · rw [memB_iff.2 (mem_succs.2 hs.1)] at hm; cases hm
      · exact hs.2 he
    have hf := hF (a.on M) (List.mem_map_of_mem (List.mem_of_getElem? ha))
    unfold FairOn.Holds at hf
    have hstep : ¬ ∀ k, ∃ m, m ≥ k ∧ NonStutterStep (a.on M).act (σ m) (σ (m + 1)) := fun hs => by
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
