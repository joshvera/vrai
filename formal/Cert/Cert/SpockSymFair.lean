/-
The fast mode of quotient certificates for Spock models with a symmetry (F0015 §4): the check
of the orbit representatives alone (`Ren.qcheck` of `Cert/Sym.lean`), with fairness instances
read through each edge's renaming, sound for the Spock `World` of `Cert/Spock.lean`.

`certifyQ` (`Cert/SpockSym.lean`) checks the orbit unfolding node by node. `certifyQS` checks
one node per orbit and never renames a state of the graph but to compare an edge's target.
It is sound because the oracle of a `World` is equivariant on the well-formed states where the
evaluator under a symmetry (`SpockIR.SymEval`) answers: `QFile.symS` is that instance of
`LiveSymOn`, from `evalS_rename`, `runActionS_rename` and agreement (`SpockIR.SymAgree`).

What `certifyQS` checks beside `qcheck`, each a Boolean:
* `QFile.grpOK`: every listed table is a renaming the model allows (`Ctx.renamingOk`), and
  the list is closed under composition and inverse (as functions on atoms).
* `QFile.instsOK`, for the spec's and the model's fairness instances: the instance found for
  a renamed instance has the same action, `changes` and strength and the renamed arguments;
  the arguments are well-formed; renaming instances is a group action.
* `World.totalS`: at every representative, its image and the states of its segments, the
  evaluator under a symmetry answers for every call the specs depend on.
The refinement mapping needs no check of its own: it is an expression of the model, so where
the evaluator under a symmetry answers for it, it commutes with the renamings, the spec's
states renamed by the same group.

Renaming is `SpockIR.Val.rename` (structural), not the `partial` one of `Cert/SpockSym.lean`.
Std only, Lean 4.36.
-/
import Cert.SpockSym

namespace SpockCert

open SpockIR LeslieSim

/-! ### Renaming by a table -/

/-- The renaming of values a table gives (`SpockIR.Renaming.ofTable`). -/
def rn (t : Renaming) (v : Val) : Val := SpockIR.Val.rename (.ofTable t) v

/-- Where a table sends atom `i` of type `t`. -/
def fOf (tb : Renaming) (t : TypeId) (i : Nat) : Nat := (SpockIR.Renaming.ofTable tb).f t i

/-- Well-formedness (`SpockIR.Val.WF`), as a Boolean. -/
def wfB (v : Val) : Bool := v.canon && Val.compat v v

theorem wfB_iff {v : Val} : wfB v = true ↔ Val.WF v := by
  simp [wfB, Val.WF]

/-- Renamings with the same images are equal. -/
theorem ren_ext {g h : SpockIR.Renaming} (hf : ∀ t i, g.f t i = h.f t i) : g = h := by
  have hfi : ∀ t i, g.fi t i = h.fi t i := fun t i => by
    have := g.left t (h.fi t i)
    rw [hf, h.right] at this
    exact this
  obtain ⟨f, fi, l, r⟩ := g
  obtain ⟨f', fi', l', r'⟩ := h
  have e1 : f = f' := funext fun t => funext (hf t)
  have e2 : fi = fi' := funext fun t => funext (hfi t)
  subst e1 e2
  rfl

theorem le_foldl_max : ∀ (l : List Nat) (a x : Nat), (x ≤ a ∨ x ∈ l) → x ≤ l.foldl max a
  | [], a, x, h => by
    rcases h with h | h
    · exact h
    · cases h
  | b :: l, a, x, h => by
    refine le_foldl_max l (max a b) x ?_
    rcases h with h | h
    · exact Or.inl (Nat.le_trans h (Nat.le_max_left ..))
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl (Nat.le_max_right ..)
      · exact Or.inr h

theorem permF_ge {img : List Nat} {i : Nat} (h : img.length ≤ i) : permF img i = i := by
  unfold permF
  split
  · exact tblAt_ge h
  · rfl

namespace QFile
variable (F : QFile)

/-! ### The group of a certificate: closure under composition and inverse, checked -/

/-- The types the group's tables list, and a bound on the atoms they move. -/
def tblTypes : List TypeId := F.grp.toList.flatMap fun tb => tb.map (·.1)
def tblBound : Nat := (F.grp.toList.flatMap fun tb => tb.map (·.2.length)).foldl max 0

theorem ren_mem (g : F.GE) : F.ren g = [] ∨ F.ren g ∈ F.grp.toList := by
  unfold ren
  split
  · exact Or.inl rfl
  · by_cases h : g.val - 1 < F.grp.size
    · right
      simp [Array.getD, h]
    · left
      simp [Array.getD, h]

/-- Outside the listed types and past the bound, no element moves an atom. -/
theorem fOf_fix (g : F.GE) {t : TypeId} {i : Nat} (h : t ∉ F.tblTypes ∨ F.tblBound ≤ i) :
    fOf (F.ren g) t i = i := by
  rcases F.ren_mem g with e | hm
  · rw [e]; rfl
  · show (match (F.ren g).lookup t with | some img => permF img i | none => i) = i
    cases hl : (F.ren g).lookup t with
    | none => rfl
    | some img =>
      have hin := mem_of_lookup hl
      rcases h with h | h
      · exact absurd (List.mem_flatMap.2 ⟨_, hm, List.mem_map.2 ⟨_, hin, rfl⟩⟩) h
      · refine permF_ge (Nat.le_trans (le_foldl_max _ 0 _ (Or.inr ?_)) h)
        exact List.mem_flatMap.2 ⟨_, hm, List.mem_map.2 ⟨_, hin, rfl⟩⟩

/-- Element `k` is `a` after `b`, as functions on atoms. -/
def isComp (k a b : F.GE) : Bool :=
  F.tblTypes.all fun t => (List.range F.tblBound).all fun i =>
    fOf (F.ren k) t i == fOf (F.ren a) t (fOf (F.ren b) t i)

/-- Element `k` undoes `a`. -/
def isInv (k a : F.GE) : Bool :=
  F.tblTypes.all fun t => (List.range F.tblBound).all fun i =>
    fOf (F.ren k) t (fOf (F.ren a) t i) == i

theorem isComp_sound {k a b : F.GE} (h : F.isComp k a b = true) :
    SpockIR.Renaming.ofTable (F.ren k) =
      (SpockIR.Renaming.ofTable (F.ren a)).comp (.ofTable (F.ren b)) := by
  refine ren_ext fun t i => ?_
  show fOf (F.ren k) t i = fOf (F.ren a) t (fOf (F.ren b) t i)
  by_cases hc : t ∈ F.tblTypes ∧ i < F.tblBound
  · simp only [isComp, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h t hc.1 i hc.2
  · have hx : t ∉ F.tblTypes ∨ F.tblBound ≤ i := by
      by_cases ht : t ∈ F.tblTypes
      · exact Or.inr (Nat.le_of_not_gt fun hi => hc ⟨ht, hi⟩)
      · exact Or.inl ht
    rw [F.fOf_fix k hx, F.fOf_fix b hx, F.fOf_fix a hx]

theorem isInv_sound {k a : F.GE} (h : F.isInv k a = true) :
    SpockIR.Renaming.ofTable (F.ren k) = (SpockIR.Renaming.ofTable (F.ren a)).inv := by
  have key : ∀ t i, fOf (F.ren k) t (fOf (F.ren a) t i) = i := fun t i => by
    by_cases hc : t ∈ F.tblTypes ∧ i < F.tblBound
    · simp only [isInv, List.all_eq_true, List.mem_range, beq_iff_eq] at h
      exact h t hc.1 i hc.2
    · have hx : t ∉ F.tblTypes ∨ F.tblBound ≤ i := by
        by_cases ht : t ∈ F.tblTypes
        · exact Or.inr (Nat.le_of_not_gt fun hi => hc ⟨ht, hi⟩)
        · exact Or.inl ht
      rw [F.fOf_fix a hx, F.fOf_fix k hx]
  refine ren_ext fun t i => ?_
  have := key t ((SpockIR.Renaming.ofTable (F.ren a)).fi t i)
  simp only [fOf] at this
  rw [(SpockIR.Renaming.ofTable (F.ren a)).right] at this
  exact this

/-- The product and the inverse, found among the elements; the identity if none is listed
    (then `grpOK` fails). -/
def mulS (a b : F.GE) : F.GE :=
  ((List.finRange (F.grp.size + 1)).find? fun k => F.isComp k a b).getD (F.toG 0)

def invS (a : F.GE) : F.GE :=
  ((List.finRange (F.grp.size + 1)).find? fun k => F.isInv k a).getD (F.toG 0)

/-- The group of the certificate, with the product and inverse found by `mulS` and `invS`. -/
def grpS : Grp where
  G := F.GE
  one := F.toG 0
  mul := F.mulS
  inv := F.invS
  elems := List.finRange _
  mem := List.mem_finRange

/-- **The check of the group**: the model allows every element (`Ctx.renamingOk`), and the
    elements are closed under inverse and composition. -/
def grpOK (c : Ctx) : Bool :=
  (List.finRange (F.grp.size + 1)).all fun a =>
    c.renamingOk (F.ren a) && F.isInv (F.invS a) a &&
      (List.finRange (F.grp.size + 1)).all fun b => F.isComp (F.mulS a b) a b

variable {F}

theorem grpOK_ok {c : Ctx} (h : F.grpOK c = true) (a : F.GE) :
    (SpockIR.Renaming.ofTable (F.ren a)).Ok c := by
  simp only [grpOK, List.all_eq_true, Bool.and_eq_true] at h
  exact .of_table (h a (List.mem_finRange a)).1.1

theorem grpOK_inv {c : Ctx} (h : F.grpOK c = true) (a : F.GE) :
    SpockIR.Renaming.ofTable (F.ren (F.invS a)) = (SpockIR.Renaming.ofTable (F.ren a)).inv := by
  simp only [grpOK, List.all_eq_true, Bool.and_eq_true] at h
  exact F.isInv_sound (h a (List.mem_finRange a)).1.2

theorem grpOK_mul {c : Ctx} (h : F.grpOK c = true) (a b : F.GE) :
    SpockIR.Renaming.ofTable (F.ren (F.mulS a b)) =
      (SpockIR.Renaming.ofTable (F.ren a)).comp (.ofTable (F.ren b)) := by
  simp only [grpOK, List.all_eq_true, Bool.and_eq_true] at h
  exact F.isComp_sound ((h a (List.mem_finRange a)).2 b (List.mem_finRange b))

theorem rn_mul {c : Ctx} (h : F.grpOK c = true) (a b : F.GE) {v : Val} (hv : Val.WF v) :
    rn (F.ren (F.mulS a b)) v = rn (F.ren a) (rn (F.ren b) v) := by
  simp only [rn]
  rw [grpOK_mul h, Val.rename_comp _ _ v hv]

theorem rn_inv_l {c : Ctx} (h : F.grpOK c = true) (a : F.GE) {v : Val} (hv : Val.WF v) :
    rn (F.ren (F.invS a)) (rn (F.ren a) v) = v := by
  simp only [rn]
  rw [grpOK_inv h, Val.rename_inv _ v hv]

theorem rn_inv_r {c : Ctx} (h : F.grpOK c = true) (a : F.GE) {v : Val} (hv : Val.WF v) :
    rn (F.ren a) (rn (F.ren (F.invS a)) v) = v := by
  simp only [rn]
  rw [grpOK_inv h]
  exact Val.rename_inv (SpockIR.Renaming.ofTable (F.ren a)).inv v hv

end QFile

/-! ### The calls of a `World`, under a symmetry -/

/-- `callFn`, by the evaluator under a symmetry. -/
def callFnS (c : Ctx) (f : FnId) (args : List Val) : M Val := do
  let some fn := c.prog.fns[f]? | throw (.unsupported s!"no function {f}")
  if args.length != fn.params || fn.params > fn.locals.length then
    throw (.unsupported s!"function {f} takes {fn.params} arguments, given {args.length}")
  evalS budget c maxDepth (Env.ofArgs args fn.locals.length) fn.body

/-- Agreement: a value under a symmetry is `callFn`'s. -/
theorem callFnS_ok {c : Ctx} {f : FnId} {args : List Val} {v : Val}
    (h : callFnS c f args = .ok v) : callFn c f args = .ok v := by
  unfold callFnS at h
  unfold callFn
  cases hf : c.prog.fns[f]? with
  | none => rw [hf] at h; cases h
  | some fn =>
    rw [hf] at h
    dsimp only at h ⊢
    split
    · rename_i hc; rw [if_pos hc] at h; cases h
    · rename_i hc
      rw [if_neg hc] at h
      exact evalS_ok h

/-- Equivariance of a call, errors included. -/
theorem callFnS_rename {c : Ctx} {g : SpockIR.Renaming} (hok : g.Ok c) (f : FnId)
    {args : List Val} (ha : ∀ v ∈ args, Val.WF v) :
    RelM (Val.RV g) (callFnS c f args) (callFnS c f (args.map (SpockIR.Val.rename g))) := by
  unfold callFnS
  cases c.prog.fns[f]? with
  | none => exact rfl
  | some fn =>
    dsimp only
    rw [List.length_map]
    split
    · exact rfl
    · exact (eqAt hok budget).eval maxDepth _ _ fn.body (RE.ofArgs ⟨rfl, ha⟩ _)

theorem callFnS_rename_ok {c : Ctx} {g : SpockIR.Renaming} (hok : g.Ok c) {f : FnId}
    {y v : Val} (hy : Val.WF y) (h : callFnS c f [y] = .ok v) :
    Val.WF v ∧ callFnS c f [y.rename g] = .ok (v.rename g) := by
  have r := callFnS_rename hok f (args := [y]) fun v hv => by
    rw [List.mem_singleton.1 hv]; exact hy
  rw [h] at r
  cases h' : callFnS c f [y.rename g] with
  | error e => rw [List.map_singleton, h'] at r; exact False.elim r
  | ok v' =>
    rw [List.map_singleton, h'] at r
    exact ⟨r.2, congrArg _ r.1⟩

theorem okB_iff {α : Type} {m : M α} : okB m = true ↔ ∃ a, m = .ok a := by
  cases m <;> simp [okB]

namespace World
variable (w : World)

/-- As `World.total`'s check of an instance, by the evaluator under a symmetry: the
    instance's steps at `x`, and its `changes` view of `x` and of every step. -/
def instOKS (i : Inst) (x : Val) : Bool :=
  match runActionS w.c maxDepth i.action (x :: i.args) with
  | .error _ => false
  | .ok ys =>
    match i.changes with
    | none => true
    | some ch => (x :: ys).all fun y => okB (callFnS w.c ch [y])

/-- A model state in the domain of the symmetry: well-formed, and the evaluator under a
    symmetry answers for its successors, its image and every helper. -/
def PcB (s : Val) : Bool :=
  wfB s && okB (w.c.successorsS s) && okB (callFnS w.c w.map [s]) &&
    w.helpers.all fun i => w.instOKS i s

/-- A spec state in the domain of the symmetry. -/
def PaB (a : Val) : Bool :=
  wfB a && okB (runActionS w.c maxDepth w.next [a]) && w.spec.all fun i => w.instOKS i a

end World

/-- The `changes` view of a state commutes with a renaming where the evaluator under a
    symmetry answers for it. -/
theorem view_rename (w : World) {g : SpockIR.Renaming} (hok : g.Ok w.c) {i j : Inst}
    (hch : j.changes = i.changes) {y : Val} (hy : Val.WF y)
    (h : ∀ ch, i.changes = some ch → okB (callFnS w.c ch [y]) = true) :
    Val.WF (w.view i y) ∧ w.view j (y.rename g) = (w.view i y).rename g := by
  unfold World.view
  rw [hch]
  cases hc : i.changes with
  | none => exact ⟨hy, rfl⟩
  | some ch =>
    obtain ⟨v, hv⟩ := okB_iff.1 (h ch hc)
    obtain ⟨hw, hv'⟩ := callFnS_rename_ok hok hy hv
    dsimp only
    rw [callFnS_ok hv, callFnS_ok hv']
    exact ⟨hw, rfl⟩

/-- What `instOKS` gives, for an instance `j` that is `i` with renamed arguments: the steps
    of `j` at the renamed state are the renamed steps of `i`, and the views commute. -/
structure InstRen (w : World) (g : SpockIR.Renaming) (i j : Inst) (x : Val) : Prop where
  ok : w.instOKS j (x.rename g) = true
  wf : ∀ y ∈ w.stepsOf i x, Val.WF y
  mem : ∀ t, t ∈ w.stepsOf j (x.rename g) ↔ ∃ y ∈ w.stepsOf i x, t = y.rename g
  view : ∀ y, y = x ∨ y ∈ w.stepsOf i x →
    Val.WF (w.view i y) ∧ w.view j (y.rename g) = (w.view i y).rename g

theorem inst_rename (w : World) {g : SpockIR.Renaming} (hok : g.Ok w.c) {i j : Inst} {x : Val}
    (hx : Val.WF x) (hargs : ∀ v ∈ i.args, Val.WF v) (hact : j.action = i.action)
    (hch : j.changes = i.changes) (hj : j.args = i.args.map (SpockIR.Val.rename g))
    (h : w.instOKS i x = true) : InstRen w g i j x := by
  unfold World.instOKS at h
  have r := runActionS_rename hok maxDepth i.action (args := x :: i.args) fun v hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hx
    · exact hargs v hv
  rw [List.map_cons, ← hj] at r
  cases hr : runActionS w.c maxDepth i.action (x :: i.args) with
  | error e => rw [hr] at h; cases h
  | ok ys =>
    rw [hr] at h r
    cases hr' : runActionS w.c maxDepth j.action (x.rename g :: j.args) with
    | error e => rw [hact] at hr'; rw [hr'] at r; exact False.elim r
    | ok ys' =>
      have hr'' := hr'
      rw [hact] at hr''
      rw [hr''] at r
      obtain ⟨hperm, -, hwf⟩ := r
      have hs : w.stepsOf i x = ys := by simp [World.stepsOf, runActionS_ok hr, orElse]
      have hs' : w.stepsOf j (x.rename g) = ys' := by
        simp [World.stepsOf, runActionS_ok hr', orElse]
      have hmem : ∀ t, t ∈ ys' ↔ ∃ y ∈ ys, t = y.rename g := fun t => by
        rw [hperm.mem_iff, List.mem_map]
        exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩⟩
      have hall : ∀ ch, i.changes = some ch → ∀ y, y = x ∨ y ∈ ys →
          okB (callFnS w.c ch [y]) = true := fun ch hc y hy => by
        rw [hc] at h
        simp only [List.all_eq_true, List.mem_cons] at h
        exact h y hy
      have hwfy : ∀ y, y = x ∨ y ∈ ys → Val.WF y := fun y hy => by
        rcases hy with rfl | hy
        · exact hx
        · exact hwf y hy
      refine ⟨?_, hs ▸ hwf, hs ▸ hs' ▸ hmem, fun y hy => view_rename w hok hch (hwfy y (hs ▸ hy))
        fun ch hc => hall ch hc y (hs ▸ hy)⟩
      unfold World.instOKS
      rw [hr', hch]
      cases hc : i.changes with
      | none => rfl
      | some ch =>
        simp only [List.all_eq_true, List.mem_cons]
        intro t ht
        have : ∃ y, (y = x ∨ y ∈ ys) ∧ t = y.rename g := by
          rcases ht with rfl | ht
          · exact ⟨x, Or.inl rfl, rfl⟩
          · obtain ⟨y, hy, e⟩ := (hmem t).1 ht
            exact ⟨y, Or.inr hy, e⟩
        obtain ⟨y, hy, rfl⟩ := this
        obtain ⟨v, hv⟩ := okB_iff.1 (hall ch hc y hy)
        exact okB_iff.2 ⟨_, (callFnS_rename_ok hok (hwfy y hy) hv).2⟩

/-- `<a>` of the renamed instance, between the renamed states. -/
theorem InstRen.angle {w : World} {g : SpockIR.Renaming} {i j : Inst} {x : Val}
    (r : InstRen w g i j x) {y : Val} (hy : Val.WF y) :
    w.angleB j (x.rename g) (y.rename g) = w.angleB i x y := by
  unfold World.angleB
  by_cases hm : y ∈ w.stepsOf i x
  · have h1 : memB y (w.stepsOf i x) = true := memB_iff.2 hm
    have h2 : memB (y.rename g) (w.stepsOf j (x.rename g)) = true :=
      memB_iff.2 ((r.mem _).2 ⟨y, hm, rfl⟩)
    obtain ⟨wy, ey⟩ := r.view y (Or.inr hm)
    obtain ⟨wx, ex⟩ := r.view x (Or.inl rfl)
    rw [h1, h2, ey, ex]
    simp only [Bool.true_and, decide_eq_decide]
    exact not_congr ⟨Val.rename_inj g wy wx, congrArg _⟩
  · have h1 : memB y (w.stepsOf i x) = false := by
      cases e : memB y (w.stepsOf i x)
      · rfl
      · exact absurd (memB_iff.1 e) hm
    have h2 : memB (y.rename g) (w.stepsOf j (x.rename g)) = false := by
      cases e : memB (y.rename g) (w.stepsOf j (x.rename g))
      · rfl
      · obtain ⟨z, hz, e'⟩ := (r.mem _).1 (memB_iff.1 e)
        rw [Val.rename_inj g hy (r.wf z hz) e'] at hm
        exact absurd hz hm
    rw [h1, h2]
    rfl

/-- Enabledness of `<a>` of the renamed instance, at the renamed state. -/
theorem InstRen.enabled {w : World} {g : SpockIR.Renaming} {i j : Inst} {x : Val}
    (r : InstRen w g i j x) : w.enabledB j (x.rename g) = w.enabledB i x := by
  unfold World.enabledB
  obtain ⟨wx, ex⟩ := r.view x (Or.inl rfl)
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, hne⟩
    obtain ⟨y, hy, rfl⟩ := (r.mem t).1 ht
    obtain ⟨-, ey⟩ := r.view y (Or.inr hy)
    refine ⟨y, hy, fun e => hne ?_⟩
    rw [ey, ex, e]
  · rintro ⟨y, hy, hne⟩
    obtain ⟨wy, ey⟩ := r.view y (Or.inr hy)
    refine ⟨_, (r.mem _).2 ⟨y, hy, rfl⟩, fun e => hne ?_⟩
    rw [ey, ex] at e
    exact Val.rename_inj g wy wx e

theorem relM_ok {α β : Type} {R : α → β → Prop} {r : M α} {r' : M β} (h : RelM R r r') {a : α}
    (ha : r = .ok a) : ∃ b, r' = .ok b ∧ R a b := by
  subst ha
  cases r' with
  | error e => exact False.elim h
  | ok b => exact ⟨b, rfl, h⟩

theorem all_fin {α : Type} {a : Array α} {p : α → Bool} :
    a.all p = true ↔ ∀ k : Fin a.size, p a[k] = true := by
  rw [Array.all_eq_true]
  exact ⟨fun h k => h k.1 k.2, fun h i hi => h ⟨i, hi⟩⟩

theorem mem_getD {α : Type} {A : Array (List α)} {p : α → Prop}
    (h : ∀ i (hi : i < A.size), ∀ x ∈ A[i], p x) {j : Nat} {a : α} (ha : a ∈ A.getD j []) :
    p a := by
  unfold Array.getD at ha
  split at ha
  · exact h j _ a ha
  · cases ha

/-- Membership in a list of renamed values. -/
theorem memB_ren {g : SpockIR.Renaming} {ys ys' : List Val}
    (hm : ∀ t, t ∈ ys' ↔ ∃ y ∈ ys, t = y.rename g) (hw : ∀ y ∈ ys, Val.WF y) {b : Val}
    (hb : Val.WF b) : memB (b.rename g) ys' = memB b ys := by
  apply Bool.eq_iff_iff.2
  rw [memB_iff, memB_iff, hm]
  constructor
  · rintro ⟨y, hy, e⟩
    rw [Val.rename_inj g hb (hw y hy) e]; exact hy
  · exact fun h => ⟨b, h, rfl⟩

theorem World.PcB_iff (w : World) {s : Val} : w.PcB s = true ↔
    Val.WF s ∧ okB (w.c.successorsS s) = true ∧ okB (callFnS w.c w.map [s]) = true ∧
      ∀ k : w.K, w.instOKS w.helpers[k] s = true := by
  simp only [World.PcB, Bool.and_eq_true, wfB_iff, all_fin]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

theorem World.PaB_iff (w : World) {a : Val} : w.PaB a = true ↔
    Val.WF a ∧ okB (runActionS w.c maxDepth w.next [a]) = true ∧
      ∀ i : w.I, w.instOKS w.spec[i] a = true := by
  simp only [World.PaB, Bool.and_eq_true, wfB_iff, all_fin]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-! ### Renaming fairness instances -/

namespace QFile
variable (F : QFile)

/-- Element `g` on the instances: `renInst` with the structural renaming. -/
def actI (insts : Array Inst) (g : F.GE) : Fin insts.size → Fin insts.size :=
  renInst insts (rn (F.ren g))

/-- **The check of a list of fairness instances.** Its arguments are well-formed; the
    instance found for instance `i` renamed by `g` has `i`'s action, `changes` and strength,
    and `i`'s arguments renamed by `g`; and renaming instances is a group action. So the list
    is closed under the renamings. -/
def instsOK (insts : Array Inst) : Bool :=
  (List.finRange insts.size).all fun i =>
    insts[i].args.all wfB &&
    (List.finRange (F.grp.size + 1)).all fun g =>
      decide (insts[F.actI insts g i].action = insts[i].action) &&
      decide (insts[F.actI insts g i].changes = insts[i].changes) &&
      decide (insts[F.actI insts g i].strong = insts[i].strong) &&
      decide (insts[F.actI insts g i].args = insts[i].args.map (rn (F.ren g))) &&
      decide (F.actI insts (F.invS g) (F.actI insts g i) = i) &&
      decide (F.actI insts g (F.actI insts (F.invS g) i) = i) &&
      (List.finRange (F.grp.size + 1)).all fun h =>
        decide (F.actI insts (F.mulS g h) i = F.actI insts g (F.actI insts h i))

/-- What `instsOK` checks. -/
structure InstsOK (insts : Array Inst) : Prop where
  wf : ∀ i : Fin insts.size, ∀ v ∈ insts[i].args, Val.WF v
  action : ∀ g i, insts[F.actI insts g i].action = insts[i].action
  changes : ∀ g i, insts[F.actI insts g i].changes = insts[i].changes
  strong : ∀ g i, insts[F.actI insts g i].strong = insts[i].strong
  args : ∀ g i, insts[F.actI insts g i].args = insts[i].args.map (rn (F.ren g))
  inv_l : ∀ g i, F.actI insts (F.invS g) (F.actI insts g i) = i
  inv_r : ∀ g i, F.actI insts g (F.actI insts (F.invS g) i) = i
  mul : ∀ g h i, F.actI insts (F.mulS g h) i = F.actI insts g (F.actI insts h i)

variable {F}

theorem instsOK_spec {insts : Array Inst} (h : F.instsOK insts = true) : F.InstsOK insts := by
  simp only [instsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hi := fun i => h i (List.mem_finRange i)
  have hg := fun g i => (hi i).2 g (List.mem_finRange g)
  exact {
    wf := fun i v hv => wfB_iff.1 ((hi i).1 v hv)
    action := fun g i => (hg g i).1.1.1.1.1.1
    changes := fun g i => (hg g i).1.1.1.1.1.2
    strong := fun g i => (hg g i).1.1.1.1.2
    args := fun g i => (hg g i).1.1.1.2
    inv_l := fun g i => (hg g i).1.1.2
    inv_r := fun g i => (hg g i).1.2
    mul := fun g k i => (hg g i).2 k (List.mem_finRange k) }

theorem InstsOK.laws {insts : Array Inst} (h : F.InstsOK insts) :
    GLaws F.grpS (F.actI insts) :=
  ⟨h.mul, h.inv_l, h.inv_r⟩

/-- The renamings of a certificate: states of the model and of the spec by the structural
    renaming of the element's table, instances by `actI`. -/
def renS (F : QFile) (w : World) : Ren w.oracle F.grpS where
  S := fun g => rn (F.ren g)
  A := fun g => rn (F.ren g)
  I := F.actI w.spec
  K := F.actI w.helpers

end QFile

/-! ### The oracle of a `World` is equivariant where the evaluator under a symmetry answers -/

section sym
variable {F : QFile} {w : World} (hg : F.grpOK w.c = true)
include hg

theorem insts_ren {insts : Array Inst} (hi : F.InstsOK insts) (g : F.GE) {x : Val}
    (hx : Val.WF x) (k : Fin insts.size) (h : w.instOKS insts[k] x = true) :
    InstRen w (.ofTable (F.ren g)) insts[k] insts[F.actI insts g k] x :=
  inst_rename w (QFile.grpOK_ok hg g) hx (hi.wf k) (hi.action g k) (hi.changes g k)
    (hi.args g k) h

theorem insts_all_ren {insts : Array Inst} (hi : F.InstsOK insts) (g : F.GE) {x : Val}
    (hx : Val.WF x) (h : ∀ k : Fin insts.size, w.instOKS insts[k] x = true)
    (k : Fin insts.size) : w.instOKS insts[k] (rn (F.ren g) x) = true := by
  have key : ∀ j : Fin insts.size, j = k → w.instOKS insts[j] (rn (F.ren g) x) = true →
      w.instOKS insts[k] (rn (F.ren g) x) = true := by
    rintro j rfl hh; exact hh
  exact key _ (hi.inv_r g k) (insts_ren hg hi g hx _ (h (F.actI insts (F.invS g) k))).ok

theorem PcB_ren (hk : F.InstsOK w.helpers) (g : F.GE) {s : Val} (h : w.PcB s = true) :
    w.PcB (rn (F.ren g) s) = true := by
  obtain ⟨hs, h1, h2, h3⟩ := w.PcB_iff.1 h
  have hok := QFile.grpOK_ok hg g
  refine w.PcB_iff.2 ⟨Val.wf_rename _ s hs, ?_, ?_, insts_all_ren hg hk g hs h3⟩
  · obtain ⟨l, hl⟩ := okB_iff.1 h1
    obtain ⟨l', hl', -⟩ := relM_ok (successorsS_rename hok hs) hl
    exact okB_iff.2 ⟨l', hl'⟩
  · obtain ⟨v, hv⟩ := okB_iff.1 h2
    exact okB_iff.2 ⟨_, (callFnS_rename_ok hok hs hv).2⟩

/-- The spec's successors of a renamed state are the renamed successors. -/
theorem abs_ren (g : F.GE) {a : Val} (ha : Val.WF a)
    (h : okB (runActionS w.c maxDepth w.next [a]) = true) :
    okB (runActionS w.c maxDepth w.next [rn (F.ren g) a]) = true ∧
      (∀ y ∈ w.absSucc a, Val.WF y) ∧
      ∀ t, t ∈ w.absSucc (rn (F.ren g) a) ↔ ∃ y ∈ w.absSucc a, t = rn (F.ren g) y := by
  obtain ⟨l, hl⟩ := okB_iff.1 h
  obtain ⟨l', hl', hp, -, hw⟩ := relM_ok (runActionS_rename (QFile.grpOK_ok hg g) maxDepth w.next
    (args := [a]) fun v hv => by rw [List.mem_singleton.1 hv]; exact ha) hl
  rw [List.map_singleton] at hl'
  have e : w.absSucc a = l := by simp [World.absSucc, runActionS_ok hl, orElse]
  have e' : w.absSucc (rn (F.ren g) a) = l' := by
    simp [World.absSucc, rn, runActionS_ok hl', orElse]
  rw [e, e']
  refine ⟨okB_iff.2 ⟨l', hl'⟩, hw, fun t => ?_⟩
  rw [hp.mem_iff, List.mem_map]
  exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩⟩

theorem PaB_ren (hi : F.InstsOK w.spec) (g : F.GE) {a : Val} (h : w.PaB a = true) :
    w.PaB (rn (F.ren g) a) = true := by
  obtain ⟨ha, h1, h2⟩ := w.PaB_iff.1 h
  exact w.PaB_iff.2 ⟨Val.wf_rename _ a ha, (abs_ren hg g ha h1).1, insts_all_ren hg hi g ha h2⟩

omit hg in
theorem mem_succL {w : World} {s s' : Val} {l : List Val} (h : w.c.successors s = .ok l) :
    s' ∈ w.succL s ↔ s' ∈ l ∧ s' ≠ s := by
  simp [World.succL, h, orElse]

/-- The model's successors of a state in the domain, as the evaluator under a symmetry lists
    them. -/
theorem succ_of_PcB {s : Val} (h : w.PcB s = true) :
    ∃ l, w.c.successorsS s = .ok l ∧ w.c.successors s = .ok l ∧ (∀ x ∈ l, Val.WF x) ∧
      ∀ s', s' ∈ w.succL s ↔ s' ∈ l ∧ s' ≠ s := by
  obtain ⟨hs, h1, -⟩ := w.PcB_iff.1 h
  obtain ⟨l, hl⟩ := okB_iff.1 h1
  obtain ⟨hpl, hw, -⟩ := successors_rename (QFile.grpOK_ok hg (F.toG 0)) hs hl
  exact ⟨l, hl, hpl, hw, fun s' => mem_succL hpl⟩

theorem succ_back (g : F.GE) {s s' : Val} (h : w.PcB s = true)
    (hs' : s' ∈ w.succL (rn (F.ren g) s)) : rn (F.ren (F.invS g)) s' ∈ w.succL s := by
  obtain ⟨hs, -⟩ := w.PcB_iff.1 h
  obtain ⟨l, hl, -, hw, hm⟩ := succ_of_PcB hg h
  obtain ⟨l', hl', hm'⟩ := successors_rename_mem (QFile.grpOK_ok hg g) hs hl
  have hs2 : s' ∈ l' ∧ s' ≠ rn (F.ren g) s := (mem_succL hl').1 hs'
  obtain ⟨x, hx, rfl⟩ := (hm' _).1 hs2.1
  have e : rn (F.ren (F.invS g)) (rn (F.ren g) x) = x := QFile.rn_inv_l hg g (hw x hx)
  refine (hm _).2 ?_
  show rn (F.ren (F.invS g)) (rn (F.ren g) x) ∈ l ∧ rn (F.ren (F.invS g)) (rn (F.ren g) x) ≠ s
  rw [e]
  exact ⟨hx, fun e' => hs2.2 (by rw [e']; rfl)⟩

/-- The refinement mapping commutes with the renamings: the spec's states are renamed by
    the same group. -/
theorem f_ren (g : F.GE) {s : Val} (h : w.PcB s = true) :
    w.f (rn (F.ren g) s) = rn (F.ren g) (w.f s) := by
  obtain ⟨hs, -, h2, -⟩ := w.PcB_iff.1 h
  obtain ⟨v, hv⟩ := okB_iff.1 h2
  have hv' := (callFnS_rename_ok (QFile.grpOK_ok hg g) hs hv).2
  simp only [World.f, rn, callFnS_ok hv, callFnS_ok hv', orElse]

/-- **The Spock instance of `LiveSymOn`.** On well-formed states where the evaluator under a
    symmetry answers (`PcB`, `PaB`), the oracle of a `World` is equivariant under the
    certificate's group, when the group and the two lists of fairness instances pass their
    checks. -/
def QFile.symS (F : QFile) (w : World) (hg : F.grpOK w.c = true) (hi : F.InstsOK w.spec)
    (hk : F.InstsOK w.helpers) : LiveSymOn w.oracle F.grpS where
  toRen := F.renS w
  Wc := Val.WF
  Pc := fun s => w.PcB s = true
  Pa := fun a => w.PaB a = true
  hI := hi.laws
  hK := hk.laws
  Pc_W := fun _ h => (w.PcB_iff.1 h).1
  Pc_S := fun g _ h => PcB_ren hg hk g h
  Pa_A := fun g _ h => PaB_ren hg hi g h
  S_mul := fun g h _ hs => QFile.rn_mul hg g h hs
  S_inv_l := fun g _ hs => QFile.rn_inv_l hg g hs
  S_inv_r := fun g _ hs => QFile.rn_inv_r hg g hs
  A_mul := fun g h _ ha => QFile.rn_mul hg g h (w.PaB_iff.1 ha).1
  A_inj := fun _ _ _ ha hb e => Val.rename_inj _ (w.PaB_iff.1 ha).1 (w.PaB_iff.1 hb).1 e
  succ_W := fun s s' h hs' => by
    obtain ⟨l, -, -, hw, hm⟩ := succ_of_PcB hg h
    exact hw s' ((hm s').1 hs').1
  succ_mem := fun g _ _ h hs' => succ_back hg g h hs'
  nextB := fun g a b ha hb => by
    obtain ⟨wa, h1, -⟩ := w.PaB_iff.1 ha
    obtain ⟨-, hw, hm⟩ := abs_ren hg g wa h1
    exact memB_ren hm hw (w.PaB_iff.1 hb).1
  obs := fun g s a h _ e => by
    show w.f (rn (F.ren g) s) = rn (F.ren g) a
    rw [f_ren hg g h]
    exact congrArg _ e
  obs_a := fun g a b ha hb =>
    ⟨Val.rename_inj _ (w.PaB_iff.1 ha).1 (w.PaB_iff.1 hb).1, congrArg _⟩
  AB := fun g i a b ha hb => by
    obtain ⟨wa, -, h2⟩ := w.PaB_iff.1 ha
    exact (insts_ren hg hi g wa i (h2 i)).angle (w.PaB_iff.1 hb).1
  enB := fun g i a ha => by
    obtain ⟨wa, -, h2⟩ := w.PaB_iff.1 ha
    exact (insts_ren hg hi g wa i (h2 i)).enabled
  HB := fun g k s s' h hs' => by
    obtain ⟨ws, -, -, h3⟩ := w.PcB_iff.1 h
    exact (insts_ren hg hk g ws k (h3 k)).angle hs'
  HenB := fun g k s h => by
    obtain ⟨ws, -, -, h3⟩ := w.PcB_iff.1 h
    exact (insts_ren hg hk g ws k (h3 k)).enabled
  sf := fun g k => hk.strong g k

end sym

/-! ### The fast check -/

/-- The evaluator under a symmetry answers on the certificate: for the initial states of the
    model and of the spec, and at every node for the representative (`PcB`), its image and
    the states of its segments (`PaB`). The nodes are the orbit representatives: no state is
    renamed here. -/
def World.totalS (w : World) (F : QFile) : Bool :=
  okB w.c.initStatesS && okB (runActionS w.c maxDepth w.init []) &&
  (List.range F.st.size).all fun n =>
    w.PcB (F.st.getD n default) && w.PaB (F.rep.getD n default) &&
      (F.seg.getD n #[]).all fun L => L.all w.PaB

/-- **The fast mode.** The check of a symmetric certificate on the orbit representatives
    alone: not refused, the group and the fairness instances closed under the renamings, the
    evaluator under a symmetry total on the certificate, and the annotated quotient rule
    (`Ren.qcheck`). -/
def certifyQS (w : World) (F : QFile) : Bool :=
  !w.refused && F.grpOK w.c && F.instsOK w.spec && F.instsOK w.helpers && w.totalS F &&
    (F.renS w).qcheck (F.qcert w)

section sound
variable {w : World} {F : QFile} (h : certifyQS w F = true)
include h

theorem certifyQS_grp : F.grpOK w.c = true := by
  simp only [certifyQS, Bool.and_eq_true] at h; exact h.1.1.1.1.2

theorem certifyQS_spec : F.InstsOK w.spec := by
  simp only [certifyQS, Bool.and_eq_true] at h; exact QFile.instsOK_spec h.1.1.1.2

theorem certifyQS_helpers : F.InstsOK w.helpers := by
  simp only [certifyQS, Bool.and_eq_true] at h; exact QFile.instsOK_spec h.1.1.2

/-- The certificate lies in the domain of the symmetry. -/
theorem certifyQS_on :
    (F.symS w (certifyQS_grp h) (certifyQS_spec h) (certifyQS_helpers h)).On (F.qcert w) := by
  have ht : w.totalS F = true := by
    simp only [certifyQS, Bool.and_eq_true] at h; exact h.1.2
  simp only [World.totalS, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Array.all_eq_true] at ht
  refine ⟨fun n hn => (ht.2 n hn).1.1, fun n hn => (ht.2 n hn).1.2, fun n j hn a ha => ?_⟩
  have hs := (ht.2 n hn).2
  have ha' : a ∈ (F.seg.getD n #[]).getD j [] := ha
  exact mem_getD hs ha'

/-- **The representatives stand for the unfolding.** A pass of the fast check is a pass of
    the full check of the orbit unfolding (`Ren.ucheck`), which is never computed. -/
theorem certifyQS_ucheck : (F.renS w).ucheck (F.qcert w) = true := by
  have hq : (F.renS w).qcheck (F.qcert w) = true := by
    simp only [certifyQS, Bool.and_eq_true] at h; exact h.2
  exact LiveSymOn.expand_check (certifyQS_on h) hq

end sound

/-- **Soundness of `certifyQS`**, the same statement as `certify_sound` and `certifyQ_sound`:
    fair refinement, weak and strong fairness included, from a check of the orbit
    representatives. -/
theorem certifyQS_sound (w : World) (F : QFile) (h : certifyQS w F = true)
    (e : exec Val) (he : w.concrete.toSpec.safety_stutter e)
    (hfair : ∀ k, fairness (w.sf k) (w.H k) e) :
    ∃ ea, w.abstract.toSpec.safety_stutter ea ∧
      (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
      ∀ i, weak_fairness (w.A i) ea ∧ (w.spec[i].strong = true → strong_fairness (w.A i) ea) :=
  (F.renS w).refines_unfolded (F.qcert w) (certifyQS_ucheck h) e he hfair

/-- **What `totalS` adds**, the statement of `certify_total` and `certifyQ_total`: at every
    reachable state of the model, not only at the representatives, every evaluator call the
    specs depend on returned a value. The states of the orbits are renamings of the
    representatives, where the evaluator under a symmetry answers, and it commutes with the
    renamings, errors included. -/
theorem certifyQS_total (w : World) (F : QFile) (h : certifyQS w F = true) :
    okB w.c.initStates = true ∧ okB (runAction w.c maxDepth w.init []) = true ∧
    ∀ s, w.Reach s →
      okB (w.c.successors s) = true ∧ okB (callFn w.c w.map [s]) = true ∧
      okB (runAction w.c maxDepth w.next [w.f s]) = true ∧
      (∀ i ∈ w.spec.toList, okB (runAction w.c maxDepth i.action (w.f s :: i.args)) = true) ∧
      (∀ i ∈ w.helpers.toList, okB (runAction w.c maxDepth i.action (s :: i.args)) = true) := by
  have ht : w.totalS F = true := by
    simp only [certifyQS, Bool.and_eq_true] at h; exact h.1.2
  simp only [World.totalS, Bool.and_eq_true] at ht
  have okS : ∀ {α : Type} {m m' : M α}, (∀ a, m = .ok a → m' = .ok a) → okB m = true →
      okB m' = true := fun hm ho => by
    obtain ⟨a, ha⟩ := okB_iff.1 ho
    exact okB_iff.2 ⟨a, hm a ha⟩
  have inst : ∀ (i : Inst) (x : Val), w.instOKS i x = true →
      okB (runAction w.c maxDepth i.action (x :: i.args)) = true := fun i x hi => by
    unfold World.instOKS at hi
    cases hr : runActionS w.c maxDepth i.action (x :: i.args) with
    | error e => rw [hr] at hi; cases hi
    | ok ys => exact okB_iff.2 ⟨ys, runActionS_ok hr⟩
  refine ⟨okS (fun _ => initStatesS_ok) ht.1.1, okS (fun _ => runActionS_ok) ht.1.2,
    fun s hs => ?_⟩
  have hc := certifyQS_on h
  have hu := certifyQS_ucheck h
  obtain ⟨N, hN, rfl⟩ := reach_node_any w hu hs
  have hnode : w.oracle.checkNode ((F.renS w).expand (F.qcert w)) N = true := by
    have hu' : w.oracle.check ((F.renS w).expand (F.qcert w)) = true := hu
    simp only [LiveOracle.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hu'
    exact hu'.1.2 N hN
  simp only [LiveOracle.checkNode, Bool.and_eq_true, decide_eq_true_eq] at hnode
  have hf : w.f (((F.renS w).expand (F.qcert w)).st N) = ((F.renS w).expand (F.qcert w)).rep N :=
    hnode.1.1
  obtain ⟨-, h1, h2, h3⟩ := w.PcB_iff.1 (hc.expand_st hN)
  have hPa : w.PaB (((F.renS w).expand (F.qcert w)).rep N) = true :=
    PaB_ren (certifyQS_grp h) (certifyQS_spec h) _ (hc.rep _ (Ren.dn_lt hN))
  obtain ⟨-, h4, h5⟩ := w.PaB_iff.1 hPa
  rw [hf]
  refine ⟨okS (fun _ => successorsS_ok) h1, okS (fun _ => callFnS_ok) h2,
    okS (fun _ => runActionS_ok) h4, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact inst _ _ (h5 ⟨k, by simpa using hk⟩)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact inst _ _ (h3 ⟨k, by simpa using hk⟩)

/-! ### A check of a program, for the kernel -/

/-- Build refinement `k`'s World from a program with a symmetry and check a certificate
    against it in the fast mode. -/
def certifyQSIR (prog : Program) (k : Nat) (F : QFile) : Bool :=
  match World.ofIRQ prog k with
  | .ok w => certifyQS w F
  | .error _ => false

/-- What a pass of `certifyQSIR` proves: `certifyQS_sound` for the program's World. -/
theorem certifyQSIR_sound {prog : Program} {k : Nat} {F : QFile}
    (h : certifyQSIR prog k F = true) :
    ∃ w, World.ofIRQ prog k = .ok w ∧ ∀ e, w.concrete.toSpec.safety_stutter e →
      (∀ k, fairness (w.sf k) (w.H k) e) →
      ∃ ea, w.abstract.toSpec.safety_stutter ea ∧
        (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
        ∀ i, weak_fairness (w.A i) ea ∧
          (w.spec[i].strong = true → strong_fairness (w.A i) ea) := by
  unfold certifyQSIR at h
  split at h
  · next w hw => exact ⟨w, hw, fun e he hf => certifyQS_sound w F h e he hf⟩
  · simp at h

end SpockCert
