import Pipeline.Surface.Tr.Whole.Records.BodySlotPieces
import Pipeline.Surface.Tr.Whole.Records.CheckerSetup

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

abbrev bodySites (f : FnItem) := BodyLimits.Occurrence.visit checkDepth (.block f.body)

def functions : Item → List FnItem
  | .fn f => [f]
  | .struct s => s.derived
  | .impl i => i.items
  | _ => []

namespace ByRole

/-- A successful subwalk spends at most n occurrences of the chosen key. -/
def Room (sp : Span) (w : Collect) (n : Nat) (role : Role) :=
  ∃ x y, w.run x = some ((),y) ∧ y.count (pin sp role) ≤ x.count (pin sp role) + n

variable {role : Role} {sp : Span} {a b : Collect} {n i j : Nat} {α : Type}

theorem Room.split (h : Room sp (a >>= fun _ => b) n role)
    (p : Cost sp a i role) (q : Cost sp b j role) :
    Room sp a (n-j) role ∧ Room sp b (n-i) role := by
  obtain ⟨x,y,r,l⟩ := h
  rw [StateT.run_bind] at r
  cases e : a.run x with
  | none => rw [e] at r; contradiction
  | some z =>
    obtain ⟨⟨⟩,m⟩ := z
    rw [e] at r
    have p' := p x m e
    have q' := q m y r
    exact ⟨⟨x,m,e,by omega⟩,⟨m,y,r,by omega⟩⟩

theorem Room.bound (h : Room sp a n role) (p : Cost sp a i role) : i ≤ n := by
  obtain ⟨x,y,r,l⟩ := h
  have := p x y r
  omega

theorem Room.none (h : Room sp a 0 role) (p : Grows sp a role) : Apart sp a role := by
  obtain ⟨x,y,r,l⟩ := h
  exact ⟨x,y,r,Nat.le_antisymm l (p x y r)⟩

theorem Room.each {l : List α} {f : α → Collect} (h : Room sp (l.forM f) n role)
    (p : ∀ x, Grows sp (f x) role) : ∀ x ∈ l, Room sp (f x) n role := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    change Room sp (f x >>= fun _ => xs.forM f) n role at h
    have r := h.split (p x) (growsList p)
    exact List.forall_mem_cons.mpr ⟨r.1,ih r.2⟩

macro "grow_keys" : tactic => `(tactic|
  repeat' first | exact growsVisit | exact growsPure | exact growsAdd | exact yieldPure
                | apply Grows.seq | apply yieldSeq | apply growsList | apply growsOpt
                | apply growsFor | split | intro x)

theorem costSignature {ps r} : Grows sp (BodyLimits.Occurrence.signature ps r) role := by
  unfold BodyLimits.Occurrence.signature typeSites
  grow_keys

theorem bodyRoom {f : FnItem} (h : Room sp (functionSites f) n role) : Room sp (bodySites f) n role :=
  (h.split costSignature growsVisit).2

theorem itemRoom {x} (h : Room sp (itemSites x) n role) :
    ∀ f ∈ functions x, Room sp (bodySites f) n role := by
  cases x <;> simp only [functions,List.not_mem_nil,false_implies,forall_const] <;> try trivial
  case fn f => intro y i; cases List.mem_singleton.mp i; exact bodyRoom h
  case struct s =>
    simp only [itemSites,typeSites] at h
    exact fun f i => bodyRoom (((h.split (i := 0) (by grow_keys) (growsList fun _ => growsFunction)).2.each
      (fun _ => growsFunction)) f i)
  case impl j =>
    simp only [itemSites] at h
    have r := (h.split (i := 0) (by grow_keys) (Grows.seq (by grow_keys) (growsList fun _ => growsFunction))).2
    exact fun f i => bodyRoom (((r.split (i := 0) (by grow_keys) (growsList fun _ => growsFunction)).2.each
      (fun _ => growsFunction)) f i)

end ByRole

/-- A successful subwalk spends at most n occurrences of the chosen expression. -/
def Room (sp : Span) (w : Collect) (n : Nat) :=
  ∃ x y, w.run x = some ((),y) ∧ y.count (pin sp) ≤ x.count (pin sp) + n

variable {sp : Span} {a b : Collect} {n i j : Nat} {α : Type}

theorem Room.split (h : Room sp (a >>= fun _ => b) n)
    (p : Cost sp a i) (q : Cost sp b j) :
    Room sp a (n-j) ∧ Room sp b (n-i) :=
  ByRole.Room.split h p q

theorem Room.bound (h : Room sp a n) (p : Cost sp a i) : i ≤ n :=
  ByRole.Room.bound h p

theorem Room.none (h : Room sp a 0) (p : Grows sp a) : Apart sp a :=
  ByRole.Room.none h p

theorem Room.each {l : List α} {f : α → Collect} (h : Room sp (l.forM f) n)
    (p : ∀ x, Grows sp (f x)) : ∀ x ∈ l, Room sp (f x) n :=
  ByRole.Room.each h p

open Classical in
noncomputable def point (sp : Span) (f : FnItem) : Nat :=
  if Pass.formulaClass f = none ∧ ¬ Apart sp (bodySites f) then 1 else 0

noncomputable def weight (sp : Span) (fs : List FnItem) := (fs.map (point sp)).sum

@[simp] theorem weight_nil : weight sp [] = 0 := rfl
@[simp] theorem weight_cons {f fs} :
    weight sp (f::fs) = point sp f + weight sp fs := by simp [weight]
@[simp] theorem weight_append {fs gs} :
    weight sp (fs ++ gs) = weight sp fs + weight sp gs := by simp [weight]

theorem Cost.weaker (p : Cost sp a i) (h : j ≤ i) : Cost sp a j :=
  fun x y r => Nat.le_trans (Nat.add_le_add_left h _) (p x y r)

theorem Cost.list {l : List α} {f : α → Collect} {g : α → List FnItem}
    (p : ∀ x, Cost sp (f x) (weight sp (g x))) :
    Cost sp (l.forM f) (weight sp (l.flatMap g)) := by
  induction l with
  | nil => exact growsPure
  | cons x xs ih => rw [List.flatMap_cons,weight_append]; exact (p x).seq ih

theorem costBody {f} : Cost sp (bodySites f) (point sp f) := by
  unfold point
  split
  · rename_i test
    intro x y r
    have h := growsVisit (sp := sp) x y r
    have ne : y.count (pin sp) ≠ x.count (pin sp) := fun e => test.2 ⟨x,y,r,e⟩
    omega
  · exact growsVisit

theorem costSignature {ps r} : Grows sp (BodyLimits.Occurrence.signature ps r) :=
  ByRole.costSignature

theorem costFn {f} : Cost sp (functionSites f) (point sp f) := by
  rw [← Nat.zero_add (point sp f)]
  exact Cost.seq (costSignature (sp := sp) (ps := f.params) (r := f.ret))
    (costBody (f := f))

theorem costFns {fs} : Cost sp (fs.forM functionSites) (weight sp fs) := by
  induction fs with
  | nil => exact growsPure
  | cons x xs ih => rw [weight_cons]; exact costFn.seq ih

theorem costItem (x : Item) : Cost sp (itemSites x) (weight sp (functions x)) := by
  cases x <;> first | exact growsItem | skip
  case fn => rw [functions,weight_cons,weight_nil,Nat.add_zero]; exact costFn
  case struct =>
    simp only [functions,itemSites,typeSites]
    rw [← Nat.zero_add (weight _ _)]
    exact Cost.seq (by site_growth) costFns
  case impl =>
    simp only [functions,itemSites]
    rw [← Nat.zero_add (weight _ _),← Nat.zero_add (0 + _)]
    exact Cost.seq (by site_growth) (Cost.seq (by site_growth) costFns)

theorem bodyRoom {f : FnItem} (h : Room sp (functionSites f) n) : Room sp (bodySites f) n :=
  ByRole.bodyRoom h

theorem itemRoom {x} (h : Room sp (itemSites x) n) :
    ∀ f ∈ functions x, Room sp (bodySites f) n :=
  ByRole.itemRoom h

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
