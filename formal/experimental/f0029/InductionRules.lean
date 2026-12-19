import Induction
import AllResults
import SourceBool

namespace F0029.Induction
open Machine Pipeline TypedTLA Pipeline.SymEval

/-- Symbolic columns may range over more values than the source type.
Their encoding and any restrictions have to survive every successor. -/
structure Columns (c : Checked g n) (X : Type) where
  encode : X → Val
  wf : X → Prop
  inv : X → Prop
  eval : ∀ x, wf x → (observed c (encode x) = true ↔ inv x)

namespace Columns
variable {g : _root_.Surface.Graph} {n : String} {c : Checked g n} {X : Type}
  (a : Columns c X)

def rep (v : Val) := ∃ x, a.wf x ∧ v = a.encode x
def valid (v : Val) := ∃ x, a.wf x ∧ a.inv x ∧ v = a.encode x

theorem useColumn {x : X} (domain : a.wf x) (claim : a.inv x) :
    a.valid (a.encode x) := ⟨x,domain,claim,rfl⟩

theorem initialization (xs : List X) (ok : startsOK c = true)
    (exactRows : c.source.initial.1 = xs.map a.encode)
    (domain : ∀ x ∈ xs, a.wf x) : Initialization c a.rep := by
  refine ⟨ok, ?_⟩
  intro v hv
  rw [Source.starts, exactRows] at hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
  exact ⟨x, domain x hx, rfl⟩

theorem inductionStep
    (h : ∀ x, a.wf x → a.inv x → AllResults a.valid (c.source.successors (a.encode x))) :
    Preservation c a.rep := by
  rintro _ ⟨⟨x,d,rfl⟩,ok⟩ w step
  obtain ⟨y,e,q,rfl⟩ := (h x d ((a.eval x d).mp ok)).2 w step
  exact ⟨⟨y,e,rfl⟩,(a.eval y e).mpr q⟩

theorem safety (fault : ∀ x, a.wf x → a.inv x →
    AllResults (fun _ => True) (c.source.successors (a.encode x)))
    (live : c.source.frame.header.deadlock = true →
      ∀ x, a.wf x → a.inv x → (c.source.successors (a.encode x)).1 ≠ []) :
    Safety c a.rep := by
  rintro _ ⟨⟨x,d,rfl⟩,ok⟩
  have hx := (a.eval x d).mp ok
  exact ⟨(fault x d hx).1, observations c ok, fun flag => live flag x d hx⟩

end Columns

/-- Keep the error branch for malformed messages, including in a
symbolic set whose elements have no assumed shape. -/
def inspectSum (v : Val) (l r : Val → EvalRes) : EvalRes :=
  match v with
  | .inl a => l a
  | .inr b => r b
  | _ => .err

def onBoth (a b : EvalRes) : EvalRes :=
  match a with
  | .ok (.bool false) => .ok (.bool false)
  | .ok (.bool true) => b
  | _ => .err

theorem both_true (a b : EvalRes) :
    onBoth a b = .ok (.bool true) ↔ a = .ok (.bool true) ∧ b = .ok (.bool true) := by
  unfold onBoth
  split <;> simp_all

theorem and_true (a b : EvalRes) :
    andR a b = .ok (.bool true) ↔ a = .ok (.bool true) ∧ b = .ok (.bool true) := by
  unfold andR
  split <;> simp_all
  split <;> simp_all

theorem or_left (p : Prop) [Decidable p] (b : EvalRes) :
    orR (.ok (.bool (decide p))) b = .ok (.bool true) ↔ p ∨ b = .ok (.bool true) := by
  by_cases hp : p
  · simp [hp,orR]
  simp [hp,orR]
  split <;> simp_all

theorem imp_left (b : Bool) (r : EvalRes) :
    impR (.ok (.bool b)) r = .ok (.bool true) ↔ (b = true → r = .ok (.bool true)) := by
  cases b <;> simp [impR]
  split <;> simp_all

theorem every_iff {f : Val → EvalRes} {xs : List Val} :
    every f xs = .ok (.bool true) ↔ ∀ i ∈ xs, f i = .ok (.bool true) := by
  refine ⟨?_, every_true⟩
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [every]
    split <;> simp_all

theorem boundedEvery {f : Val → EvalRes} {xs ds : List Val} (h : ∀ i ∈ xs, i ∈ ds) :
    every f (sortVals xs) = .ok (.bool true) ↔
    ∀ i ∈ ds, i ∈ xs → f i = .ok (.bool true) := by
  rw [every_iff]
  exact ⟨fun a i _ hi => a i (mem_sortVals.mpr hi),fun a i hi =>
    a i (h i (mem_sortVals.mp hi)) (mem_sortVals.mp hi)⟩

theorem boundedStep {f : Val → Outcomes} {xs ds : List Val} {P : Val → Prop}
    (h : ∀ i ∈ xs, i ∈ ds)
    (k : ∀ i ∈ ds, i ∈ xs → AllResults P (f i)) :
    AllResults P (collect f (sortVals xs)) :=
  .over fun i hi => k i (h i (mem_sortVals.mp hi)) (mem_sortVals.mp hi)

/-- A symbolic subset suffices for all draws, including the empty set.
No restriction on the size of the incoming set or the shape of its values. -/
theorem overSubsets {P : Val → Prop} {xs : List Val} {f : Val → Outcomes}
    (ok : ∀ ys : List Val, (∀ v ∈ ys, v ∈ xs) → AllResults P (f (.set ys))) :
    AllResults P (collect f (sortVals (powersetVals (canonSet xs)))) := by
  apply AllResults.over
  intro v hv
  obtain ⟨ys,rfl,sub⟩ := mem_powersetVals.mp (mem_sortVals.mp hv)
  exact ok ys fun _ h => mem_canonSet.mp (sub.subset h)

theorem empty_card (xs : List Val) :
    Val.int (canonSet xs).length = Val.int 0 ↔ xs = [] := by
  cases xs with
  | nil => exact iff_of_true rfl rfl
  | cons a xs =>
    have h := mem_canonSet.mpr (List.mem_cons_self (a := a) (l := xs))
    have ne := List.ne_nil_of_mem h
    simp [ne]


theorem test_not (p : Prop) [Decidable p] :
    notR (.ok (.bool (decide p))) = .ok (.bool (decide (¬p))) := by
  by_cases h : p <;> simp [h,notR]

theorem test_and (p q : Prop) [Decidable p] [Decidable q] :
    andR (.ok (.bool (decide p))) (.ok (.bool (decide q))) =
      .ok (.bool (decide (p ∧ q))) := by
  by_cases h : p <;> simp [h,andR]

theorem test_true (b : Bool) :
    (.ok (.bool b) : EvalRes) = .ok (.bool true) ↔ b = true := by simp

def clause : List Bool → Machine.Term → Machine.Term
  | [], a => a
  | b :: bs, .conj x y => clause bs (if b then y else x)
  | _, a => a

def instanceAt (c : Checked g n) (i : Nat) (path : List Bool) (v t : Val) : EvalRes :=
  match clause path (c.source.checks[i]?.getD (.flag false)) with
  | .all x _ body => body.eval c.source.size ((Source.bind v).extend x t)
  | _ => .err

def branch : List Bool → Machine.Step → Machine.Step
  | [], a => a
  | b :: bs, .either x y => branch bs (if b then y else x)
  | _, a => a

def stepAt (c : Checked g n) (path : List Bool) (v t : Val) : Outcomes :=
  match branch path c.source.plan.next with
  | .over x _ b => b.run c.source.size ((Source.bind v).extend x t)
  | _ => ([],true)

/-- Extract a draw continuation under static choices and local bindings.
Only a proposal for the enclosing step equation. Its kernel equality
must still match all the enclosing domains, choices and guards. -/
def drawBody (n : Nat) (ρ : ValEnv) (path : List Bool) (picks : List Val) (u : Val) :
    Machine.Step → Outcomes
  | .call _ x _ a b | .letVal x a b =>
    match a.eval n ρ with
    | .ok v => drawBody n (ρ.extend x v) path picks u b
    | .err => ([],true)
  | .over x _ b =>
    match picks with
    | [] => b.run n (ρ.extend x u)
    | v :: vs => drawBody n (ρ.extend x v) path vs u b
  | .either l r =>
    match path with
    | [] => ([],true)
    | false :: ps => drawBody n ρ ps picks u l
    | true :: ps => drawBody n ρ ps picks u r
  | .require _ b => drawBody n ρ path picks u b
  | .give _ => ([],true)

def drawAfter (c : Checked g n) (path : List Bool) (picks : List Val) (v u : Val) :=
  drawBody c.source.size (Source.bind v) path picks u c.source.plan.next


/-- Prove the linear interpretation against the source range, including
empty ranges. No expansion into one disjunct per possible integer. -/
theorem int_mem_range (i lo hi : Int) :
    Val.int i ∈ makeRangeSet lo hi ↔ lo ≤ i ∧ i ≤ hi := by
  unfold makeRangeSet
  split
  · simp; omega
  rw [mem_canonSet, List.mem_map]
  simp only [List.mem_range, Val.int.injEq]
  constructor
  · rintro ⟨j,h,e⟩
    omega
  · intro h
    exact ⟨(i - lo).toNat, by omega, by omega⟩

def fits (z : Int) : Prop := -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807

theorem literal_ok {z : Int} (h : fits z) : Raw.literal z = .ok (.int z) :=
  ite_eq_left h

/-- A value drawn from a symbolic set has no assumed tag. Recover its
payload from the generated range assertion and membership in that set. -/
theorem typed_draw {v : Val} {xs : List Val} {lo hi : Int} (mem : v ∈ xs)
    (bound : ∀ y ∈ xs, y ∈ makeRangeSet lo hi)
    (lower : fits lo) (upper : fits hi) : ∃ i, v = Val.int i ∧ fits i := by
  have h := bound v mem
  unfold makeRangeSet at h
  split at h
  · simp at h
  rw [mem_canonSet, List.mem_map] at h
  obtain ⟨i,hi',rfl⟩ := h
  rw [List.mem_range] at hi'
  refine ⟨_,rfl,?_⟩
  unfold fits at *
  omega

/-- The sum is an evaluation result until the branch establishes a
successful checked addition. A non-integer read faults as in Term.evalIn. -/
def addLiteral (v : Val) (k : Int) : EvalRes :=
  match v with
  | .int i => Raw.literal (i + k)
  | _ => .err

def subFrom (k : Int) (v : Val) : EvalRes :=
  match v with
  | .int i => Raw.literal (k - i)
  | _ => .err

/-- Check a scalar operation on a single finite carrier. Inputs and
results stay tagged, so overflow and wrong tags both prevent closure. -/
def closedOn (f : Val → EvalRes) (xs : List Val) : Bool :=
  xs.all fun x => match f x with
    | .ok y => decide (y ∈ xs)
    | .err => false

theorem closedResult {f : Val → EvalRes} {xs : List Val} {x : Val}
    (hx : x ∈ xs) (ok : closedOn f xs = true) :
    ∃ y, f x = .ok y ∧ y ∈ xs := by
  have h := List.all_eq_true.mp ok x hx
  cases he : f x <;> simp_all

theorem subTotal {k : Int} {xs : List Val} {x : Val}
    (hx : x ∈ xs) (ok : closedOn (subFrom k) xs = true) :
    ∃ y, subFrom k x = .ok y := by
  obtain ⟨y,h,_⟩ := closedResult hx ok
  exact ⟨y,h⟩

theorem subBound {k : Int} {xs : List Val} {x y : Val}
    (e : subFrom k x = .ok y) (hx : x ∈ xs) (ok : closedOn (subFrom k) xs = true) :
    y ∈ xs := by
  obtain ⟨z,h,hz⟩ := closedResult hx ok
  exact EvalRes.ok.inj (h.symm.trans e) ▸ hz

theorem canon_single (v : Val) : canonSet [v] = [v] := rfl

def pushRow (k : Val) (v : EvalRes) (vs : Option (List (Val × Val))) :=
  match v,vs with
  | .ok a, some rest => some ((k,a)::rest)
  | _,_ => none

def finishRows (a : Option (List (Val × Val))) : EvalRes :=
  match a with
  | some kvs => .ok (.map (sortEntries kvs))
  | none => .err

theorem pickSet (p : Prop) [Decidable p] (a b : List Val) :
    iteR (.ok (.bool (decide p))) (.ok (.set a)) (.ok (.set b)) =
    .ok (.set (if p then a else b)) := by by_cases e : p <;> simp [e,iteR]

theorem pickValue (p : Prop) [Decidable p] (a b : Val) :
    iteR (.ok (.bool (decide p))) (.ok a) (.ok b) =
    .ok (if p then a else b) := by by_cases e : p <;> simp [e,iteR]

theorem pushOk (k v : Val) (xs : List (Val × Val)) :
    pushRow k (.ok v) (some xs) = some ((k,v)::xs) := rfl
theorem finishOk (xs : List (Val × Val)) :
    finishRows (some xs) = .ok (.map (sortEntries xs)) := rfl

theorem negateOk (a : Bool) : notR (.ok (.bool a)) = .ok (.bool (!a)) := rfl
theorem andOk (a b : Bool) :
    andR (.ok (.bool a)) (.ok (.bool b)) = .ok (.bool (a && b)) := by cases a <;> rfl
theorem orOk (a b : Bool) :
    orR (.ok (.bool a)) (.ok (.bool b)) = .ok (.bool (a || b)) := by cases a <;> rfl
theorem bothOk (a b : Bool) :
    onBoth (.ok (.bool a)) (.ok (.bool b)) = .ok (.bool (a && b)) := by cases a <;> rfl

theorem giveRow {c : Checked g n} {X : Type} (a : Columns c X) (x : X)
    (domain : a.wf x) (claim : a.inv x) :
    AllResults a.valid (retR (.ok (a.encode x))) :=
  .give (a.useColumn domain claim)

end F0029.Induction
