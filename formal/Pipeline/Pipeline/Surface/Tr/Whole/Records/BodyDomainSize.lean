import Pipeline.Surface.Tr.Whole.Records.BodyLayoutDiagnosis
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutFailure

/-! F0019, #440. Cardinalities for a typed choice binder depend on its
recorded type and bounds. Separate that calculation from visiting each
endpoint expression, which can fail in a different recording scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open Front (CTy)
open BodyLimits (Kind ValueVisit Problem ScanCx DomainStep cap boundedPow
  sizeOfDomain rangeBounds boundValue ctors stop missing)

/-- The targets are the range keys required by the source calculation,
paired with the budget left for the corresponding value expression. -/
structure Sizing where
  targets : List (String × Nat)
  result : Except Kind Nat

namespace Sizing

def count (n : Nat) : Sizing := ⟨[], .ok n⟩
def fault (tag : BodyLimits.Tag) : Sizing := ⟨[], .error (.limit tag)⟩

def next (a : Sizing) (f : Nat → Sizing) : Sizing :=
  match a.result with
  | .error _ => a
  | .ok m => let b := f m; ⟨a.targets ++ b.targets, b.result⟩

def fold (f : α → Sizing) (op : Nat → Nat → Nat) : List α → Nat → Sizing
  | [], acc => count acc
  | x :: xs, acc => (f x).next fun n => fold f op xs (op acc n)

def product (f : CTy → Sizing) (ts : List CTy) :=
  (fold f (fun a b => cap (a*b)) ts 1).next fun n =>
    if n > maxTyVals then fault .productSize else count n

def bound (c : ScanCx) (fuel : Nat) (key : String) : Sizing :=
  ⟨[(key, fuel-2)], if (c.st.boundExprs.get? key).isSome then .ok 0 else .error .missingRecord⟩

def interval (c : ScanCx) (fuel : Nat) (lo hi : String) :=
  (bound c fuel lo).next fun _ => (bound c fuel hi).next fun _ =>
    match boundValue c lo, boundValue c hi with
    | some l, some h => count (cap (h-l+1).toNat)
    | _, _ => fault .openEnumeration

def ofType (c : ScanCx) : Nat → DomainStep → CTy → Sizing
  | 0, _, _ => fault .bodyFuel
  | n+1, step, t =>
    let child := ofType c n
    let fields := product (child .tyVals)
    match step with
    | .typeDom =>
      let listed := match t with
        | .option _ | .tuple _ => true
        | .def_ i => match c.st.types[i]? with
          | some {kind := .struct _, ..} | some {kind := .variant _, ..} => true
          | _ => false
        | _ => false
      child (if listed then .tyVals else .tyDom) t
    | .tyDom => match t with
      | .bool => count 2
      | .range lo hi => interval c n lo hi
      | .set a => (child .typeDom a).next fun m => count (boundedPow 2 m)
      | .map k v => (child .typeDom k).next fun x =>
          (child .typeDom v).next fun y => count (boundedPow (y+1) x)
      | .def_ i => match c.st.types[i]? with
        | some {kind := .atoms xs, ..} => count xs.length
        | _ => fault .unenumerableType
      | _ => fault .unenumerableType
    | .tyVals => match t with
      | .tuple ts => fields ts
      | .def_ i => match c.st.types[i]? with
        | some {kind := .struct fs, ..} => fields (fs.map (·.ty))
        | some {kind := .variant _, ..} => child .variantVals t
        | _ => child .tyDom t
      | .option _ => child .variantVals t
      | _ => child .tyDom t
    | .variantVals =>
      fold (fun k => fields (k.fields.map (·.ty))) (fun a b => cap (a+b)) (ctors c t) 0

variable {v : ValueVisit} {c : ScanCx} {s : Span} {a : Sizing} {run : Except Problem Nat}

/-- A completed probe agrees with the source size and visits every target.
A rejection is either local to the type or comes from one of those visits. -/
structure Accounts (v : ValueVisit) (c : ScanCx) (s : Span) (a : Sizing)
    (run : Except Problem Nat) : Prop where
  ok : ∀ {m}, run = .ok m → a.result = .ok m ∧
    ∀ {key fuel e u adj}, (key,fuel) ∈ a.targets → c.st.boundExprs.get? key = some (e,u,adj) →
      v (endpoint c key u) fuel e = .ok ()
  bad : ∀ {p}, run = .error p →
    (Located c s p ∧ a.result = .error p.kind ∧ (p.kind = .missingRecord ∨ ∃ t, p.kind = .limit t)) ∨
    ∃ key fuel e u adj, (key,fuel) ∈ a.targets ∧ c.st.boundExprs.get? key = some (e,u,adj) ∧
      v (endpoint c key u) fuel e = .error p

private theorem counted {n} : Accounts v c s (count n) (pure n) := by
  constructor
  · intro m h; cases h; exact ⟨rfl, by simp [count]⟩
  · intro p h; contradiction

private theorem stopped {t msg} : Accounts v c s (fault t) (stop c s t msg) := by
  constructor
  · intro m h; contradiction
  · intro p h; cases h; exact .inl ⟨⟨rfl,rfl,rfl⟩,rfl,.inr ⟨_,rfl⟩⟩

private theorem Accounts.bind {f : Nat → Sizing} {g : Nat → Except Problem Nat}
    (first : Accounts v c s a run) (rest : ∀ m, Accounts v c s (f m) (g m)) :
    Accounts v c s (a.next f) (run >>= g) := by
  constructor
  · intro m ok
    obtain ⟨i,h,tail⟩ := BodyLimits.splitRun ok
    obtain ⟨val,left⟩ := first.ok h
    obtain ⟨out,right⟩ := (rest i).ok tail
    simp only [next,val,List.mem_append]
    exact ⟨out, fun mem hit => mem.elim (left · hit) (right · hit)⟩
  · intro p bad
    rcases failedBind bad with err | ⟨i,h,err⟩
    · rcases first.bad err with ⟨loc,eq,k⟩ | ⟨key,n,e,u,adj,mem,hit,fail⟩
      · simp only [next,eq]
        exact .inl ⟨loc,trivial,k⟩
      refine .inr ⟨key,n,e,u,adj,?_,hit,fail⟩
      unfold next
      split
      · exact mem
      exact List.mem_append_left _ mem
    obtain ⟨val,_⟩ := first.ok h
    simp only [next,val,List.mem_append]
    rcases (rest i).bad err with why | ⟨key,n,e,u,adj,mem,hit,fail⟩
    · exact .inl why
    exact .inr ⟨key,n,e,u,adj,.inr mem,hit,fail⟩


private theorem foldAccounts {α : Type} {f : α → Sizing} {g : α → Except Problem Nat}
    (each : ∀ x, Accounts v c s (f x) (g x)) (op : Nat → Nat → Nat) (xs : List α) (init : Nat) :
    Accounts v c s (fold f op xs init)
      (forIn xs init fun x acc => do
        let b ← g x
        pure (.yield (op acc b))) := by
  induction xs generalizing init with
  | nil => exact counted
  | cons x xs ih =>
    rw [fold,List.forIn_cons]
    simp only [bind_assoc, pure_bind]
    exact (each x).bind fun _ => ih _

private theorem productAccounts {f : CTy → Sizing} {g : CTy → Except Problem Nat}
    (each : ∀ x, Accounts v c s (f x) (g x)) (ts : List CTy) :
    Accounts v c s (product f ts) (do
      let mut acc := 1
      for a in ts do
        let b ← g a
        acc := cap (acc*b)
      if acc > maxTyVals then stop c s .productSize s!"product exceeds {maxTyVals}"
      pure acc) := by
  unfold product
  apply Accounts.bind (foldAccounts each _ ts 1)
  intro m
  dsimp only
  split
  · exact stopped
  exact counted

private def checkBound (v : ValueVisit) (c : ScanCx) (s : Span) (n : Nat) (key : String) :
    Except Problem Nat := do
  let some (e,u,_) := c.st.boundExprs.get? key | missing c s s!"range bound {key}"
  v (endpoint c key u) (n-2) e
  return 0

private theorem boundAccounts (key : String) (n : Nat) :
    Accounts v c s (bound c n key) (checkBound v c s n key) := by
  unfold checkBound bound
  cases hit : c.st.boundExprs.get? key with
  | none =>
    constructor
    · intro m h; contradiction
    · intro p h; cases h; exact .inl ⟨⟨rfl,rfl,rfl⟩,rfl,.inl rfl⟩
  | some entry =>
    obtain ⟨e,u,adj⟩ := entry
    dsimp only
    cases run : v (endpoint c key u) (n-2) e with
    | error p =>
      constructor
      · intro m h; contradiction
      · intro p h; cases h; exact .inr ⟨key,n-2,e,u,adj,by simp,hit,run⟩
    | ok x =>
      cases x
      constructor
      · intro m h
        cases h
        refine ⟨rfl,?_⟩
        intro k fuel a b z mem read
        simp only [List.mem_singleton,Prod.mk.injEq] at mem
        obtain ⟨rfl,rfl⟩ := mem
        cases Option.some.inj (hit.symm.trans read)
        exact run
      · intro p h; contradiction

private theorem intervalAccounts (lo hi : String) (n : Nat) :
    Accounts v c s (interval c n lo hi) (do
      rangeBounds v c s n lo hi
      let some l := boundValue c lo | stop c s .openEnumeration lo
      let some h := boundValue c hi | stop c s .openEnumeration hi
      return cap (h-l+1).toNat) := by
  have eq : rangeBounds v c s n lo hi = (do
      let _ ← checkBound v c s n lo
      let _ ← checkBound v c s n hi
      pure ()) := by
    unfold rangeBounds checkBound
    simp only [List.forIn_cons, List.forIn_nil, bind_assoc]
    cases c.st.boundExprs.get? lo with
    | none => rfl
    | some row =>
      obtain ⟨e,u,adj⟩ := row
      simp only [bind_assoc, pure_bind, endpoint]
      congr 1
      funext x
      cases c.st.boundExprs.get? hi with
      | none => rfl
      | some row =>
        obtain ⟨e,u,adj⟩ := row
        simp only [bind_assoc, pure_bind]
  rw [eq]
  simp only [bind_assoc, pure_bind, interval]
  apply Accounts.bind (boundAccounts lo n)
  intro _
  apply Accounts.bind (boundAccounts hi n)
  intro _
  cases boundValue c lo <;> cases boundValue c hi <;> first | exact counted | exact stopped

/-- The recursive size check accounts for all four enumeration steps,
including product cutoffs inside individual variant payloads. -/
theorem accounts (v : ValueVisit) (c : ScanCx) (s : Span) (n : Nat) (step : DomainStep) (t : CTy) :
    Accounts v c s (ofType c n step t) (sizeOfDomain v c s n step t) := by
  induction n generalizing step t with
  | zero => exact stopped
  | succ n ih =>
    cases step with
    | typeDom => exact ih _ _
    | tyDom =>
      cases t <;> try first | exact counted | exact stopped | exact intervalAccounts _ _ _
      case set a => exact (ih .typeDom a).bind fun _ => counted
      case map k v => exact (ih .typeDom k).bind fun _ => (ih .typeDom v).bind fun _ => counted
      case def_ i =>
        unfold ofType sizeOfDomain
        dsimp only
        cases c.st.types[i]? with
        | none => exact stopped
        | some defn =>
          obtain ⟨_,kind⟩ := defn
          cases kind <;> first | exact counted | exact stopped
    | tyVals =>
      cases t <;> try first | exact ih _ _ | exact productAccounts (ih .tyVals) _
      case def_ i =>
        unfold ofType sizeOfDomain
        dsimp only
        cases c.st.types[i]? with
        | none => exact ih _ _
        | some defn =>
          obtain ⟨_,kind⟩ := defn
          cases kind <;> first | exact ih _ _ | exact productAccounts (ih .tyVals) _
    | variantVals =>
      unfold ofType sizeOfDomain
      dsimp only
      simp only [bind_pure]
      exact foldAccounts (fun (k : Check.Ctor) => productAccounts (ih .tyVals) (k.fields.map (·.ty))) _ _ _

end Sizing

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
