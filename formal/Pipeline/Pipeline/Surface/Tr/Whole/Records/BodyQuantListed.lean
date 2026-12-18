import Pipeline.Surface.Tr.Whole.Records.BodyQuantParent
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutTerms

/-! F0019, #440. Translate listed domains at the cardinality and
endpoint allowances of the scan. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open BodyLimits (ScanCx cap)
open BodyLayout (Sizing)

variable {Φ : FnTyEnv} {Γ : TyEnv} {c base : Cx} {a : ScanCx} {d n m : Nat}
  {t : Check.Ty} {τ : Ty} {cs : List Check.Ty} {ts : List Ty}

/-- A slice of the domain scan. Keep the endpoint budgets with the
cardinality, including when a field itself contains a range. -/
structure Counted (d : Nat) (a : ScanCx) (piece : Sizing) (m : Nat) : Prop where
  size : piece.result = .ok m
  visits : ∀ {key fuel}, (key,fuel) ∈ piece.targets → EndpointVisit d fuel a key

theorem Counted.next {p : Sizing} {f : Nat → Sizing} (paid : Counted d a (p.next f) m) :
    ∃ k, Counted d a p k ∧ Counted d a (f k) m := by
  obtain ⟨size,all⟩ := paid
  unfold Sizing.next at size all
  cases h : p.result with
  | error => simp only [h] at size; contradiction
  | ok k =>
    rw [h] at size all
    exact ⟨k,⟨h,fun mem => all (List.mem_append_left _ mem)⟩,
      ⟨size,fun mem => all (List.mem_append_right _ mem)⟩⟩

/-- The count is observed through the scanner's saturation threshold.
A later zero column can make even an oversized prefix empty. -/
def ListedValues (d : Nat) (a : ScanCx) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (t : Check.Ty) : Prop :=
  ∀ {n τ m}, Front.lay c.st Front.layDepth t = some τ →
    Counted d a (Sizing.ofType a n .tyVals t) m →
    ∃ xs, tyVals n Φ Γ c t τ = .ok xs ∧ cap xs.length = cap m

theorem ListedValues.bool : ListedValues d a Φ Γ c .bool := by
  intro n τ m lay scan
  change some Ty.bool = some τ at lay
  cases lay
  have size := scan.size
  match n with
  | 0 | 1 => contradiction
  | k+2 =>
    change Except.ok 2 = _ at size
    cases size
    rw [tyVals.eq_def]
    have dom : tyDom (k+1) Φ Γ c .bool =
        .ok ⟨.set .bool,setLit .bool [Tm.boolLit false,Tm.boolLit true]⟩ := by
      rw [tyDom.eq_def]; rfl
    simp only [dom]
    exact ⟨[Tm.boolLit false,Tm.boolLit true],rfl,rfl⟩

namespace Listed
private theorem capLeft (x y : Nat) : cap (cap x * y) = cap (x * y) := by
  by_cases small : x ≤ maxTyVals + 1
  · rw [show cap x = x from Nat.min_eq_left small]
  cases y with
  | zero => simp
  | succ y =>
    have le := Nat.le_of_not_ge small
    rw [show cap x = maxTyVals + 1 from Nat.min_eq_right le]
    unfold cap
    rw [Nat.min_eq_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
      Nat.min_eq_right (Nat.le_trans le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))]

theorem capProduct {i j k l : Nat} (x : cap i = cap j) (y : cap k = cap l) :
    cap (i*k) = cap (j*l) := by
  rw [← capLeft i,x,capLeft,Nat.mul_comm j k,← capLeft k,y,capLeft,Nat.mul_comm l j]

def column (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (p : Check.Ty × Ty) : E (List (STm Φ Γ)) := do
  return (← tyVals n Φ Γ c p.1 p.2).map fun x => ⟨p.2,x⟩

def Cells (ts : List Ty) (cols : List (List (STm Φ Γ))) : Prop :=
  ∀ r ∈ product cols, r.map (·.ty) = ts

private theorem columns {i j : Nat}
    (layout : cs.mapM c.lay = .ok ts)
    (each : ∀ t ∈ cs, ListedValues d a Φ Γ c t)
    (scan : Counted d a (Sizing.fold (Sizing.ofType a n .tyVals)
      (fun x y => cap (x*y)) cs i) m)
    (acc : cap j = cap i) :
    ∃ cols, (cs.zip ts).mapM (column n Φ Γ c) = .ok cols ∧ Cells ts cols ∧
      cap (cols.foldl (fun x col => x * col.length) j) = cap m := by
  induction cs generalizing i j ts with
  | nil =>
    cases layout
    have size := scan.size
    change Except.ok i = _ at size
    cases size
    refine ⟨[],rfl,?_,acc⟩
    simp [Cells,product]
  | cons t cs ih =>
    rw [List.mapM_cons] at layout
    cases field : c.lay t with
    | error => rw [field] at layout; contradiction
    | ok σ =>
      rw [field] at layout
      cases tail : cs.mapM c.lay with
      | error => rw [tail] at layout; contradiction
      | ok us =>
        rw [tail] at layout
        cases layout
        have lay : Front.lay c.st Front.layDepth t = some σ := by
          unfold Cx.lay at field
          split at field <;> first | contradiction | cases field; assumption
        rw [Sizing.fold] at scan
        obtain ⟨k,head,next⟩ := scan.next
        obtain ⟨vs,value,len⟩ := each t (.head _) lay head
        let col := vs.map fun v => (⟨σ,v⟩ : STm Φ Γ)
        have first : column n Φ Γ c (t,σ) = .ok col := by
          unfold column
          dsimp only
          rw [value]
          rfl
        have width : cap col.length = cap k := by simpa only [col,List.length_map] using len
        have step : cap (j * col.length) = cap (cap (i * k)) := by
          rw [capProduct acc width]
          simp [cap]
        obtain ⟨cols,more,rows,count⟩ := ih tail (fun u mem => each u (.tail _ mem)) next step
        refine ⟨col::cols,?_,?_,count⟩
        · rw [List.zip_cons_cons,List.mapM_cons,first,more]
          rfl
        · intro r mem
          change r ∈ col.flatMap (fun v => (product cols).map (v :: ·)) at mem
          obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp mem
          obtain ⟨row,hr,rfl⟩ := List.mem_map.mp h
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
          simp only [List.map_cons,rows row hr]

private theorem rowCount {α : Type} (cols : List (List α)) (j : Nat) :
    cols.foldl (fun n col => n * col.length) j = j * (product cols).length := by
  induction cols generalizing j with
  | nil => simp [product]
  | cons col cols ih =>
    rw [List.foldl_cons,ih,Nat.mul_assoc]
    change _ = j * (col.flatMap (fun v => (product cols).map (v :: ·))).length
    congr 1
    induction col with
    | nil => simp
    | cons x xs tail => rw [List.flatMap_cons,List.length_append,List.length_map,
        List.length_cons,Nat.succ_mul,tail,Nat.add_comm]

/-- The scanner saturates each partial product, while the translator
checks the exact product once, after all columns have been built. -/
theorem rows (layout : cs.mapM c.lay = .ok ts)
    (each : ∀ t ∈ cs, ListedValues d a Φ Γ c t)
    (scan : Counted d a (Sizing.product (Sizing.ofType a n .tyVals) cs) m) :
    ∃ cols, (cs.zip ts).mapM (column n Φ Γ c) = .ok cols ∧ Cells ts cols ∧
      ¬ cols.foldl (fun x col => x * col.length) 1 > maxTyVals ∧
      (product cols).length = m := by
  unfold Sizing.product at scan
  obtain ⟨k,fields,guard⟩ := scan.next
  obtain ⟨cols,run,cells,eq⟩ := columns (j := 1) layout each fields rfl
  have size := guard.size
  split at size
  · contradiction
  · rename_i fits
    cases size
    rw [rowCount, Nat.one_mul] at eq
    unfold cap at eq
    refine ⟨cols,run,cells,?_,?_⟩
    · rw [rowCount,Nat.one_mul]; omega
    · omega

def recordRow (ts : List Ty) (τ : Ty) (r : List (STm Φ Γ)) : E (Tm Φ Γ τ) := do
  (← tupOf ts r).at? τ "a record's values"

theorem records {cols : List (List (STm Φ Γ))} (cells : Cells ts cols) :
    ∃ xs, (product cols).mapM (recordRow ts (Front.tupTy ts)) = .ok xs ∧
      xs.length = (product cols).length := by
  have step : ∀ (i : Nat) r, (product cols)[i]? = some r →
      ∃ x, recordRow ts (Front.tupTy ts) r = .ok x ∧ True := by
    intro i r hit
    have eq := cells r (List.mem_of_getElem? hit)
    unfold recordRow tupOf
    rw [dite_eq_left eq]
    exact ⟨Tm.tup ts r eq,by simp [Tm.at?]; rfl,trivial⟩
  obtain ⟨xs,run,len,_⟩ := BodyLayout.batch (P := fun _ _ => True) step
  exact ⟨xs,run,len⟩

end Listed

/-- A tuple's listed values only need translations of its fields at
the smaller fuel. The product check and each row cast follow from the
scan and the field layouts. -/
theorem ListedValues.tuple (each : ∀ t ∈ cs, ListedValues d a Φ Γ c t) :
    ListedValues d a Φ Γ c (.tuple cs) := by
  intro n τ m lay scan
  obtain ⟨ts,rfl,layout,_⟩ := BodyStmt.Guard.tupleLayout (a := c) lay
  cases n with
  | zero => have := scan.size; contradiction
  | succ k =>
    rw [Sizing.ofType] at scan
    obtain ⟨cols,run,cells,small,count⟩ := Listed.rows (n := k) layout each scan
    obtain ⟨xs,terms,len⟩ := Listed.records cells
    refine ⟨xs,?_,by rw [len,count]⟩
    rw [tyVals.eq_def]
    change (do
      let (us,rs) ← (do
        let us ← cs.mapM c.lay
        let cols ← (cs.zip us).mapM (Listed.column k Φ Γ c)
        if cols.foldl (fun x (col : List (STm Φ Γ)) => x * col.length) 1 > maxTyVals then
          throw "translator: a binder over a type with too many values"
        return (us,product cols))
      rs.mapM (Listed.recordRow us (Front.tupTy ts))) = _
    simp only [layout,Bind.bind,Except.bind,run,small,↓reduceIte]
    exact terms

/-- Listed structural types dispatch to tyVals after one step.
No equality of caller environments is required. -/
theorem listedInputs (shape : (∃ cs, t = .tuple cs) ∨ (∃ u, t = .option u))
    (lay : Front.lay c.st Front.layDepth t = some τ)
    (values : ∀ a : ScanCx, a.toCx = base → ListedValues d a Φ Γ c t) :
    TypedInputs d n Φ Γ base c t τ := by
  have layout : c.lay t = .ok τ := by rw [Cx.lay,lay]; rfl
  rcases shape with ⟨_,rfl⟩ | ⟨_,rfl⟩
  all_goals
    rw [TypedInputs.eq_def]
    rintro ⟨a,same,⟨⟨m,size⟩,visits⟩⟩
    cases n with
    | zero => contradiction
    | succ k =>
      obtain ⟨xs,run,_⟩ := values a same (n := k) (m := m) lay ⟨size,visits⟩
      refine ⟨setLit τ xs,?_⟩
      rw [typeDom.eq_def]
      simp only [↓reduceIte,layout,Bind.bind,Except.bind,run]
      rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
