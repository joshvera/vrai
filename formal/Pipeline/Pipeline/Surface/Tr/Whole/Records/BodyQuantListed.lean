import Pipeline.IR.Values
import Pipeline.Surface.Tr.Whole.Records.BodyQuantParent
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutTerms
import Pipeline.Surface.Tr.Whole.Records.BodyRecordConstructors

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

private theorem cappedExponent (b n : Nat) (large : 2 ≤ b) :
    cap (b ^ n) = cap (b ^ min n 13) := by
  by_cases small : n ≤ 13
  · rw [Nat.min_eq_left small]
  have cut : maxTyVals + 1 ≤ b ^ 13 :=
    Nat.le_trans (show maxTyVals + 1 ≤ 2 ^ 13 by decide) (Nat.pow_le_pow_left large _)
  have more : 13 ≤ n := by omega
  have high := Nat.le_trans cut (Nat.pow_le_pow_right (by omega : 0 < b) more)
  unfold cap
  rw [Nat.min_eq_right more,Nat.min_eq_right high,Nat.min_eq_right cut]

/-- A powerset uses base two and a partial map uses one plus the
value count. The scan may already have saturated either operand. -/
theorem capPower {b b' n n' : Nat} (base : cap b = cap b') (exponent : cap n = cap n') :
    cap (b ^ n) = cap (BodyLimits.boundedPow b' n') := by
  have replaceBase : cap (b ^ n) = cap (b' ^ n) := by
    clear exponent
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [Nat.pow_succ,Nat.pow_succ]
      exact capProduct ih base
  rw [replaceBase,BodyLimits.boundedPow]
  unfold cap maxTyVals at exponent
  split
  · rename_i small
    match b' with
    | 0 =>
      by_cases empty : n = 0
      · rw [empty,show n' = 0 by omega]
      rw [Nat.zero_pow (by omega : 0 < n),Nat.zero_pow (by omega : 0 < n')]
    | 1 => simp
    | _+2 => omega
  · rename_i large
    rw [cappedExponent b' n (by omega),show min n 13 = min n' 13 by omega]
    simp [cap]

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

section
variable {σ : Ty} {rs : List (List (STm Φ Γ))}

/-- The translator packs a one-field tuple as its field, with no
trailing unit. -/
theorem singleRows (terms : List (Tm Φ Γ τ)) :
    (product [terms.map fun x => (⟨τ,x⟩ : STm Φ Γ)]).mapM
      (recordRow [τ] (Front.tupTy [τ])) = .ok terms := by
  induction terms with
  | nil => rfl
  | cons x xs ih =>
    have row : recordRow [τ] (Front.tupTy [τ]) [⟨τ,x⟩] = .ok x := by
      simp only [recordRow,tupOf,List.map_cons,List.map_nil,↓reduceDIte,
        pure,Except.pure,Bind.bind,Except.bind,Tm.at?]; rfl
    change (_ :: product [xs.map fun v => (⟨τ,v⟩ : STm Φ Γ)]).mapM _ = _
    rw [List.mapM_cons,row,ih]; rfl

private theorem pairRow (x : Tm Φ Γ τ) {r : List (STm Φ Γ)} {v : Tm Φ Γ (Front.tupTy (σ::ts))}
    (tail : recordRow (σ::ts) (Front.tupTy (σ::ts)) r = .ok v) :
    recordRow (τ::σ::ts) (Front.tupTy (τ::σ::ts)) (⟨τ,x⟩::r) = .ok (Tm.pair x v) := by
  unfold recordRow tupOf at tail ⊢
  split at tail
  · rename_i types
    rw [dite_eq_left (show (⟨τ,x⟩ :: r).map (·.ty) = τ::σ::ts by rw [List.map_cons,types])]
    simp only [pure,Except.pure,Bind.bind,Except.bind,Tm.at?,↓reduceDIte] at tail ⊢
    cases tail
    cases r with
    | nil => contradiction
    | cons y ys => rfl
  · contradiction

private theorem pairRows (x : Tm Φ Γ τ) {us : List (Tm Φ Γ (Front.tupTy (σ::ts)))}
    (tail : rs.mapM (recordRow (σ::ts) (Front.tupTy (σ::ts))) = .ok us) :
    (rs.map (⟨τ,x⟩ :: ·)).mapM (recordRow (τ::σ::ts) (Front.tupTy (τ::σ::ts))) =
      .ok (us.map (Tm.pair x)) := by
  induction rs generalizing us with
  | nil => cases tail; rfl
  | cons r rs ih =>
    rw [List.mapM_cons] at tail
    cases first : recordRow (σ::ts) (Front.tupTy (σ::ts)) r with
    | error => rw [first] at tail; contradiction
    | ok v =>
      rw [first] at tail
      cases rest : rs.mapM (recordRow (σ::ts) (Front.tupTy (σ::ts))) with
      | error => rw [rest] at tail; contradiction
      | ok vs =>
        rw [rest] at tail
        cases tail
        rw [List.map_cons,List.mapM_cons,pairRow x first,ih rest]
        rfl

/-- Each first-column value visits the entire tail product in order.
No size guard is required on that tail in isolation. -/
theorem prependRows (terms : List (Tm Φ Γ τ)) {cols : List (List (STm Φ Γ))}
    {us : List (Tm Φ Γ (Front.tupTy (σ::ts)))}
    (tail : (product cols).mapM (recordRow (σ::ts) (Front.tupTy (σ::ts))) = .ok us) :
    (product ((terms.map fun x => (⟨τ,x⟩ : STm Φ Γ)) :: cols)).mapM
      (recordRow (τ::σ::ts) (Front.tupTy (τ::σ::ts))) =
        .ok (terms.flatMap fun x => us.map (Tm.pair x)) := by
  induction terms with
  | nil => rfl
  | cons x xs ih =>
    change ((product cols).map (⟨τ,x⟩ :: ·) ++
      product ((xs.map fun v => (⟨τ,v⟩ : STm Φ Γ)) :: cols)).mapM _ = _
    rw [List.mapM_append,pairRows x tail,ih]
    rfl

end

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

/-- Share the translator's single product guard between the count
proof and the proof that reconstructs each row's value. -/
theorem tupleTerms {cols : List (List (STm Φ Γ))} {terms : List (Tm Φ Γ (Front.tupTy ts))}
    (layout : cs.mapM c.lay = .ok ts)
    (run : (cs.zip ts).mapM (column n Φ Γ c) = .ok cols)
    (small : ¬ cols.foldl (fun x col => x * col.length) 1 > maxTyVals)
    (packed : (product cols).mapM (recordRow ts (Front.tupTy ts)) = .ok terms) :
    tyVals (n+1) Φ Γ c (.tuple cs) (Front.tupTy ts) = .ok terms := by
  rw [tyVals.eq_def]
  change (do
    let (us,rs) ← (do
      let us ← cs.mapM c.lay
      let cols ← (cs.zip us).mapM (column n Φ Γ c)
      if cols.foldl (fun x (col : List (STm Φ Γ)) => x * col.length) 1 > maxTyVals then
        throw "translator: a binder over a type with too many values"
      return (us,product cols))
    rs.mapM (recordRow us (Front.tupTy ts))) = _
  simp only [layout,Bind.bind,Except.bind,run,small,↓reduceIte]
  exact packed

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
    exact Listed.tupleTerms layout run small terms

namespace Listed

def variantRow (ts pts : List Ty) (i : Nat) (τ : Ty) (r : List (STm Φ Γ)) :
    E (Tm Φ Γ τ) := do
  (← Tm.inject pts i (← payloadOf ts r)).at? τ "a variant's values"

def branch (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (pts : List Ty) (τ : Ty)
    (entry : List Check.Ty × Nat) : E (List (Tm Φ Γ τ)) := do
  let ts ← entry.1.mapM c.lay
  let cols ← (entry.1.zip ts).mapM (column n Φ Γ c)
  if cols.foldl (fun x col => x * col.length) 1 > maxTyVals then
    throw "translator: a binder over a type with too many values"
  (product cols).mapM (variantRow ts pts entry.2 τ)

/-- Every constructor uses the same product calculation as a tuple.
Inject each payload at its actual constructor index. -/
theorem branchValues {pts : List Ty} {i : Nat}
    (layout : cs.mapM c.lay = .ok ts) (slot : pts[i]? = some (Front.payloadTy ts))
    (each : ∀ t ∈ cs, ListedValues d a Φ Γ c t)
    (scan : Counted d a (Sizing.product (Sizing.ofType a n .tyVals) cs) m) :
    ∃ xs, branch n Φ Γ c pts (Front.sumTy pts) (cs,i) = .ok xs ∧ xs.length = m := by
  obtain ⟨cols,run,cells,small,count⟩ := rows layout each scan
  have step : ∀ (j : Nat) r, (product cols)[j]? = some r →
      ∃ x, variantRow ts pts i (Front.sumTy pts) r = .ok x ∧ True := by
    intro j r hit
    obtain ⟨p,payload⟩ := BodyRecords.rowPayload (cells r (List.mem_of_getElem? hit))
    obtain ⟨u,term⟩ := BodyRecords.injectAt slot p
    refine ⟨u,?_,trivial⟩
    simp only [variantRow,payload,Bind.bind,Except.bind,term,Tm.at?]
    rfl
  obtain ⟨xs,terms,len,_⟩ := BodyLayout.batch (P := fun _ _ => True) step
  refine ⟨xs,?_,len.trans count⟩
  simp only [branch,layout,Bind.bind,Except.bind,run,small,↓reduceIte]
  exact terms

private theorem optionRows (terms : List (Tm Φ Γ τ)) :
    (product [terms.map fun x => (⟨τ,x⟩ : STm Φ Γ)]).mapM
      (variantRow [τ] [.bool,τ] 1 (.sum .bool τ)) = .ok (terms.map (Tm.inr .bool)) := by
  induction terms with
  | nil => rfl
  | cons x xs ih =>
    have row : variantRow [τ] [.bool,τ] 1 (.sum .bool τ) [⟨τ,x⟩] = .ok (Tm.inr .bool x) := by
      have payload : payloadOf [τ] [⟨τ,x⟩] = .ok ⟨τ,x⟩ := by
        simp only [payloadOf,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,
          tupOf,List.map_cons,List.map_nil,↓reduceDIte,pure,Except.pure,Bind.bind,Except.bind]; rfl
      have cast : x.at? τ "a constructor's payload" = .ok x := by
        simp only [Tm.at?,↓reduceDIte]; rfl
      have inj : Tm.inject [.bool,τ] 1 ⟨τ,x⟩ = .ok (Tm.inr .bool x) := by
        let right : E (Tm Φ Γ τ) → E (Tm Φ Γ (.sum .bool τ)) :=
          fun r => do return Tm.inr .bool (← r)
        exact congrArg right cast
      simp only [variantRow,payload,inj,Bind.bind,Except.bind,Front.sumTy,Tm.at?,↓reduceDIte]; rfl
    change (_ :: product [xs.map fun v => (⟨τ,v⟩ : STm Φ Γ)]).mapM _ = _
    rw [List.mapM_cons,row,ih]; rfl

/-- Both branches of the option translation at the exact child fuel.
The absent case is independent of whether the child is inhabited. -/
theorem optionTerms {terms : List (Tm Φ Γ τ)}
    (field : c.lay t = .ok τ) (child : tyVals n Φ Γ c t τ = .ok terms)
    (small : ¬ terms.length > maxTyVals) :
    tyVals (n+2) Φ Γ c (.option t) (.sum .bool τ) =
      .ok (Tm.inl τ (Tm.boolLit false) :: terms.map (Tm.inr .bool)) := by
  let pts := [Ty.bool,τ]
  have first : branch n Φ Γ c pts (.sum .bool τ) ([],0) =
      .ok [Tm.inl τ (Tm.boolLit false)] := by
    change [([] : List (STm Φ Γ))].mapM (variantRow [] [.bool,τ] 0 (.sum .bool τ)) = _
    have payload : payloadOf (Φ := Φ) (Γ := Γ) [] [] = .ok ⟨.bool,Tm.boolLit false⟩ := rfl
    have inj : Tm.inject (Φ := Φ) (Γ := Γ) [.bool,τ] 0 ⟨.bool,Tm.boolLit false⟩ =
        .ok (Tm.inl τ (Tm.boolLit false)) := by
      let left : E (Tm Φ Γ .bool) → E (Tm Φ Γ (.sum .bool τ)) :=
        fun r => do return Tm.inl τ (← r)
      have cast : (Tm.boolLit (Φ := Φ) (Γ := Γ) false).at? .bool "a constructor's payload" =
          .ok (Tm.boolLit false) := rfl
      exact congrArg left cast
    have row : variantRow (Φ := Φ) (Γ := Γ) [] [.bool,τ] 0 (.sum .bool τ) [] =
        .ok (Tm.inl τ (Tm.boolLit false)) := by
      simp only [variantRow,payload,inj,Bind.bind,Except.bind,Front.sumTy,Tm.at?,↓reduceDIte]; rfl
    rw [List.mapM_cons,row]; rfl
  have second : branch n Φ Γ c pts (.sum .bool τ) ([t],1) =
      .ok (terms.map (Tm.inr .bool)) := by
    have layout : [t].mapM c.lay = .ok [τ] := by rw [List.mapM_cons,field]; rfl
    simp only [branch,layout,Bind.bind,Except.bind,List.zip_cons_cons,List.zip_nil_left,
      List.mapM_cons,column,child,pure,Except.pure,List.mapM_nil,List.foldl_cons,
      List.foldl_nil,List.length_map,Nat.one_mul,small,↓reduceIte]
    exact optionRows terms
  rw [tyVals.eq_def]
  change variantVals (n+1) Φ Γ c (.option t) (.sum .bool τ) = _
  rw [variantVals.eq_def]
  have payload : c.payloadTys (.option t) = .ok pts := by
    simp only [Cx.payloadTys,Cx.ctors,pure,Except.pure,Bind.bind,Except.bind,
      List.mapM_cons,List.mapM_nil,field]
    rfl
  simp only [payload]
  change (do
    let per ← [(([] : List Check.Ty),0),([t],1)].mapM
      (branch n Φ Γ c pts (.sum .bool τ))
    return per.flatten) = _
  rw [List.mapM_cons,List.mapM_cons,first,second]
  simp [Bind.bind,Except.bind,pure,Except.pure]

/-- The present constructor has a single product column. Its scan
must be strictly below saturation, even when adding the absent
constructor saturates the sum. -/
theorem optionScan (lay : Front.lay c.st Front.layDepth (.option t) = some τ)
    (scan : Counted d a (Sizing.ofType a n .tyVals (.option t)) m) :
    ∃ k σ j, n = k+2 ∧ τ = .sum .bool σ ∧ Front.lay c.st Front.layDepth t = some σ ∧
      Counted d a (Sizing.ofType a k .tyVals t) j ∧ cap j ≤ maxTyVals ∧ m = cap (1+j) := by
  rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay] at lay
  obtain ⟨σ,h,out⟩ := Option.bind_eq_some_iff.mp lay
  cases out
  match n with
  | 0 | 1 => have := scan.size; contradiction
  | k+2 =>
    let fields := Sizing.product (Sizing.ofType a k .tyVals)
    change Counted d a ((fields []).next fun i => (fields [t]).next fun j =>
      Sizing.count (cap (cap (0+i)+j))) m at scan
    obtain ⟨i,empty,rest⟩ := scan.next
    have one := empty.size
    change Except.ok 1 = _ at one
    cases one
    obtain ⟨r,someScan,total⟩ := rest.next
    obtain ⟨w,cols,guard⟩ := someScan.next
    rw [Sizing.fold] at cols
    obtain ⟨j,child,tail⟩ := cols.next
    refine ⟨k,σ,j,rfl,rfl,BodyExpr.layoutMore (Nat.sub_le ..) h,child,?_⟩
    have len := tail.size
    change Except.ok (cap (1*j)) = _ at len
    rw [Nat.one_mul] at len
    cases len
    have fit := guard.size
    split at fit
    · contradiction
    · rename_i small
      cases fit
      have sum := total.size
      change Except.ok (cap (cap (0+1)+cap j)) = _ at sum
      cases sum
      unfold cap at small ⊢
      omega

end Listed

theorem ListedValues.option (child : ListedValues d a Φ Γ c t) :
    ListedValues d a Φ Γ c (.option t) := by
  intro n τ m lay scan
  obtain ⟨k,σ,j,rfl,rfl,layout,paid,small,rfl⟩ := Listed.optionScan lay scan
  obtain ⟨terms,run,count⟩ := child layout paid
  have field : c.lay t = .ok σ := by rw [Cx.lay,layout]; rfl
  have fits : ¬ terms.length > maxTyVals := by unfold cap at count small; omega
  refine ⟨_,Listed.optionTerms field run fits,?_⟩
  rw [List.length_cons,List.length_map]
  unfold cap at count ⊢
  omega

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

section
variable {id : Nat} {name : String} {fs : List Check.Field}

/-- The two dispatchers use the same ordered field types as a tuple.
The saved declaration is read in the scanner and the translator,
while only the layout consults the final opaque-type list. -/
theorem Listed.recordAsTuple
    (same : c.st = a.st) (clear : c.st.opaqueTys = [])
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩) :
    let row := Check.Ty.tuple (fs.map (·.ty))
    Front.lay c.st Front.layDepth (.def_ id) = Front.lay c.st Front.layDepth row ∧
    Sizing.ofType a n .tyVals (.def_ id) = Sizing.ofType a n .tyVals row ∧
    tyVals n Φ Γ c (.def_ id) τ = tyVals n Φ Γ c row τ := by
  dsimp only
  constructor
  · rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl]
    simp only [Front.lay.eq_def,clear,List.contains_nil,Bool.false_eq_true,↓reduceIte,decl]
    rfl
  have saved : a.st.types[id]? = some ⟨name,.struct fs⟩ := by rw [← same]; exact decl
  cases n with
  | zero => exact ⟨rfl,by rw [tyVals.eq_def,tyVals.eq_def]⟩
  | succ k =>
    constructor
    · simp only [Sizing.ofType,saved]
    · conv => lhs; rw [tyVals.eq_def]
      conv => rhs; rw [tyVals.eq_def]
      simp only [decl]

theorem ListedValues.record
    (same : c.st = a.st) (clear : c.st.opaqueTys = [])
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩)
    (each : ∀ t ∈ fs.map (·.ty), ListedValues d a Φ Γ c t) :
    ListedValues d a Φ Γ c (.def_ id) := by
  intro n τ m layout scan
  obtain ⟨lay,cost,terms⟩ := Listed.recordAsTuple (Φ := Φ) (Γ := Γ) (τ := τ) (n := n)
    same clear decl
  rw [lay] at layout
  rw [cost] at scan
  rw [terms]
  exact ListedValues.tuple each layout scan

end

namespace Listed

/-- A constructor suffix starts at its index in the whole sum. The scan
accumulator tracks values, so its increment is the number of rows and
can differ from the increment of the constructor index. -/
theorem branches {ks : List Check.Ctor} {pts : List Ty} {start acc : Nat}
    (layout : ∀ (i : Nat) (k : Check.Ctor), ks[i]? = some k → ∃ ts,
      (k.fields.map (·.ty)).mapM c.lay = .ok ts ∧
      pts[start+i]? = some (Front.payloadTy ts))
    (each : ∀ k ∈ ks, ∀ t ∈ k.fields.map (·.ty), ListedValues d a Φ Γ c t)
    (scan : Counted d a (Sizing.fold
      (fun k => Sizing.product (Sizing.ofType a n .tyVals) (k.fields.map (·.ty)))
      (fun x y => cap (x+y)) ks acc) m) :
    ∃ per, ((ks.map fun k => k.fields.map (·.ty)).zipIdx start).mapM
      (branch n Φ Γ c pts (Front.sumTy pts)) = .ok per ∧
      cap (acc + per.flatten.length) = cap m := by
  induction ks generalizing start acc with
  | nil =>
    have size := scan.size
    change Except.ok acc = _ at size
    cases size
    exact ⟨[],rfl,rfl⟩
  | cons k ks ih =>
    rw [Sizing.fold] at scan
    obtain ⟨j,first,tail⟩ := scan.next
    obtain ⟨ts,fields,slot⟩ := layout 0 k rfl
    obtain ⟨xs,run,len⟩ := branchValues (i := start) fields slot (each k (.head _)) first
    have rest : ∀ (i : Nat) (q : Check.Ctor), ks[i]? = some q → ∃ ts,
        (q.fields.map (·.ty)).mapM c.lay = .ok ts ∧
        pts[start+1+i]? = some (Front.payloadTy ts) := by
      intro i q hit
      rw [show start+1+i = start+(i+1) by omega]
      exact layout (i+1) q hit
    obtain ⟨ys,more,count⟩ := ih rest (fun q mem => each q (.tail _ mem)) tail
    refine ⟨xs::ys,?_,?_⟩
    · rw [List.map_cons,List.zipIdx_cons,List.mapM_cons,run,more]
      rfl
    · rw [List.flatten_cons,List.length_append,len]
      unfold cap at count ⊢
      omega

end Listed

/-- The checked layout fixes the payload type at every tag. The
translator and scanner both use this declaration, even when another
variant has a constructor with the same name. -/
theorem ListedValues.variant {id : Nat} {name : String} {ks : List Check.Ctor}
    (same : c.st = a.st) (clear : c.st.opaqueTys = [])
    (decl : c.st.types[id]? = some ⟨name,.variant ks⟩)
    (each : ∀ k ∈ ks, ∀ t ∈ k.fields.map (·.ty), ListedValues d a Φ Γ c t) :
    ListedValues d a Φ Γ c (.def_ id) := by
  intro n τ m layout scan
  rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay] at layout
  simp only [clear,List.contains_nil,Bool.false_eq_true,↓reduceIte,decl,
    Bind.bind,Option.bind] at layout
  cases found : Front.layCtors c.st (Front.layDepth-1) ks with
  | none => rw [found] at layout; contradiction
  | some pts =>
    rw [found] at layout
    cases layout
    obtain ⟨map,all⟩ := BodyStmt.Guard.payloads (a := c) (Nat.sub_le ..) found
    have payload : c.payloadTys (.def_ id) = .ok pts := by
      simp only [Cx.payloadTys,Cx.ctors,decl,pure_bind]
      exact map
    have slots : ∀ (i : Nat) (k : Check.Ctor), ks[i]? = some k → ∃ ts,
        (k.fields.map (·.ty)).mapM c.lay = .ok ts ∧
        pts[0+i]? = some (Front.payloadTy ts) := by
      intro i k hit
      obtain ⟨ts,slot,fields,_⟩ := all i k hit
      refine ⟨ts,?_,?_⟩
      · rw [List.mapM_map]
        exact fields
      · rw [Nat.zero_add]
        cases ts <;> exact slot
    have saved : a.st.types[id]? = some ⟨name,.variant ks⟩ := by rw [← same]; exact decl
    cases n with
    | zero => have := scan.size; contradiction
    | succ n =>
      simp only [Sizing.ofType,saved] at scan
      cases n with
      | zero => have := scan.size; contradiction
      | succ n =>
        simp only [Sizing.ofType,BodyLimits.ctors,saved] at scan
        obtain ⟨per,run,count⟩ := Listed.branches (n := n) (acc := 0) slots each scan
        refine ⟨per.flatten,?_,by simpa only [Nat.zero_add] using count⟩
        rw [tyVals.eq_def]
        simp only [decl]
        rw [variantVals.eq_def]
        simp only [payload,Cx.ctors,decl,Bind.bind,Except.bind,pure,Except.pure]
        change (do
          let per ← (ks.map fun (k : Check.Ctor) => k.fields.map Check.Field.ty).zipIdx.mapM
            (Listed.branch n Φ Γ c pts (Front.sumTy pts))
          return per.flatten) = _
        rw [run]
        rfl

/-- At a nominal binder the scanner and the translator dispatch
through the same declaration. Atom enumerations take the separate
tyDom branch and cannot use this rule. -/
theorem nominalInputs {id : Nat} (same : c.st = base.st)
    (decl : (∃ name fs, c.st.types[id]? = some ⟨name,.struct fs⟩) ∨
      (∃ name ks, c.st.types[id]? = some ⟨name,.variant ks⟩))
    (lay : Front.lay c.st Front.layDepth (.def_ id) = some τ)
    (values : ∀ a : ScanCx, c.st = a.st → ListedValues d a Φ Γ c (.def_ id)) :
    TypedInputs d n Φ Γ base c (.def_ id) τ := by
  rw [TypedInputs.eq_def]
  rintro ⟨a,owner,⟨⟨m,size⟩,visits⟩⟩
  have state := same.trans (congrArg Cx.st owner.symm)
  have layout : c.lay (.def_ id) = .ok τ := by rw [Cx.lay,lay]; rfl
  cases n with
  | zero => contradiction
  | succ k =>
    have dispatch : Sizing.ofType a (k+1) .typeDom (.def_ id) =
        Sizing.ofType a k .tyVals (.def_ id) := by
      rcases decl with ⟨_,_,hit⟩ | ⟨_,_,hit⟩ <;>
        simp only [Sizing.ofType,← state,hit,↓reduceIte]
    rw [dispatch] at size visits
    obtain ⟨xs,run,_⟩ := values a state lay (show Counted d a
      (Sizing.ofType a k .tyVals (.def_ id)) m from ⟨size,visits⟩)
    refine ⟨setLit τ xs,?_⟩
    rw [typeDom.eq_def]
    rcases decl with ⟨_,_,hit⟩ | ⟨_,_,hit⟩ <;>
      simp only [hit,↓reduceIte,layout,Bind.bind,Except.bind,run] <;> rfl

theorem atomLayout {id : Nat} {name labels}
    (clear : c.st.opaqueTys = [])
    (decl : c.st.types[id]? = some ⟨name,.atoms labels⟩)
    (lay : Front.lay c.st Front.layDepth (.def_ id) = some τ) :
    τ = .atom := by
  rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay] at lay
  simp only [clear,List.contains_nil,Bool.false_eq_true,↓reduceIte,decl,
    Bind.bind,Option.bind] at lay
  cases lay
  rfl

/-- A direct atom binder spends one dispatch on typeDom and one
on tyDom. It enumerates indices at the final atom base, including
when no label is present. -/
theorem atomInputs {id : Nat} {name labels}
    (clear : c.st.opaqueTys = [])
    (decl : c.st.types[id]? = some ⟨name,.atoms labels⟩)
    (lay : Front.lay c.st Front.layDepth (.def_ id) = some τ) :
    TypedInputs d n Φ Γ base c (.def_ id) τ := by
  cases atomLayout clear decl lay
  rw [TypedInputs.eq_def]
  rintro ⟨_,_,⟨⟨m,size⟩,_⟩⟩
  match n with
  | 0 | 1 => contradiction
  | k+2 =>
    rw [typeDom.eq_def]
    simp only [decl]
    rw [tyDom.eq_def]
    simp only [decl]
    exact ⟨_,rfl⟩

namespace Listed

theorem orderedAtoms {xs : List Nat} (asc : xs.Pairwise (· < ·)) :
    IR.Inc (xs.map Val.atom) := by
  refine List.pairwise_map.mpr (asc.imp ?_)
  intro i j lt
  rw [Val.cmp]
  exact Nat.compare_eq_lt.mpr lt

/-- The indices in an atom domain increase even when a previous
declaration has already consumed the first atom IDs. Canonicalizing
each suffix of the literal set therefore preserves every index. -/
theorem closedAtoms (what : String) (offset count : Nat) :
    let terms := (List.range count).map (Tm.atomLit (Φ := Φ) (Γ := Γ) <| offset + ·)
    closedElems what .atom (setLit .atom terms).e = .ok terms := by
  have loop (xs : List Nat) (asc : xs.Pairwise (· < ·)) :
      evalM elabCfg .empty (fun _ => none)
        (setLit (Φ := Φ) (Γ := Γ) .atom (xs.map Tm.atomLit)).e = .ok (.set (xs.map Val.atom)) ∧
      quoteAllAt (Φ := Φ) (Γ := Γ) .atom (xs.map Val.atom) = some (xs.map Tm.atomLit) := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨run,quote⟩ := ih (List.pairwise_cons.mp asc).2
      have ordered := orderedAtoms asc
      constructor
      · rw [List.map_cons,setLit,Tm.setInsert,evalM,run]
        exact congrArg (fun vs => EvalRes.ok (.set vs)) (IR.canonSet_inc ordered)
      · rw [List.map_cons,quoteAllAt,quote,quoteAt]; rfl
  have asc : ((List.range count).map (offset + ·)).Pairwise (· < ·) :=
    List.pairwise_map.mpr (List.pairwise_lt_range.imp fun lt => Nat.add_lt_add_left lt offset)
  obtain ⟨run,quote⟩ := loop _ asc
  simp only [List.map_map,Function.comp_def] at run quote
  dsimp only
  simp only [closedElems,run,quote]
  rfl

end Listed

/-- The outer union probe may quote the atoms after installing a
domain variable. Its length still equals the number of labels in
the declaration used by tyDom. -/
theorem atomOuterCount {id : Nat} {name labels} (Δ : TyEnv)
    (decl : c.st.types[id]? = some ⟨name,.atoms labels⟩) :
    ∃ xs, outerElems (n+1) Φ Γ c (.def_ id) .atom Δ = .ok xs ∧ xs.length = labels.length := by
  let base := (c.st.atomBases.lookup labels).getD 0
  obtain ⟨xs,run,len⟩ := closedCount (Listed.closedAtoms (Φ := Φ) (Γ := Γ)
    "a comprehension's outer binder" base labels.length) Δ
  refine ⟨xs,?_,by simpa only [List.length_map,List.length_range] using len⟩
  rw [outerElems,tyDom.eq_def]
  simp only [decl,Bind.bind,Except.bind,pure,Except.pure]
  exact run

/-- Inside a listed product or sum, the nominal atom domain is
evaluated and quoted. Each label contributes exactly one value,
even if another type has labels of the same name. -/
theorem ListedValues.atoms {id : Nat} {name labels}
    (same : c.st = a.st) (clear : c.st.opaqueTys = [])
    (decl : c.st.types[id]? = some ⟨name,.atoms labels⟩) :
    ListedValues d a Φ Γ c (.def_ id) := by
  intro n τ m lay scan
  cases atomLayout clear decl lay
  have size := scan.size
  match n with
  | 0 => contradiction
  | 1 =>
    simp only [Sizing.ofType,← same,decl] at size
    contradiction
  | k+2 =>
    simp only [Sizing.ofType,← same,decl,Sizing.count,Except.ok.injEq] at size
    subst m
    let base := (c.st.atomBases.lookup labels).getD 0
    refine ⟨(List.range labels.length).map (Tm.atomLit <| base + ·),?_,by simp⟩
    rw [tyVals.eq_def]
    simp only [decl]
    rw [tyDom.eq_def]
    simp only [decl,Bind.bind,Except.bind,pure,Except.pure]
    exact Listed.closedAtoms _ base labels.length

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
