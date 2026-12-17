/-! F0019, #440. Constructor probes stop at the first refusal. Within
one probe, the first matching arm fixes both its bindings and body.
Later alternatives must supply the types exported by the first one. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords

variable {α β γ ε : Type} {xs : List α}

/-- A child is needed only when all preceding probes succeeded. -/
def ProbeAt (probe : α → Except ε β) (xs : List α) (x : α) : Prop :=
  ∃ pre rest, xs = pre ++ x :: rest ∧ ∀ z ∈ pre, ∃ v, probe z = .ok v

theorem ProbeAt.mem {probe : α → Except ε β} {x : α}
    (visit : ProbeAt probe xs x) : x ∈ xs := by
  obtain ⟨pre,rest,rfl,_⟩ := visit
  simp

/-- Only the actual successful prefix needs the child induction.
The first error is retained so that the caller can distinguish fuel
exhaustion from a completed probe that calls for ordered dispatch. -/
theorem probeCases (probe : α → Except ε β) (P : α → Prop)
    (child : ∀ x v, ProbeAt probe xs x → probe x = .ok v → P x) :
    (∀ x ∈ xs, P x) ∨ ∃ pre x rest msg, xs = pre ++ x :: rest ∧
      (∀ z ∈ pre, P z) ∧ probe x = .error msg := by
  induction xs with
  | nil => exact .inl (by simp)
  | cons x xs ih =>
    cases head : probe x with
    | error msg => exact .inr ⟨[],x,xs,msg,rfl,by simp,head⟩
    | ok v =>
      have first := child x v ⟨[],xs,rfl,by simp⟩ head
      have later : ∀ z w, ProbeAt probe xs z → probe z = .ok w → P z := by
        rintro z w ⟨pre,rest,rfl,earlier⟩ hit
        exact child z w ⟨x::pre,rest,rfl,List.forall_mem_cons.mpr ⟨⟨v,head⟩,earlier⟩⟩ hit
      rcases ih later with all | ⟨pre,z,rest,msg,rfl,earlier,stop⟩
      · exact .inl (List.forall_mem_cons.mpr ⟨first,all⟩)
      exact .inr ⟨x::pre,z,rest,msg,rfl,List.forall_mem_cons.mpr ⟨first,earlier⟩,stop⟩

/-- An error in the selected arm cannot skip to a later body. -/
theorem selectedProbe {probe : α → Option (Except ε β × γ)}
    {v : β} {body picked : γ} {result : Except ε β}
    (found : xs.findSome? probe = some (result,picked))
    (hit : (do return (← result,picked) : Except ε (β × γ)) = .ok (v,body)) :
    ∃ pre x rest, xs = pre ++ x :: rest ∧ probe x = some (.ok v,body) ∧
      ∀ z ∈ pre, probe z = none := by
  cases result with
  | error => contradiction
  | ok => cases hit; exact List.findSome?_eq_some_iff.mp found

/-- An alternative can bind its variables in a different order.
The local count loop supplies presence. The individual binding checks
supply the type of each write, including any shadowed source name. -/
theorem exportLookup {names : List (String × α)} {actual : List (String × α × β)}
    (once : ∀ x ∈ names, actual.countP (·.1 == x.1) = 1)
    (typed : ∀ y ∈ actual, names.lookup y.1 = some y.2.1) (key : String) :
    (actual.lookup key).map Prod.fst = names.lookup key := by
  cases h : actual.lookup key with
  | some pair =>
    obtain ⟨pre,rest,eq,_⟩ := List.lookup_eq_some_iff.mp h
    have mem : (key,pair) ∈ actual := by rw [eq]; simp
    exact (typed _ mem).symm
  | none =>
    cases found : names.lookup key with
    | none => rfl
    | some t =>
      obtain ⟨pre,rest,eq,_⟩ := List.lookup_eq_some_iff.mp found
      have mem : (key,t) ∈ names := by rw [eq]; simp
      have positive := Nat.lt_of_lt_of_eq Nat.zero_lt_one (once _ mem).symm
      obtain ⟨x,inScope,same⟩ := List.countP_pos_iff.mp positive
      have different := List.lookup_eq_none_iff.mp h x inScope
      exact False.elim ((bne_iff_ne.mp different) (eq_of_beq same).symm)

private theorem projectedLookup (xs : List (String × α × β)) (key : String) :
    (xs.map fun (x,t,_) => (x,t)).lookup key = (xs.lookup key).map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons field xs ih =>
    obtain ⟨x,t,info⟩ := field
    by_cases eq : key = x
    · subst x
      simp
    simp only [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr eq] <;> exact ih

/-- A later alternative pushes a temporary scope above the first
alternative's exports. Removing it preserves every visible type,
including reads that pass through both scopes to an outer local. -/
theorem leaveLookup {scopes : List (List (String × α × β))}
    (agree : ∀ key, ((scopes.head?.getD []).lookup key).map Prod.fst =
      ((scopes.tail.head?.getD []).map fun (x,t,_) => (x,t)).lookup key)
    (key : String) :
    (scopes.findSome? (·.lookup key)).map Prod.fst =
      (scopes.tail.findSome? (·.lookup key)).map Prod.fst := by
  specialize agree key
  rw [projectedLookup] at agree
  cases scopes with
  | nil => rfl
  | cons localScope rest =>
    cases rest with
    | nil => simpa using agree
    | cons first outer =>
      change (localScope.lookup key).map Prod.fst = (first.lookup key).map Prod.fst at agree
      cases h : localScope.lookup key with
      | none => simp [List.findSome?_cons,h]
      | some pair =>
        rw [h] at agree
        cases hit : first.lookup key with
        | none => rw [hit] at agree; contradiction
        | some result =>
          rw [hit] at agree
          simp only [List.tail_cons,List.findSome?_cons,h,hit] <;> exact agree

/-- The inference probe promotes one index and leaves every other
index in its original order. Equal bodies still have distinct indices. -/
theorem inferFirst {i n : Nat} (hit : i ∈ List.range n) :
    (i :: (List.range n).filter (· != i)).Perm (List.range n) := by
  rw [← List.nodup_range.erase_eq_filter i]
  exact (List.perm_cons_erase hit).symm

def sourceRows (n : Nat) (rows : List (Nat × α)) :=
  (List.range n).filterMap fun i => rows.find? (·.1 == i)

private theorem restored {rows : List (Nat × α)} {order : List Nat}
    (has : ∀ i ∈ order, i ∈ rows.map Prod.fst) :
    (order.filterMap fun i => rows.find? (·.1 == i)).map Prod.fst = order := by
  induction order with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨row,mem,same⟩ := List.mem_map.mp (has i (.head _))
    cases found : rows.find? (·.1 == i) with
    | none => exact False.elim ((List.find?_eq_none.mp found row mem) (beq_iff_eq.mpr same))
    | some r =>
      have key := List.find?_some found
      have eq : r.1 = i := eq_of_beq key
      simp only [List.filterMap_cons,found,List.map_cons,eq]
      exact congrArg (i :: ·) (ih (fun j h => has j (.tail _ h)))

/-- Sorting the checker's results recovers the actual checked pair
at each source position, including the arm supplying plainness. -/
theorem sourceRowAt {rows : List (Nat × α)} {i n : Nat}
    (order : (rows.map Prod.fst).Perm (List.range n)) (lt : i < n) :
    ∃ x, (sourceRows n rows)[i]? = some (i,x) ∧ (i,x) ∈ rows := by
  have keys : (sourceRows n rows).map Prod.fst = List.range n :=
    restored (fun _ h => order.mem_iff.mpr h)
  have found := List.getElem?_range lt
  rw [← keys,List.getElem?_map] at found
  obtain ⟨⟨j,x⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨_,_,read⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hit)
  exact ⟨x,hit,List.mem_of_find?_eq_some read⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
