import Pipeline.Surface.Tr.Whole.Records.JointReach

/-! F0019 / #449. A source-only, occurrence-sensitive trace. The proof
uses a local derivation for each transition, without running trFull. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
open _root_.Surface

inductive Payload where
  | binding (key : String)
  | constant (key : String) (slot : Option Nat) (number : Option Int)
  | call (key : String)
  | reference (key : String)
  | domain
  | fairClause
  deriving BEq, Repr

structure Use where
  model : String
  pos : Position
  unit : Nat
  span : Span
  lookupKey : Option Key
  declaration : Option (Nat × Span)
  scope : List Span
  active : List String
  fuel : Nat
  payload : Payload
  deriving BEq, Repr

def slotOf (st : Check.St) (key : String) : Option Nat :=
  (Constants.bindings st.model.entries).findSome? fun
    | (i,.const n _ _) => if n.text == key then some i else none
    | _ => none

private def numberAt (st : Check.St) (k : String) : Option Int := do
  let d ← st.consts.get? k
  let some (.mk (.int n) _) := d.value | none
  return n

private def event (st : Check.St) (w : Work) : Option (Span × Payload) := do
  match w.part with
  | .entry (.const n _ s) | .entry (.atoms n _ s) => return (s,.binding n.text)
  | .domain (.mk _ _ s) => return (s,.domain)
  | .clause e => return (e.sp,.fairClause)
  | _ =>
    let p ← queryPath w.part
    match ← resolve st w with
    | .const k => return (p.span,.constant k (slotOf st k) (numberAt st k))
    | .fn k =>
      match w.part with
      | .expr (.mk (.call ..) _) | .expr (.mk (.method ..) _) => return (p.span,.call k)
      | _ => return (p.span,.reference k)
    | _ => none

def emit (st : Check.St) (w : Work) : List Use :=
  (event st w).toList.map fun (s,payload) =>
    ⟨st.model.name.text,w.pos,w.unit,s,query st w,
     (target st w).map (fun t => (t.work.unit,t.decl)),w.scope,w.active,w.fuel,payload⟩

/-- Recursive pure calls still emit their site and evaluate their arguments.
A cycle through a constant or an action is an error instead. -/
def visitKids (st : Check.St) (hist : History) (w : Work) :=
  (children st hist w).filter fun x =>
    !(x.stamp.any fun stamp => w.active.contains stamp.1)

inductive Problem where
  | unfinished
  | collision (p : Position)
  | unresolved (p : Position)
  | cycle (p : Position)
  | exhausted (p : Position)
  deriving Repr, BEq

def problem (st : Check.St) (hist : History) (w : Work) : Option Problem := Id.run do
  if clashing st hist w then return some (.collision w.pos)
  if w.fuel == 0 then return some (.exhausted w.pos)
  let dest := target st w
  if let some t := dest then
    if w.active.contains t.name && !t.pureFn then return some (.cycle w.pos)
  else
    match resolve st w with
    | some (.const _) | some (.fn _) => return some (.unresolved w.pos)
    | none =>
      if let .expr (.mk (.path _) _) := w.part then return some (.unresolved w.pos)
    | _ => pure ()
  return none

def ordered (g : Graph) (st : Check.St) : List Work :=
  let es := entries st
  let group := fun (k : String) => es.filter fun w => w.pos.group == k
  group "binding" ++ layout g st ++ group "init" ++ group "next" ++
    es.filter fun w => !["binding","init","next"].contains w.pos.group

/-- Work allowance counts nodes, not translation fuel. No memoization:
each entry into a declaration produces another occurrence. -/
def walk (st : Check.St) (hist : History) :
    Nat → List Work → Except Problem (List Use)
  | _, [] => .ok []
  | 0, _::_ => .error .unfinished
  | n+1, w::ws =>
    match problem st hist w with
    | some err => .error err
    | none => (walk st hist n (visitKids st hist w ++ ws)).map (emit st w ++ ·)

def trace (g : Graph) (st : Check.St) (hist : History) (steps : Nat) :=
  walk st hist steps (ordered g st)

/-- The derivation records the whole work list. Neither a caller-chosen
subsequence nor a successful trace equation is a constructor. -/
inductive Visits (st : Check.St) (hist : History) :
    List Work → Nat → List Use → Prop where
  | done : Visits st hist [] 0 []
  | step {w ws n xs} (ok : problem st hist w = none)
      (rest : Visits st hist (visitKids st hist w ++ ws) n xs) :
      Visits st hist (w::ws) (n+1) (emit st w ++ xs)

variable {g : Graph} {st : Check.St} {hist : History}
  {ws : List Work} {n : Nat} {xs ys : List Use}

theorem Visits.run (h : Visits st hist ws n xs) (extra : Nat) :
    walk st hist (extra + n) ws = .ok xs := by
  induction h with
  | done => cases extra <;> rfl
  | step ok _ ih =>
    simp [Nat.add_succ,walk,ok,ih,Except.map]

theorem visits_of_success (ok : walk st hist n ws = .ok xs) :
    ∃ count, Visits st hist ws count xs := by
  induction n generalizing ws xs with
  | zero =>
    cases ws with
    | nil =>
      have eq : [] = xs := by simpa [walk] using ok
      subst xs
      exact ⟨0,.done⟩
    | cons => simp [walk] at ok
  | succ n ih =>
    cases ws with
    | nil =>
      have eq : [] = xs := by simpa [walk] using ok
      subst xs
      exact ⟨0,.done⟩
    | cons w ws =>
      rw [walk] at ok
      cases h : problem st hist w with
      | some => simp [h] at ok
      | none =>
        cases tail : walk st hist n (visitKids st hist w ++ ws) with
        | error => simp [h,tail,Except.map] at ok
        | ok rest =>
          have eq : emit st w ++ rest = xs := by simpa [h,tail,Except.map] using ok
          subst xs
          obtain ⟨k,v⟩ := ih tail
          exact ⟨k+1,.step h v⟩

theorem visited_root {w : Work} (hw : w ∈ ordered g st) :
    Reach st hist (seeds g st) w := by
  apply Reach.root
  unfold ordered at hw
  simp only [List.mem_append,List.mem_filter] at hw
  unfold seeds
  rcases hw with (((a|b)|c)|d)|e
  · exact List.mem_append_left _ a.1
  · exact List.mem_append_right _ b
  · exact List.mem_append_left _ c.1
  · exact List.mem_append_left _ d.1
  · exact List.mem_append_left _ e.1

private theorem advance {w : Work}
    (roots : ∀ x ∈ w::ws, Reach st hist (seeds g st) x) :
    ∀ x ∈ visitKids st hist w ++ ws, Reach st hist (seeds g st) x := by
  intro x hx
  rcases List.mem_append.mp hx with kid | sibling
  · exact .child (roots _ (.head _)) (List.mem_filter.mp kid).1
  · exact roots _ (.tail _ sibling)

/-- A lookup in a prefix of walk, even when the site emits no event
or the walk stops there. In particular this includes local shadows. -/
inductive Inspects (st : Check.St) (hist : History) (q : Key) : List Work → Prop where
  | here {w ws} (site : query st w = some q) : Inspects st hist q (w::ws)
  | later {w ws} (ok : problem st hist w = none)
      (rest : Inspects st hist q (visitKids st hist w ++ ws)) : Inspects st hist q (w::ws)

theorem inspected_reachable {q : Key} (h : Inspects st hist q (ordered g st)) :
    Reachable g st hist q := by
  have go (pending : List Work) (seen : Inspects st hist q pending)
      (roots : ∀ w ∈ pending, Reach st hist (seeds g st) w) : Reachable g st hist q := by
    induction seen with
    | here site => exact ⟨_,roots _ (.head _),site⟩
    | later _ _ ih => exact ih (advance roots)
  exact go _ h (fun _ hx => visited_root hx)

theorem Visits.reachable (h : Visits st hist ws n xs)
    (roots : ∀ w ∈ ws, Reach st hist (seeds g st) w) :
    ∀ x ∈ xs, ∃ w, Reach st hist (seeds g st) w ∧ x ∈ emit st w := by
  induction h with
  | done => simp
  | @step w tail _ _ _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with now | later
    · exact ⟨w,roots _ (.head _),now⟩
    exact ih (advance roots) x later

structure TraceCovered (g : Graph) (st : Check.St) (hist : History)
    (j : Inventory) (xs : List Use) : Prop where
  split : IndexedSplit st.model.entries j
  clear : Clear g st hist
  visits : ∃ n, Visits st hist (ordered g st) n xs

variable {j : Inventory}

theorem TraceCovered.trace_eq (h : TraceCovered g st hist j xs) :
    ∃ n, ∀ extra, trace g st hist (extra + n) = .ok xs := by
  obtain ⟨n,v⟩ := h.visits
  exact ⟨n,v.run⟩

theorem uses_unique (a : TraceCovered g st hist j xs)
    {other : Inventory} (b : TraceCovered g st hist other ys) : xs = ys := by
  obtain ⟨n,h⟩ := a.trace_eq
  obtain ⟨m,k⟩ := b.trace_eq
  have first := h m
  rw [Nat.add_comm,k n] at first
  exact (Except.ok.inj first).symm

theorem TraceCovered.lookup (h : TraceCovered g st hist j xs)
    {x q} (mem : x ∈ xs) (site : x.lookupKey = some q) :
    Reachable g st hist q ∧ hist.contains q = false := by
  obtain ⟨_,v⟩ := h.visits
  obtain ⟨w,hw,ev⟩ := v.reachable (g := g) (fun _ hx => visited_root hx) x mem
  unfold emit at ev
  obtain ⟨⟨s,p⟩,_,rfl⟩ := List.mem_map.mp ev
  have reachable : Reachable g st hist q := ⟨w,hw,site⟩
  exact ⟨reachable,h.clear q reachable⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
