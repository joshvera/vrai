import Pipeline.Surface.Tr.Whole.Records.JointBudget
import Pipeline.Surface.Tr.Whole.Records.JointSplit
import Pipeline.Surface.Tr.Whole.Records.JointReach

/-! F0019 / #449. An occurrence-sensitive trace. Source traversal fixes the
order, identities and candidate fuel. Screen the whole walk before
checking any candidate. Neither pass calls trFull. -/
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
  caller : String
  lookupKey : Option Key
  declaration : Option (Nat × Span)
  scope : List Span
  active : List String
  fuel : Nat
  payload : Payload
  restart : Option (String × Nat)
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
    let p ← queryPath st w
    match ← resolve st w with
    | .const k => return (p.span,.constant k (slotOf st k) (numberAt st k))
    | .fn k =>
      match w.part with
      | .expr (.mk (.call ..) _) | .expr (.mk (.method ..) _)
      | .expr (.mk (.field ..) _) => return (p.span,.call k)
      | _ => return (p.span,.reference k)
    | _ => none

def emit (st : Check.St) (w : Work) : List Use :=
  (event st w).toList.map fun (s,payload) =>
    ⟨st.model.name.text,w.pos,w.unit,s,w.inst.getD "",query st w,
     (target st w).map (fun t => (t.work.unit,t.decl)),w.scope,w.active,
     w.fuel,payload,w.restart⟩

inductive Problem where
  | unfinished
  | collision (p : Position)
  | unresolved (p : Position)
  | cycle (p : Position)
  | exhausted (p : Position)
  | inconclusive (p : Position)
  | unobserved (p : Position)
  | ambiguous (p : Position)
  deriving Repr, BEq

private def structuralProblem (st : Check.St) (w : Work) : Option Problem := Id.run do
  if clashing st w then return some (.collision w.pos)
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

def problem (st : Check.St) (w : Work) : Option Problem :=
  if !singleVisit st w then some (.inconclusive w.pos)
  else if w.fuel == 0 then some (.exhausted w.pos)
  else structuralProblem st w

def ordered (g : Graph) (st : Check.St) : List Work :=
  let es := entries st
  let group := fun (k : String) => es.filter fun w => w.pos.group == k
  group "binding" ++ layout g st ++ group "init" ++ group "next" ++
    es.filter fun w => !["binding","init","next"].contains w.pos.group

/-- Work allowance counts nodes, not translation fuel. No memoization:
each entry into a declaration produces another occurrence. -/
def walk (st : Check.St) :
    Nat → List Work → Except Problem (List Use)
  | _, [] => .ok []
  | 0, _::_ => .error .unfinished
  | n+1, w::ws =>
    match problem st w with
    | some err => .error err
    | none => (walk st n (children st w ++ ws)).map (emit st w ++ ·)

private def route (x : Use) : Option String × List Nat :=
  match x.restart with
  | some (k,n) => (some k,x.pos.path.drop n)
  | none => (none,x.pos.path)

/-- A replay stops at the first matching lookup. It cannot check a
second path to the same site within that item. Repeated
references to a predicate are safe when they re-enter the same block
at the same relative path. Each occurrence still has its full position. -/
def ambiguous (xs : List Use) : Option Position := Id.run do
  let mut seen : Std.HashMap (String × Nat × Nat × Key) (Option String × List Nat) := {}
  for x in xs do
    let .constant .. := x.payload | continue
    let some q := x.lookupKey | continue
    let address := (x.pos.group,x.pos.entry,x.pos.item,q)
    if let some old := seen.get? address then
      if old != route x then return some x.pos
    seen := seen.insert address (route x)
  return none

def failedCheck (st : Check.St) (x : Use) : Bool :=
  match x.payload with
  | .constant .. => match x.lookupKey with
    | none => true
    | some q => !Budget.confirms st x.pos x.caller q x.fuel
  | _ => false

/-- Only compare cutoffs after checking all routes, including branches
later than the read under test. There is no partial result on refusal. -/
def trace (g : Graph) (st : Check.St) (steps : Nat) : Except Problem (List Use) :=
  match walk st steps (ordered g st) with
  | .error e => .error e
  | .ok xs => match ambiguous xs with
    | some p => .error (.ambiguous p)
    | none => match xs.find? (failedCheck st) with
      | some x => .error (.unobserved x.pos)
      | none => .ok xs

/-- The derivation records the whole work list. Neither a caller-chosen
subsequence nor a successful trace equation is a constructor. -/
inductive Visits (st : Check.St) :
    List Work → Nat → List Use → Prop where
  | done : Visits st [] 0 []
  | step {w ws n xs} (ok : problem st w = none)
      (rest : Visits st (children st w ++ ws) n xs) :
      Visits st (w::ws) (n+1) (emit st w ++ xs)

variable {g : Graph} {st : Check.St}
  {ws : List Work} {n : Nat} {xs ys : List Use}

theorem Visits.run (h : Visits st ws n xs) (extra : Nat) :
    walk st (extra + n) ws = .ok xs := by
  induction h with
  | done => cases extra <;> rfl
  | step ok _ ih =>
    simp [walk,ok,ih,Except.map]

theorem visits_of_success (ok : walk st n ws = .ok xs) :
    ∃ count, Visits st ws count xs := by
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
      cases h : problem st w with
      | some => simp [h] at ok
      | none =>
        cases tail : walk st n (children st w ++ ws) with
        | error => simp [h,tail,Except.map] at ok
        | ok rest =>
          have eq : emit st w ++ rest = xs := by simpa [h,tail,Except.map] using ok
          subst xs
          obtain ⟨k,v⟩ := ih tail
          exact ⟨k+1,.step h v⟩

/-- A route outside the single-visit fragment, even if there would
be no Use for the offending node. -/
inductive Unsafe (st : Check.St) : List Work → Prop where
  | here {w ws} (hazard : singleVisit st w = false) : Unsafe st (w::ws)
  | later {w ws} (rest : Unsafe st (children st w ++ ws)) : Unsafe st (w::ws)

theorem Visits.noUnsafe (h : Visits st ws n xs) : ¬ Unsafe st ws := by
  induction h with
  | done => intro bad; cases bad
  | step ok _ ih =>
    intro bad
    cases bad with
    | here hazard => simp [problem,hazard] at ok
    | later rest => exact ih rest

/-- Executable success excludes every unsupported node and every
failed cutoff check. Neither property assumes TraceCovered. -/
theorem trace_screened (ok : trace g st n = .ok xs) :
    ¬ Unsafe st (ordered g st) ∧ xs.find? (failedCheck st) = none := by
  cases hit : walk st n (ordered g st) with
  | error => simp [trace,hit] at ok
  | ok us =>
    obtain ⟨_,v⟩ := visits_of_success hit
    refine ⟨v.noUnsafe,?_⟩
    cases a : ambiguous us with
    | some => simp [trace,hit,a] at ok
    | none =>
      cases c : us.find? (failedCheck st) with
      | some => simp [trace,hit,a,c] at ok
      | none =>
        have eq : us = xs := by simpa only [trace,hit,a,c,Except.ok.injEq] using ok
        exact eq ▸ c

theorem visited_root {w : Work} (hw : w ∈ ordered g st) :
    Reach st (seeds g st) w := by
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
    (roots : ∀ x ∈ w::ws, Reach st (seeds g st) x) :
    ∀ x ∈ children st w ++ ws, Reach st (seeds g st) x := by
  intro x hx
  rcases List.mem_append.mp hx with kid | sibling
  · exact .child (roots _ (.head _)) kid
  · exact roots _ (.tail _ sibling)

/-- A lookup in a prefix of walk, even when the site emits no event
or the walk stops there. In particular this includes local shadows. -/
inductive Inspects (st : Check.St) (q : Key) : List Work → Prop where
  | here {w ws} (site : query st w = some q) : Inspects st q (w::ws)
  | later {w ws} (ok : problem st w = none)
      (rest : Inspects st q (children st w ++ ws)) : Inspects st q (w::ws)

theorem inspected_reachable {q : Key} (h : Inspects st q (ordered g st)) :
    Reachable g st q := by
  have go (pending : List Work) (seen : Inspects st q pending)
      (roots : ∀ w ∈ pending, Reach st (seeds g st) w) : Reachable g st q := by
    induction seen with
    | here site => exact ⟨_,roots _ (.head _),site⟩
    | later _ _ ih => exact ih (advance roots)
  exact go _ h (fun _ hx => visited_root hx)

theorem Visits.reachable (h : Visits st ws n xs)
    (roots : ∀ w ∈ ws, Reach st (seeds g st) w) :
    ∀ x ∈ xs, ∃ w, Reach st (seeds g st) w ∧ x ∈ emit st w := by
  induction h with
  | done => simp
  | @step w tail _ _ _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with now | later
    · exact ⟨w,roots _ (.head _),now⟩
    exact ih (advance roots) x later

structure TraceCovered (g : Graph) (st : Check.St)
    (j : Inventory) (xs : List Use) : Prop where
  split : IndexedSplit st.model.entries j
  clear : Clear g st
  visits : ∃ n, Visits st (ordered g st) n xs
  distinctRoutes : ambiguous xs = none
  checked : xs.find? (failedCheck st) = none

variable {j : Inventory}

theorem TraceCovered.trace_eq (h : TraceCovered g st j xs) :
    ∃ n, ∀ extra, trace g st (extra + n) = .ok xs := by
  obtain ⟨n,v⟩ := h.visits
  refine ⟨n,fun extra => ?_⟩
  simp only [trace,v.run extra,h.distinctRoutes,h.checked]

/-- The evidence is for the five counterfactual outcomes at the
source budget. It is not a log of the unmodified translator. -/
theorem TraceCovered.confirmed (h : TraceCovered g st j xs) {x : Use} (mem : x ∈ xs)
    {key slot number} (read : x.payload = .constant key slot number) :
    ∃ q, x.lookupKey = some q ∧ Budget.Witness st x.pos x.caller q x.fuel := by
  have check := List.find?_eq_none.mp h.checked x mem
  cases q : x.lookupKey with
  | none => simp [failedCheck,read,q] at check
  | some site =>
    refine ⟨site,rfl,Budget.confirmed ?_⟩
    simpa [failedCheck,read,q] using check

theorem uses_unique (a : TraceCovered g st j xs)
    {other : Inventory} (b : TraceCovered g st other ys) : xs = ys := by
  obtain ⟨n,h⟩ := a.trace_eq
  obtain ⟨m,k⟩ := b.trace_eq
  have first := h m
  rw [Nat.add_comm,k n] at first
  exact (Except.ok.inj first).symm

theorem TraceCovered.lookup (h : TraceCovered g st j xs)
    {x q} (mem : x ∈ xs) (site : x.lookupKey = some q) :
    Reachable g st q ∧ st.resClash.contains q = false := by
  obtain ⟨_,v⟩ := h.visits
  obtain ⟨w,hw,ev⟩ := v.reachable (g := g) (fun _ hx => visited_root hx) x mem
  unfold emit at ev
  obtain ⟨⟨s,p⟩,_,rfl⟩ := List.mem_map.mp ev
  have reachable : Reachable g st q := ⟨w,hw,site⟩
  exact ⟨reachable,h.clear q reachable⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
