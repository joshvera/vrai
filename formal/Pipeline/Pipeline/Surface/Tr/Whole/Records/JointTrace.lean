import Pipeline.Surface.Tr.Whole.Records.JointBudget
import Pipeline.Surface.Tr.Whole.Records.JointSplit
import Pipeline.Surface.Tr.Whole.Records.JointReach

/-! F0019 / #449. An occurrence-sensitive trace. Source traversal fixes the
order and identities. Constant budgets come from the corresponding
translator lookup. Neither traversal nor measurement calls trFull. -/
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

/-- A constant has no fallback to the traversal's estimate. A failure
to reach the lookup makes the walk inconclusive. -/
def budget (st : Check.St) (w : Work) : Option Nat :=
  match event st w with
  | some (_,.constant ..) => (query st w).bind (Budget.measure st w.pos)
  | _ => some w.fuel

def emit (st : Check.St) (w : Work) : List Use :=
  (event st w).toList.map fun (s,payload) =>
    ⟨st.model.name.text,w.pos,w.unit,s,query st w,
     (target st w).map (fun t => (t.work.unit,t.decl)),w.scope,w.active,
     (budget st w).getD 0,payload,w.restart⟩

/-- Recursive pure calls still emit their site and evaluate their arguments.
A cycle through a constant or an action is an error instead. -/
def visitKids (st : Check.St) (w : Work) :=
  (children st w).filter fun x =>
    !(x.stamp.any fun stamp => w.active.contains stamp.1)

inductive Problem where
  | unfinished
  | collision (p : Position)
  | unresolved (p : Position)
  | cycle (p : Position)
  | exhausted (p : Position)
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
  match budget st w with
  | none => some (.unobserved w.pos)
  | some 0 => some (.exhausted w.pos)
  | some (_+1) => structuralProblem st w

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
    | none => (walk st n (visitKids st w ++ ws)).map (emit st w ++ ·)

private def route (x : Use) : Option String × List Nat :=
  match x.restart with
  | some (k,n) => (some k,x.pos.path.drop n)
  | none => (none,x.pos.path)

/-- A replay stops at the first matching lookup. Do not borrow its
budget for a second path to the same site within that item. Repeated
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

def trace (g : Graph) (st : Check.St) (steps : Nat) : Except Problem (List Use) :=
  match walk st steps (ordered g st) with
  | .error e => .error e
  | .ok xs => match ambiguous xs with
    | none => .ok xs
    | some p => .error (.ambiguous p)

/-- The derivation records the whole work list. Neither a caller-chosen
subsequence nor a successful trace equation is a constructor. -/
inductive Visits (st : Check.St) :
    List Work → Nat → List Use → Prop where
  | done : Visits st [] 0 []
  | step {w ws n xs} (ok : problem st w = none)
      (rest : Visits st (visitKids st w ++ ws) n xs) :
      Visits st (w::ws) (n+1) (emit st w ++ xs)

variable {g : Graph} {st : Check.St}
  {ws : List Work} {n : Nat} {xs ys : List Use}

theorem Visits.run (h : Visits st ws n xs) (extra : Nat) :
    walk st (extra + n) ws = .ok xs := by
  induction h with
  | done => cases extra <;> rfl
  | step ok _ ih =>
    simp [Nat.add_succ,walk,ok,ih,Except.map]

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
        cases tail : walk st n (visitKids st w ++ ws) with
        | error => simp [h,tail,Except.map] at ok
        | ok rest =>
          have eq : emit st w ++ rest = xs := by simpa [h,tail,Except.map] using ok
          subst xs
          obtain ⟨k,v⟩ := ih tail
          exact ⟨k+1,.step h v⟩

/-- Every emitted constant on a completed walk is tied to an actual
lookup fault with that fuel in the indexed request. This also applies to
walks outside the fixture grammar and to reads before a signature error. -/
theorem Visits.measured (h : Visits st ws n xs) {x : Use} (mem : x ∈ xs)
    {key slot number} (read : x.payload = .constant key slot number) :
    ∃ q, x.lookupKey = some q ∧
      Budget.replay st x.pos q = .error (missingConstant Budget.marker x.fuel) := by
  induction h with
  | done => cases mem
  | @step w tail _ _ ok _ ih =>
    rcases List.mem_append.mp mem with now | later
    · unfold emit at now
      obtain ⟨⟨s,p⟩,ev,rfl⟩ := List.mem_map.mp now
      change p = .constant key slot number at read
      subst p
      have e : event st w = some (s,.constant key slot number) := by
        simpa using ev
      cases b : budget st w with
      | none => simp [problem,b] at ok
      | some k =>
        cases q : query st w with
        | none => simp [budget,e,q] at b
        | some site =>
          have hit : Budget.measure st w.pos site = some k := by
            simpa only [budget,e,q,Option.bind_some] using b
          refine ⟨site,q,?_⟩
          change Budget.replay st w.pos site =
            .error (missingConstant Budget.marker ((budget st w).getD 0))
          rw [b]
          exact Budget.measured hit
    · exact ih later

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
    ∀ x ∈ visitKids st w ++ ws, Reach st (seeds g st) x := by
  intro x hx
  rcases List.mem_append.mp hx with kid | sibling
  · exact .child (roots _ (.head _)) (List.mem_filter.mp kid).1
  · exact roots _ (.tail _ sibling)

/-- A lookup in a prefix of walk, even when the site emits no event
or the walk stops there. In particular this includes local shadows. -/
inductive Inspects (st : Check.St) (q : Key) : List Work → Prop where
  | here {w ws} (site : query st w = some q) : Inspects st q (w::ws)
  | later {w ws} (ok : problem st w = none)
      (rest : Inspects st q (visitKids st w ++ ws)) : Inspects st q (w::ws)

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

variable {j : Inventory}

theorem TraceCovered.trace_eq (h : TraceCovered g st j xs) :
    ∃ n, ∀ extra, trace g st (extra + n) = .ok xs := by
  obtain ⟨n,v⟩ := h.visits
  refine ⟨n,fun extra => ?_⟩
  simp only [trace,v.run extra,h.distinctRoutes]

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
