import Pipeline.Surface.Tr.Whole.Records.JointSites

/-! F0019 / #449. The collision walk is breadth first and starts from
the checked entry order. It has no eligibility or signature filter. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
open _root_.Surface

private def rawRoots : _root_.Surface.ModelEntry × Nat → List Work
  | (.set k e _,i) =>
    (listOf e).zipIdx.map fun (x,n) =>
      { part := if k.text == "fairness" then .clause x else .expr x
        pos := ⟨k.text,i,n,[]⟩
        mode := match k.text with
          | "properties" => .property
          | "fairness" => .trFairIn
          | "init" | "next" => .behavior
          | _ => .predicate
        fuel := if k.text == "fairness" then 999 else 1000 }
  | (e@(.const ..),i) | (e@(.atoms ..),i) =>
    [{ part := .entry e, pos := ⟨"binding",i,0,[]⟩ }]
  | _ => []

def entries (st : Check.St) := st.model.entries.zipIdx.flatMap rawRoots

private def fields (g : Graph) (st : Check.St) : List Work := Id.run do
  let some (.def_ i) := st.stateTy | return []
  let some d := st.types[i]? | return []
  let some u := st.typeUnits[i]? | return []
  let some f := g.files[u]? | return []
  let mut out := []
  for item in f.ast.items do
    let .struct r := item | continue
    if st.units[u]!.pre ++ r.name.text == d.name then
      for (field,n) in r.fields.zipIdx do
        let w : Work := { part := .ty field.ty, pos := ⟨"field",n,0,[]⟩, unit := u }
        out := w::out
  return out.reverse

private abbrev BoundRow := String × SExpr × Nat × Bool

private def earlier (x y : BoundRow) : Bool :=
  let (a,e,u,_) := x
  let (b,f,v,_) := y
  if u != v then u < v
  else if e.sp.lo != f.sp.lo then e.sp.lo < f.sp.lo
  else if e.sp.hi != f.sp.hi then e.sp.hi < f.sp.hi
  else a <= b

def layout (g : Graph) (st : Check.St) : List Work :=
  fields g st ++ (st.boundExprs.toList.mergeSort earlier).zipIdx.map fun ((k,e,u,_),i) =>
    { part := .expr e, pos := ⟨"bound:" ++ k,i,0,[]⟩, unit := u,
      inst := some (st.boundOwner k), fuel := 998 }

def seeds (g : Graph) (st : Check.St) := entries st ++ layout g st

/-- Least closure under source edges. Trace order is deliberately absent. -/
inductive Reach (st : Check.St) (roots : List Work) : Work → Prop where
  | root {w} (present : w ∈ roots) : Reach st roots w
  | child {w x} (parent : Reach st roots w) (edge : x ∈ children st w) :
      Reach st roots x

def Reachable (g : Graph) (st : Check.St) (q : Key) : Prop :=
  ∃ w, Reach st (seeds g st) w ∧ query st w = some q

def Clear (g : Graph) (st : Check.St) : Prop :=
  ∀ q, Reachable g st q → st.resClash.contains q = false

abbrev Seen := Std.HashSet Stamp

private def enqueue (st : Check.St) (seen : Seen) (w : Work) :=
  if w.stamp.any seen.contains then [] else children st w

private def mark (seen : Seen) (w : Work) :=
  match w.stamp with
  | some s => seen.insert s
  | none => seen

/-- FIFO with declaration memoization. A work allowance is supplied by
the caller, separately from all translation costs. Exhausting it is an
inconclusive scan, never an all-clear or a source refusal. -/
def scan (st : Check.St) :
    Nat → Seen → List Work → Except String (Option Work)
  | _, _, [] => .ok none
  | 0, _, _::_ => .error "unfinished collision walk"
  | n+1, seen, w::ws =>
    if clashing st w then .ok (some w)
    else scan st n (mark seen w) (ws ++ enqueue st seen w)

def firstConflict (g : Graph) (st : Check.St) (steps : Nat) :=
  scan st steps {} (seeds g st)

variable {g : Graph} {st : Check.St} {hit : Work}

theorem firstConflict_sound {steps}
    (found : firstConflict g st steps = .ok (some hit)) :
    Reach st (seeds g st) hit ∧ clashing st hit = true := by
  let P := Reach st (seeds g st)
  have go (n : Nat) (seen : Seen) (xs : List Work) (all : ∀ w ∈ xs, P w)
      (yes : scan st n seen xs = .ok (some hit)) : P hit ∧ clashing st hit = true := by
    induction n generalizing seen xs with
    | zero => cases xs <;> simp [scan] at yes
    | succ n ih =>
      cases xs with
      | nil => simp [scan] at yes
      | cons w ws =>
        rw [scan] at yes
        split at yes
        · rename_i bad
          have eq : w = hit := by simpa using yes
          subst w
          exact ⟨all _ (.head _),bad⟩
        · refine ih _ _ ?_ yes
          intro x hx
          rcases List.mem_append.mp hx with tail | kid
          · exact all x (.tail _ tail)
          · unfold enqueue at kid
            split at kid
            · simp at kid
            · exact Reach.child (all _ (.head _)) kid
  exact go steps {} _ (fun _ h => .root h) found

theorem clear_excludes_hit {steps} (clear : Clear g st) :
    firstConflict g st steps ≠ .ok (some hit) := by
  intro found
  obtain ⟨reachable,bad⟩ := firstConflict_sound found
  unfold clashing at bad
  cases eq : query st hit with
  | none => simp [eq] at bad
  | some q => simp [eq,clear q ⟨hit,reachable,eq⟩] at bad

end Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
