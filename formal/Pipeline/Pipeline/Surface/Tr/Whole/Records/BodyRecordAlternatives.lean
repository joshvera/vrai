import Pipeline.Surface.Tr.Whole.Records.BodyRecordProbes
import Pipeline.Surface.Tr.Whole.Records.BodyRecordActions

/-! F0019, #440. Invert the checked alternative loop. Later alternatives
start in a fresh scope and check against the first pattern's actual writes.
The count is taken before leave, never in the surrounding scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (M St IPat)
open BodyHistory (bindRun scopeRun)

abbrev Exports := List (String × Check.Ty)

def top (b : St) := b.body.scopes.head?.getD []

def exported (b m : St) : Exports :=
  ((top m).take ((top m).length - (top b).length)).map fun (x,t,_) => (x,t)

variable {b m z : St} {names : Exports} {d : Nat} {t : Check.Ty}
  {ps : List Pattern} {s : Span} {pat : IPat} {bound : Option Exports}

private def distinctNames (s : Span) (names xs : Exports) : M PUnit :=
  forIn xs PUnit.unit fun (name, _) _ => do
    if names.countP (·.1 == name) > 1 then Check.err s s!"alternative binds {name} twice"
    pure (.yield PUnit.unit)

private theorem distinctRun {xs : Exports}
    (h : (distinctNames s names xs).run b = .ok (PUnit.unit,m)) :
    m = b ∧ ∀ x ∈ xs, names.countP (·.1 == x.1) ≤ 1 := by
  induction xs with
  | nil => cases h; exact ⟨rfl,by simp⟩
  | cons pair xs ih =>
    obtain ⟨name,ty⟩ := pair
    simp only [distinctNames,List.forIn_cons] at h
    split at h
    · contradiction
    · rename_i ok
      simp only [pure_bind] at h
      obtain ⟨same,tail⟩ := ih h
      exact ⟨same,List.forall_mem_cons.mpr ⟨Nat.le_of_not_gt ok,tail⟩⟩

private def requireNames (s : Span) (actual : List (String × Check.Ty × Check.Opaque))
    (xs : Exports) : M PUnit :=
  forIn xs PUnit.unit fun (name, _) _ => do
    if actual.countP (·.1 == name) != 1 then
      Check.err s s!"every alternative must bind {name}, with one type"
    pure (.yield PUnit.unit)

private theorem requireRun {actual : List (String × Check.Ty × Check.Opaque)}
    (h : (requireNames s actual names).run b = .ok (PUnit.unit,m)) :
    m = b ∧ ∀ x ∈ names, actual.countP (·.1 == x.1) = 1 := by
  induction names with
  | nil => cases h; exact ⟨rfl,by simp⟩
  | cons pair xs ih =>
    obtain ⟨name,ty⟩ := pair
    simp only [requireNames,List.forIn_cons] at h
    split at h
    · contradiction
    · rename_i ok
      simp only [pure_bind] at h
      obtain ⟨same,tail⟩ := ih h
      exact ⟨same,List.forall_mem_cons.mpr ⟨by simpa using ok,tail⟩⟩

/-- A trace retains positions, including repeated equal alternatives. -/
inductive AlternativeRuns (d : Nat) (t : Check.Ty) (names : Exports) :
    St → List Pattern → List IPat → St → Prop where
  | done {b : St} : AlternativeRuns d t names b [] [] b
  | cons {b a u next z p result rest results}
      (enter : Check.enter.run b = .ok ((),a))
      (check : (Check.patternAt d p t (some names)).run a = .ok (result,u))
      (once : ∀ x ∈ names, (top u).countP (·.1 == x.1) = 1)
      (leave : Check.leave.run u = .ok ((),next))
      (later : AlternativeRuns d t names next rest results z) :
      AlternativeRuns d t names b (p::rest) (result::results) z

private def loopAlts (d : Nat) (t : Check.Ty) (names : Exports)
    (seen : List IPat) (ps : List Pattern) : M IPat := do
  let mut out := seen
  for alt in ps do
    let next ← Check.scope do
      let next ← Check.patternAt d alt t (some names)
      let actual := top (← get)
      for (name, _) in names do
        if actual.countP (·.1 == name) != 1 then
          Check.err alt.sp s!"every alternative must bind {name}, with one type"
      return next
    out := out ++ [next]
  return .or out

private theorem alternativesRun {seen : List IPat}
    (h : (loopAlts d t names seen ps).run b = .ok (pat,z)) :
    ∃ results, pat = .or (seen ++ results) ∧ AlternativeRuns d t names b ps results z := by
  induction ps generalizing b seen with
  | nil =>
    simp only [loopAlts,List.forIn_nil,pure_bind] at h
    cases h
    exact ⟨[],by rw [List.append_nil],.done⟩
  | cons p ps ih =>
    simp only [loopAlts,List.forIn_cons,bind_assoc] at h
    obtain ⟨r,next,head,tail⟩ := bindRun h
    simp only [pure_bind] at tail
    obtain ⟨a,y,enter,inside,leave⟩ := scopeRun head
    obtain ⟨result,u,check,rest⟩ := bindRun inside
    rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
    obtain ⟨⟨⟩,w,counts,last⟩ := bindRun rest
    obtain ⟨same,once⟩ := requireRun (s := p.sp) (actual := top u) (names := names) counts
    subst w
    cases last
    obtain ⟨rs,eq,more⟩ := ih (b := next) (seen := seen ++ [result]) tail
    exact ⟨result::rs,by rw [eq,List.append_assoc] <;> rfl,.cons enter check once leave more⟩

set_option maxHeartbeats 1500000 in
theorem checkedAlternatives
    (run : (Check.patternAt (d+1) (.mk (.or ps) s) t bound).run b = .ok (pat,z)) :
    ∃ first m results, pat = .or (first :: results) ∧
      (Check.patternAt d ps.head! t bound).run b = .ok (first,m) ∧
      (∀ x ∈ exported b m, (exported b m).countP (·.1 == x.1) ≤ 1) ∧
      AlternativeRuns d t (exported b m) m ps.tail results z := by
  rw [Check.patternAt.eq_def] at run
  dsimp only at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨first,u,one,rest⟩ := bindRun run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at rest
  obtain ⟨⟨⟩,v,unique,later⟩ := bindRun rest
  obtain ⟨same,distinct⟩ := distinctRun (s := s) (names := exported b u) (xs := exported b u) unique
  subst v
  obtain ⟨results,eq,all⟩ := alternativesRun (ps := ps.tail) (seen := [first])
    (names := exported b u) (d := d) (t := t) later
  exact ⟨first,u,results,eq,one,distinct,all⟩

/-- Each later alternative supplies every exported name in its own
scope. The enclosing frame cannot supply a missing binding. -/
theorem AlternativeRuns.present {p : Pattern} {rest : List Pattern} {results : List IPat}
    (runs : AlternativeRuns d t names b (p::rest) (pat::results) z) :
    ∃ a u, Check.enter.run b = .ok ((),a) ∧ top a = [] ∧
      (Check.patternAt d p t (some names)).run a = .ok (pat,u) ∧
      ∀ x ∈ names, ∃ ty o, (x.1,ty,o) ∈ top u := by
  cases runs with
  | cons enter check once leave later =>
    refine ⟨_,_,enter,by cases enter; rfl,check,?_⟩
    intro x mem
    have positive := Nat.lt_of_lt_of_eq Nat.zero_lt_one (once x mem).symm
    obtain ⟨⟨name,ty,o⟩,hit,eq⟩ := List.countP_pos_iff.mp positive
    have same : name = x.1 := eq_of_beq eq
    subst name
    exact ⟨ty,o,hit⟩

open BodyStmt.Guard (bare probeThen)

/-- The binding branch of a later path checks its type against the
exported lookup before writing the name. The miss is at this visit. -/
theorem checkedBoundName {path : _root_.Surface.Path}
    (run : (Check.patternAt (d+1) (.mk (.path path) s) t (some names)).run b = .ok (pat,z))
    (miss : (bare d path t).run b = .ok (none,b)) :
    pat = .bind ∧ names.lookup (Check.pathText path) = some t ∧
      top z = (Check.pathText path,t,.none) :: top b := by
  rw [Check.patternAt.eq_def] at run
  obtain ⟨cs,u,read,flow⟩ := bindRun run
  clear run
  dsimp only at flow
  rw [probeThen] at flow
  obtain ⟨opt,m,probe,rest⟩ := bindRun flow
  have resolve : (bare d path t).run b = .ok (opt,m) := by
    rw [bare,StateT.run_bind,read]
    exact probe
  rw [miss] at resolve
  cases resolve
  dsimp only at rest
  obtain ⟨_,_,get,rest⟩ := bindRun rest
  cases get
  split at rest
  · obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction
  cases found : names.lookup (Check.pathText path) with
  | none => rw [found] at rest; contradiction
  | some ty =>
    simp only [found] at rest
    split at rest
    · rename_i equal
      have same : ty = t := eq_of_beq equal
      subst ty
      cases rest
      refine ⟨rfl,rfl,?_⟩
      change top (BodyBindings.push b ⟨.source (Check.pathText path),t,.none⟩) = _
      unfold top BodyBindings.push
      cases b.body.scopes <;> rfl
    · contradiction

/-- A later bare binder and the first alternative agree on all local
type reads. Neither the order nor the values of outer locals matter. -/
theorem AlternativeRuns.boundName {path : _root_.Surface.Path} {rest : List Pattern}
    {results : List IPat}
    (runs : AlternativeRuns (d+1) t names b (.mk (.path path) s :: rest) (pat::results) z)
    (miss : ∀ a, Check.enter.run b = .ok ((),a) → (bare d path t).run a = .ok (none,a)) :
    ∃ a u, Check.enter.run b = .ok ((),a) ∧
      (Check.patternAt (d+1) (.mk (.path path) s) t (some names)).run a = .ok (pat,u) ∧
      ∀ key, ((top u).lookup key).map Prod.fst = names.lookup key := by
  cases runs with
  | cons enter check once leave later =>
    obtain ⟨_,bound,write⟩ := checkedBoundName check (miss _ enter)
    refine ⟨_,_,enter,check,exportLookup once ?_⟩
    cases enter
    rw [write]
    intro y mem
    change y ∈ [(Check.pathText path,t,Check.Opaque.none)] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact bound

private theorem memberRun {p : Pattern} {results : List IPat}
    (runs : AlternativeRuns d t names b ps results z) (mem : p ∈ ps) :
    ∃ a r u, top a = [] ∧ (Check.patternAt d p t (some names)).run a = .ok (r,u) := by
  induction runs with
  | done => simp at mem
  | cons enter check once leave later ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨_,_,_,by cases enter; rfl,check⟩
    exact ih h

/-- The checker depth decreases at each expansion. A later alternative
may have a different bound argument and scope from the arm as a whole. -/
def CheckedHead (d : Nat) (t : Check.Ty) (p : Pattern) : Prop :=
  ∃ k a r u bd, k ≤ d ∧ top a = [] ∧ (Check.patternAt k p t bd).run a = .ok (r,u)

theorem CheckedHead.expand {p : Pattern} (parent : CheckedHead d t (.mk (.or ps) s))
    (mem : p ∈ ps) : CheckedHead d t p := by
  obtain ⟨k,a,r,u,bd,le,fresh,run⟩ := parent
  cases k with
  | zero => rw [Check.patternAt.eq_def] at run; contradiction
  | succ k =>
    have smaller := Nat.le_trans (Nat.le_succ k) le
    obtain ⟨first,m,results,_,one,_,later⟩ := checkedAlternatives run
    cases ps with
    | nil => simp at mem
    | cons q rest =>
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨k,a,first,m,bd,smaller,fresh,one⟩
      obtain ⟨v,w,y,empty,check⟩ := memberRun (p := p) later h
      exact ⟨k,v,w,y,_,smaller,empty,check⟩

variable {state : Check.Ty} {src : Arms} {body : SExpr} {pos : Span}

theorem Origin.checked {arm : _root_.Surface.Arm} (origin : Origin d t state b src arm) :
    match arm with
    | .mk p _ _ => CheckedHead d t p := by
  induction origin with
  | head enter pattern child => exact ⟨d,_,_,_,none,Nat.le_refl _,by cases enter; rfl,pattern⟩
  | tail enter pattern child leave later ih => exact ih
  | expand parent member ih => exact CheckedHead.expand ih member

variable {name : String} {fields : List PatternField} {fuel : Nat} {binds : List (Nat × String)}

/-- Peel exactly the alternatives traversed by the flat probe. -/
private theorem probeOrigin {p : Pattern} (origin : Origin d t state b src (.mk p body pos))
    (hit : patBinds name fields fuel p = some (.ok binds)) :
    ∃ q k, k ≤ fuel ∧ Origin d t state b src (.mk q body pos) ∧
      (∀ xs sp, q ≠ Pattern.mk (.or xs) sp) ∧ patBinds name fields k q = some (.ok binds) := by
  induction fuel generalizing p with
  | zero => rw [patBinds] at hit; contradiction
  | succ k ih =>
    by_cases alt : ∃ xs sp, p = Pattern.mk (.or xs) sp
    · obtain ⟨xs,sp,rfl⟩ := alt
      change xs.findSome? (patBinds name fields k) = some (.ok binds) at hit
      obtain ⟨q,mem,selected⟩ := List.exists_of_findSome?_eq_some hit
      obtain ⟨r,n,le,rest⟩ := ih (p := q) (.expand origin mem) selected
      exact ⟨r,n,Nat.le_trans le (Nat.le_succ k),rest⟩
    exact ⟨p,k+1,Nat.le_refl _,origin,fun xs sp eq => alt ⟨xs,sp,eq⟩,hit⟩

/-- The body and projected bindings both come from a checked arm.
Keep its origin for the branch induction, even when its successful
probe was inside several or-patterns. -/
theorem ArmRuns.selected {seen : List IPat} (runs : ArmRuns d t state s b seen src z)
    (hit : ctorArm name fields fuel src = .ok (binds,body)) :
    ∃ p pos k, k ≤ fuel ∧ Origin d t state b src (.mk p body pos) ∧ CheckedHead d t p ∧
      (∀ xs sp, p ≠ Pattern.mk (.or xs) sp) ∧ patBinds name fields k p = some (.ok binds) := by
  let probe : _root_.Surface.Arm → Option (E (List (Nat × String)) × SExpr) :=
    fun (.mk p e _) => (patBinds name fields fuel p).map (·,e)
  obtain ⟨pre,⟨p,e,pos⟩,rest,split,eq,_⟩ := selectedProbe (xs := src) (v := binds)
    (body := body) probe s!"translator: a match without an arm for {name}" hit
  change (patBinds name fields fuel p).map (·,e) = some (.ok binds,body) at eq
  obtain ⟨result,test,same⟩ := Option.map_eq_some_iff.mp eq
  have mem : _root_.Surface.Arm.mk p e pos ∈ src := by rw [split]; simp
  cases same
  obtain ⟨q,k,le,origin,single,chosen⟩ := probeOrigin (runs.origins _ mem) test
  exact ⟨q,pos,k,le,origin,Origin.checked origin,single,chosen⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
