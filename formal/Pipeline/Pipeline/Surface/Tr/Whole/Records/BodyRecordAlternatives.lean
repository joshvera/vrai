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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
