import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleFrame
import Pipeline.Surface.Tr.Whole.Records.BodyExprRestores

/-! F0019, #440. Recover child observations in the order used by
the checked guard, including named fields written in shorthand. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory (bindRun)

variable {c : Cx} {t : Check.Ty} {p : _root_.Surface.Path} {sp : Span}
  {ps : List Pattern} {fs : List Check.Field} {xs : Named} {d n i : Nat}

def Children (c : Cx) (n : Nat) (qs : List (Pattern × Check.Ty)) : Prop :=
  ∀ q u, (q,u) ∈ qs → BodyLimits.replayPattern c n u q = none

private theorem zipChildren (ok : (ps.zip fs).findSome? (fun (q,f) =>
    BodyLimits.replayPattern c n f.ty q) = none) :
    Children c n (ps.zip (fs.map (·.ty))) := by
  intro q u mem
  induction ps generalizing fs with
  | nil => simp at mem
  | cons r rs ih =>
    cases fs with
    | nil => simp at mem
    | cons f fs =>
      simp only [List.map_cons,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at mem
      rw [List.zip_cons_cons,List.findSome?_cons] at ok
      cases head : BodyLimits.replayPattern c n f.ty r with
      | some bad => simp [head] at ok
      | none =>
        rcases mem with ⟨rfl,rfl⟩ | tail
        · exact head
        · exact ih (by simpa [head] using ok) tail

theorem positional (ok : BodyLimits.replayPattern c (n+1) t (.mk (.positional p ps) sp) = none)
    (seen : read c sp = some (t,.ctor t i)) (clear : c.st.opaqueTys = []) :
    ∃ name fs, c.lookupCtor t p = some (i,name,fs) ∧ Table c t p i fs ∧
      Children c n (ps.zip (fs.map (·.ty))) := by
  rw [BodyLimits.replayPattern] at ok
  dsimp only at ok
  split at ok
  · contradiction
  rename_i j name fs hit
  split at ok
  · rename_i agree
    have same := (roleAt agree).symm.trans seen
    simp only [Option.some.injEq,Prod.mk.injEq,Check.PatternRole.ctor.injEq] at same
    obtain ⟨_,_,rfl⟩ := same
    exact ⟨name,fs,hit,tableOfLookup clear hit,zipChildren ok⟩
  · contradiction

private theorem namedChildren (ok : xs.findSome? (fun (x,v) =>
    match fs.find? (·.name == x.text) with
    | none => some x.span
    | some f => BodyLimits.replayPattern c n f.ty (shorthand x v)) = none) :
    Children c n (namedSites fs xs) := by
  intro q u mem
  obtain ⟨⟨x,v⟩,src,found⟩ := List.mem_filterMap.mp mem
  have child := List.findSome?_eq_none_iff.mp ok _ src
  cases field : fs.find? (·.name == x.text) with
  | none => simp [field] at child
  | some f =>
    simp [field] at found
    obtain ⟨rfl,rfl⟩ := found
    simpa [field] using child

theorem named {rest : Bool}
    (ok : BodyLimits.replayPattern c (n+1) t (.mk (.named p xs rest) sp) = none)
    (seen : read c sp = some (t,.ctor t i)) (clear : c.st.opaqueTys = [])
    (variant : (c.structFields t).isOk = false) :
    ∃ name fs, c.lookupCtor t p = some (i,name,fs) ∧ Table c t p i fs ∧
      Children c n (namedSites fs xs) := by
  rw [BodyLimits.replayPattern] at ok
  dsimp only at ok
  split at ok
  · rename_i hit
    rw [hit] at variant
    contradiction
  split at ok
  · contradiction
  rename_i j name fs hit
  split at ok
  · rename_i agree
    have same := (roleAt agree).symm.trans seen
    simp only [Option.some.injEq,Prod.mk.injEq,Check.PatternRole.ctor.injEq] at same
    obtain ⟨_,_,rfl⟩ := same
    exact ⟨name,fs,hit,tableOfLookup clear hit,namedChildren ok⟩
  · contradiction

theorem structureFields {rest : Bool}
    (ok : BodyLimits.replayPattern c (n+1) t (.mk (.named p xs rest) sp) = none)
    (fields : c.structFields t = .ok fs) : Children c n (namedSites fs xs) := by
  rw [BodyLimits.replayPattern] at ok
  dsimp only at ok
  rw [fields] at ok
  exact namedChildren ok

theorem tuple {us : List Check.Ty}
    (ok : BodyLimits.replayPattern c (n+1) (.tuple us) (.mk (.tuple ps) sp) = none) :
    Children c n (ps.zip us) := by
  rw [BodyLimits.replayPattern] at ok
  intro q u mem
  exact List.findSome?_eq_none_iff.mp ok (q,u) mem

theorem alternative {q : Pattern}
    (ok : BodyLimits.replayPattern c (n+1) t (.mk (.or ps) sp) = none)
    (mem : q ∈ ps) : BodyLimits.replayPattern c n t q = none := by
  rw [BodyLimits.replayPattern] at ok
  exact List.findSome?_eq_none_iff.mp ok q mem

variable {b u v z : St} {pat : Check.IPat}

theorem writtenRole {k : PatternKind} {role : Check.PatternRole}
    (run : (Check.patternAt d (.mk k sp) t none).run b = .ok (pat,z))
    (write : z = { v with patternRoles := v.observePattern sp t role })
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (before : Interval c sp (BodyEntry.recordingStart c.st) v)
    (after : Interval c sp z c.st) : read c sp = some (t,role) := by
  have effect := ((BodyHistory.Pass.step d).patternAt _ _ _).run (b := true) run
  have keep := (BodyExpr.Lexical.step d).patternAt _ _ _ b ⟨rfl,rfl⟩ run
  change slot c sp c.st = _
  rw [survives after]
  subst z
  exact first (a := c) (b := v) (effect.record.trans active) (effect.cur.trans unit)
    (keep.owner.trans owner) (vacant before)

theorem resolvedScope (hit : (Check.resolveCtorAt d p (some t)).run b = .ok (some (t,i),u)) :
    Lexical b u := by
  obtain ⟨body,owner⟩ := ((BodyExpr.Lexical.step d).resolveCtorAt _ _).run hit
  have eff := ((BodyHistory.Pass.step d).resolveCtorAt _ _).run (b := true) hit
  exact ⟨owner,eff.cur,eff.record,by rw [body],by rw [body],by rw [body]⟩

/-- State immediately before the enclosing observation, after all
children have been checked in the order of the positional payload. -/
structure PositionalVisit (d : Nat) (b : St) (p : _root_.Surface.Path) (ps : List Pattern)
    (sp : Span) (t : Check.Ty) (i : Nat) (u v z : St) : Prop where
  hit : (Check.resolveCtorAt d p (some t)).run b = .ok (some (t,i),u)
  checks : ∃ pats, (checkList d (ps.zip (((variants u t).getD [])[i]!.fields.map (·.ty)))).run u =
    .ok (pats,v)
  write : z = { v with patternRoles := v.observePattern sp t (.ctor t i) }

theorem positionalVisit
    (run : (Check.patternAt (d+1) (.mk (.positional p ps) sp) t none).run b = .ok (pat,z)) :
    ∃ i u v, PositionalVisit d b p ps sp t i u v z := by
  rw [Check.patternAt.eq_def] at run
  obtain ⟨result,m,resolve,rest⟩ := bindRun run
  obtain _ | ⟨vt,j⟩ := result
  · contradiction
  dsimp only at rest
  split at rest
  · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
  rename_i eq
  have same : vt = t := by
    apply Classical.byContradiction
    intro diff
    exact eq (bne_iff_ne.mpr diff)
  subst vt
  obtain ⟨cs,u,ctors,fields⟩ := bindRun rest
  rw [variantRun] at ctors
  cases ctors
  split at fields
  · contradiction
  obtain ⟨subs,v,checks,last⟩ := bindRun fields
  rw [positionalChecks] at checks
  cases last
  exact ⟨j,m,v,resolve,⟨subs,checks⟩,rfl⟩

/-- Recursive work is required at the checked prefix of each child.
The parent supplies both the successful child check and its replay. -/
def ChildCase (c : Cx) (d n : Nat) (b : St) (q : Pattern) (t : Check.Ty) : Prop :=
  ∀ {pat z}, (Check.patternAt d q t none).run b = .ok (pat,z) →
    BodyLimits.replayPattern c n t q = none → Lookups c d b q t

theorem Children.lookups {qs pats} (replayed : Children c n qs)
    (checks : (checkList d qs).run b = .ok (pats,z))
    (ih : Each d (ChildCase c d n) b qs) : Each d (Lookups c d) b qs := by
  unfold checkList at checks
  induction qs generalizing b pats with
  | nil => exact trivial
  | cons pair qs more =>
    obtain ⟨q,t⟩ := pair
    rw [List.mapM_cons] at checks
    obtain ⟨pat,m,head,rest⟩ := bindRun checks
    obtain ⟨_,_,tail,last⟩ := bindRun rest
    cases last
    rw [Each] at ih ⊢
    refine ⟨ih.1 head (replayed q t (.head _)),?_⟩
    intro _ _ actual
    rw [head] at actual
    cases actual
    exact more (fun _ _ mem => replayed _ _ (.tail _ mem)) tail (ih.2 pat m head)

theorem positionalOfIntervals
    (run : (Check.patternAt (d+1) (.mk (.positional p ps) sp) t none).run b = .ok (pat,z))
    (atSite : PositionalVisit d b p ps sp t i u v z)
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (before : Interval c sp (BodyEntry.recordingStart c.st) v)
    (after : Interval c sp z c.st)
    (ok : BodyLimits.replayPattern c (n+1) t (.mk (.positional p ps) sp) = none)
    (clear : c.st.opaqueTys = [])
    (payload : ∀ name fs, c.lookupCtor t p = some (i,name,fs) →
      fs = ((variants u t).getD [])[i]!.fields)
    (ih : Each d (ChildCase c d n) u (ps.zip (((variants u t).getD [])[i]!.fields.map (·.ty)))) :
    Lookups c (d+1) b (.mk (.positional p ps) sp) t := by
  have seen := writtenRole run atSite.write active unit owner before after
  obtain ⟨name,fs,found,table,replayed⟩ := positional ok seen clear
  rw [payload _ _ found] at table replayed
  obtain ⟨_,checks⟩ := atSite.checks
  rw [Lookups]
  intro j m cs a actual rows
  rw [atSite.hit] at actual
  cases actual
  rw [variantRun] at rows
  cases rows
  exact ⟨resolvedScope atSite.hit,table,replayed.lookups checks ih⟩

theorem tupleLookups {us : List Check.Ty}
    (run : (Check.patternAt (d+1) (.mk (.tuple ps) sp) (.tuple us) none).run b = .ok (pat,z))
    (ok : BodyLimits.replayPattern c (n+1) (.tuple us) (.mk (.tuple ps) sp) = none)
    (ih : Each d (ChildCase c d n) b (ps.zip us)) :
    Lookups c (d+1) b (.mk (.tuple ps) sp) (.tuple us) := by
  rw [Check.patternAt.eq_def] at run
  simp only [Check.tupleTys?] at run
  split at run
  · contradiction
  obtain ⟨subs,m,checks,_⟩ := bindRun run
  rw [Lookups]
  intro ts eq
  cases eq
  exact (tuple ok).lookups (pats := subs) checks ih

/-- Drop the checker's slot array only after the successful loop has
validated each name and rejected duplicate indices. The remaining
checks give exactly the same state transitions, in source order. -/
theorem namedChecks {k : Check.Ctor} {acc last : Slots}
    (checks : (forIn xs acc (visitNamed d k)).run b = .ok (last,z)) :
    (namedSites k.fields xs).map Prod.fst = xs.map (fun row => shorthand row.1 row.2) ∧
    ∃ pats, (checkList d (namedSites k.fields xs)).run b = .ok (pats,z) := by
  induction xs generalizing b acc with
  | nil => cases checks; exact ⟨rfl,[],rfl⟩
  | cons pair xs more =>
    obtain ⟨f,q⟩ := pair
    rw [List.forIn_cons] at checks
    obtain ⟨step,u,head,tail⟩ := bindRun checks
    unfold visitNamed at head
    dsimp only at head
    split at head
    · rename_i j index
      obtain ⟨field,_,direct,_,read,_⟩ := fieldFound index
      split at head
      · contradiction
      simp only [read] at head
      have lifted : (do
          let sp ← Check.patternAt d (shorthand f q) field.ty none
          pure (ForInStep.yield (acc.set! j (some sp)))).run b = .ok (step,u) := by
        cases q <;> exact head
      obtain ⟨pat,m,checked,done⟩ := bindRun lifted
      cases done
      obtain ⟨order,pats,rest⟩ := more tail
      have names : namedSites k.fields ((f,q)::xs) =
          (shorthand f q,field.ty) :: namedSites k.fields xs := by simp [namedSites,direct]
      rw [names]
      refine ⟨?_,pat :: pats,?_⟩
      · rw [List.map_cons,List.map_cons,order]
      unfold checkList at rest ⊢
      rw [List.mapM_cons,StateT.run_bind,checked,BodyHistory.okBind,
        StateT.run_bind,rest,BodyHistory.okBind]
      rfl
    · contradiction

structure NamedVisit (d : Nat) (b : St) (p : _root_.Surface.Path) (xs : Named)
    (sp : Span) (t : Check.Ty) (i : Nat) (u v z : St) : Prop where
  hit : (Check.resolveCtorAt d p (some t)).run b = .ok (some (t,i),u)
  order : (namedSites ((variants u t).getD [])[i]!.fields xs).map Prod.fst =
    xs.map (fun row => shorthand row.1 row.2)
  checks : ∃ pats, (checkList d (namedSites ((variants u t).getD [])[i]!.fields xs)).run u =
    .ok (pats,v)
  write : z = { v with patternRoles := v.observePattern sp t (.ctor t i) }

variable {rest : Bool}

theorem namedVisit
    (run : (Check.patternAt (d+1) (.mk (.named p xs rest) sp) t none).run b = .ok (pat,z))
    (miss : (Check.structFields t).run b = .ok (none,b)) :
    ∃ i u v, NamedVisit d b p xs sp t i u v z := by
  rw [Check.patternAt.eq_def,StateT.run_bind,miss,BodyHistory.okBind] at run
  obtain ⟨result,m,resolve,flow⟩ := bindRun run
  obtain _ | ⟨vt,j⟩ := result
  · contradiction
  dsimp only at flow
  split at flow
  · obtain ⟨_,_,_,bad⟩ := bindRun flow; contradiction
  rename_i eq
  have same : vt = t := by
    apply Classical.byContradiction
    intro diff
    exact eq (bne_iff_ne.mpr diff)
  subst vt
  obtain ⟨cs,u,ctors,fields⟩ := bindRun flow
  rw [variantRun] at ctors
  cases ctors
  obtain ⟨last,v,checks,done⟩ := bindRun fields
  let k := ((variants m t).getD [])[j]!
  obtain ⟨order,children⟩ := namedChecks (k := k) (xs := xs) (last := last)
    (acc := k.fields.toArray.map fun _ => none) checks
  refine ⟨j,m,v,resolve,order,children,?_⟩
  repeat' first | split at done | contradiction | (cases done; rfl)

theorem namedOfIntervals
    (run : (Check.patternAt (d+1) (.mk (.named p xs rest) sp) t none).run b = .ok (pat,z))
    (miss : (Check.structFields t).run b = .ok (none,b))
    (atSite : NamedVisit d b p xs sp t i u v z)
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (before : Interval c sp (BodyEntry.recordingStart c.st) v)
    (after : Interval c sp z c.st)
    (ok : BodyLimits.replayPattern c (n+1) t (.mk (.named p xs rest) sp) = none)
    (clear : c.st.opaqueTys = []) (variant : (c.structFields t).isOk = false)
    (payload : ∀ name fs, c.lookupCtor t p = some (i,name,fs) →
      fs = ((variants u t).getD [])[i]!.fields)
    (ih : Each d (ChildCase c d n) u (namedSites ((variants u t).getD [])[i]!.fields xs)) :
    Lookups c (d+1) b (.mk (.named p xs rest) sp) t := by
  have seen := writtenRole run atSite.write active unit owner before after
  obtain ⟨name,fs,found,table,replayed⟩ := named ok seen clear variant
  rw [payload _ _ found] at table replayed
  obtain ⟨_,checks⟩ := atSite.checks
  rw [Lookups]
  refine ⟨miss,?_⟩
  intro j m cs a actual rows
  rw [atSite.hit] at actual
  cases actual
  rw [variantRun] at rows
  cases rows
  exact ⟨resolvedScope atSite.hit,table,replayed.lookups checks ih⟩

/-- Move the suffix boundary back across the enclosing constructor's
own write. Sibling visits have already finished at this point. -/
theorem throughParent {child : Span} {a : St} {role : Check.PatternRole}
    (write : z = { v with patternRoles := v.observePattern sp t role })
    (apart : sp ≠ child) (siblings : Interval c child a v)
    (later : Interval c child z c.st) : Interval c child a c.st := by
  refine .seq siblings (.seq ?_ later)
  subst z
  let record : Check.M Unit := modify fun s =>
    { s with patternRoles := s.observePattern sp t role }
  have step : record.run v = .ok ((),{ v with patternRoles := v.observePattern sp t role }) := rfl
  refine .checked step ?_
  intro x m h
  cases h
  exact .inr ⟨sp,t,role,Safe.apart (.inr apart),rfl⟩

/-- A nested short binder can be discharged with the suffix split
at the end of its sibling list. This works for both payload orders. -/
theorem payloadBinding {child : Span} {a : St} {role : Check.PatternRole} {ty : Check.Ty}
    (write : z = { v with patternRoles := v.observePattern sp t role })
    (apart : sp ≠ child) (short : p.segments.length ≤ 1)
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (before : Interval c child (BodyEntry.recordingStart c.st) b)
    (run : (Check.patternAt (d+2) (.mk (.path p) child) ty none).run b = .ok (.bind,a))
    (siblings : Interval c child a v) (later : Interval c child z c.st)
    (ok : BodyLimits.replayPattern c (n+1) ty (.mk (.path p) child) = none) :
    Lookups c (d+2) b (.mk (.path p) child) ty :=
  bindingOfIntervals short run active unit owner before (throughParent write apart siblings later) ok

/-- A qualified path may run the resolver before recording its role.
Use the prefix up to that actual result. A failed short probe instead
binds at the original state. -/
theorem pathOfIntervals
    (run : (Check.patternAt (d+2) (.mk (.path p) sp) t none).run b = .ok (pat,z))
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (before : ∀ result m, (bare (d+1) p t).run b = .ok (result,m) →
      Interval c sp (BodyEntry.recordingStart c.st) m)
    (after : Interval c sp z c.st)
    (ok : BodyLimits.replayPattern c (n+1) t (.mk (.path p) sp) = none)
    (clear : c.st.opaqueTys = [])
    (payload : ∀ i m, (Check.resolveCtorAt (d+1) p (some t)).run b = .ok (some (t,i),m) →
      ∀ name fs, c.lookupCtor t p = some (i,name,fs) →
        fs = ((variants m t).getD [])[i]!.fields) :
    Lookups c (d+2) b (.mk (.path p) sp) t := by
  have check := run
  rw [Check.patternAt.eq_def] at check
  obtain ⟨_,_,read,flow⟩ := bindRun check
  dsimp only at flow
  rw [probeThen] at flow
  obtain ⟨opt,m,probe,rest⟩ := bindRun flow
  have query : (bare (d+1) p t).run b = .ok (opt,m) := by
    rw [bare,StateT.run_bind,read]
    exact probe
  clear check flow
  cases opt with
  | none =>
    obtain ⟨_,_,get,rest⟩ := bindRun rest
    cases get
    split at rest
    · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
    rename_i bound
    have short : p.segments.length ≤ 1 := by
      apply Classical.byContradiction
      intro high
      have gt : p.segments.length > 1 := by omega
      simp [gt] at bound
    cases rest
    obtain ⟨role,hit,_,eq⟩ := shortWrite short run
    cases role <;> try contradiction
    exact bindingOfIntervals short run active unit owner (before _ _ hit) after ok
  | some pair =>
    obtain ⟨ty,i⟩ := pair
    obtain ⟨_,_,table,last⟩ := bindRun rest
    rw [variantRun] at table
    cases table
    split at last
    · obtain ⟨_,_,_,bad⟩ := bindRun last; contradiction
    rename_i good
    have eq : ty = t := Classical.byContradiction fun diff =>
      good (Bool.or_eq_true_iff.mpr (.inr (bne_iff_ne.mpr diff)))
    subst ty
    split at last <;> try contradiction
    cases last
    have write := writtenRole (v := m) (role := .ctor t i) run rfl active unit owner
      (before _ _ query) after
    obtain ⟨_,_,found,fields⟩ := constructor ok write clear
    have hit : (Check.resolveCtorAt (d+1) p (some t)).run b = .ok (some (t,i),m) := by
      cases decl : variants b t with
      | some => exact bareHit decl query
      | none =>
        rw [bare,StateT.run_bind,variantRun,decl,BodyHistory.okBind] at query
        cases query
    rw [payload _ _ hit _ _ found] at fields
    rw [Lookups]
    constructor
    · intro _ _ miss; rw [query] at miss; cases miss
    intro _ _ _ _ actual rows
    rw [query] at actual
    cases actual
    rw [variantRun] at rows
    cases rows
    exact ⟨resolvedScope hit,fields⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
