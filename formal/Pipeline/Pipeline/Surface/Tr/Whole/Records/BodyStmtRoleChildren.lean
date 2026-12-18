import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleFrame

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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
