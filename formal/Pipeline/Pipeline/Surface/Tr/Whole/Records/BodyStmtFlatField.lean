import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatScope

/-! F0019, #440. The flat constructor translator accepts a singleton
field binder only after ruling out a nested constructor. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory
open Guard

variable {c : Cx} {b z : St} {t : Check.Ty} {d : Nat}

theorem fieldBinding {x : Ident} {pos sp ip}
    (run : (Check.patternAt (d+2) (.mk (.path ⟨[x],pos⟩) sp) t none).run b = .ok (ip,z))
    (sites : Prefixes c (d+2) b (.mk (.path ⟨[x],pos⟩) sp) t)
    (unit : c.unit < c.st.units.size) (miss : c.lookupCtor t ⟨[x],x.span⟩ = none) :
    z = BodyBindings.push b ⟨.source x.text,t,.none⟩ := by
  rw [Prefixes] at sites
  rw [Check.patternAt.eq_def] at run
  obtain ⟨_,_,read,flow⟩ := bindRun run
  dsimp only at flow
  rw [probeThen] at flow
  obtain ⟨opt,m,probe,rest⟩ := bindRun flow
  have resolve : (bare (d+1) ⟨[x],pos⟩ t).run b = .ok (opt,m) := by
    rw [bare,StateT.run_bind,read]
    exact probe
  obtain ⟨same,final⟩ := sites.toShortTables.singleton resolve
  subst m
  clear run read flow probe resolve
  cases opt with
  | none =>
    obtain ⟨_,_,get,rest⟩ := bindRun rest
    cases get
    split at rest
    · obtain ⟨_,_,_,bad⟩ := bindRun rest; contradiction
    cases rest
    simp only [Check.pathText,List.map_cons,List.map_nil,String.intercalate_singleton]
    rfl
  | some pair =>
    obtain ⟨vt,i⟩ := pair
    obtain ⟨_,_,table,after⟩ := bindRun rest
    rw [variantRun] at table
    cases table
    split at after
    · obtain ⟨_,_,_,bad⟩ := bindRun after; contradiction
    rename_i good
    have eq : vt = t := Classical.byContradiction fun diff =>
      good (Bool.or_eq_true_iff.mpr (.inr (bne_iff_ne.mpr diff)))
    subst vt
    cases eq : variants b t with
    | none => simp [eq] at good
    | some cs =>
      cases slot : cs[i]? with
      | none => simp [eq,slot] at good
      | some k =>
        have decl := (replayVariants c t).trans (sites.tags.symm.trans eq)
        have hit := bareHit decl final
        rw [← Check.resolveCtor] at hit
        rw [lookupAgreement _ unit,resolved,decl] at miss
        simp [hit,guard,rows,slot] at miss

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
