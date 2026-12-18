import Pipeline.Surface.Tr.Whole.Records.BodyStmtArmReplay
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatProbe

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
    z = BodyBindings.push { b with patternRoles := b.observePattern sp t .binding }
      ⟨.source x.text,t,.none⟩ := by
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

/-- FieldWrites describes lexical pushes only. Replay those pushes
with a common role table at both ends. The actual checker runs below
retain every intermediate observation. -/
abbrev withRoles (snapshot s : St) : St := { s with patternRoles := snapshot.patternRoles }

variable {snapshot : St}

/-- Positional and named probes both consume a wildcard or one
singleton binding at the field index recovered from the checker. -/
theorem fieldStep {p : _root_.Surface.Pattern} {fs : List Check.Field} {f : Check.Field}
    {i : Nat} {pat m value} {values : List (Option (Nat × String))}
    (unit : c.unit < c.st.units.size) (index : fs[i]? = some f)
    (sites : Prefixes c (d+2) b p f.ty)
    (head : (Check.patternAt (d+2) p f.ty none).run b = .ok (pat,m))
    (out : Probe.positional ((p,c.patternField f),i) = .ok value)
    (after : BodyExpr.FieldWrites fs (values.filterMap id) (withRoles snapshot m) (withRoles snapshot z)) :
    BodyExpr.FieldWrites fs ((value :: values).filterMap id)
      (withRoles snapshot b) (withRoles snapshot z) := by
  obtain ⟨kind,sp⟩ := p
  cases kind <;> try contradiction
  case wild =>
    cases out
    rw [Check.patternAt.eq_def] at head
    cases head
    exact after
  case path path =>
    obtain ⟨_|⟨x,_|xs⟩,pos⟩ := path <;> try contradiction
    cases hit : c.lookupCtor f.ty ⟨[x],x.span⟩ with
    | some =>
      simp [Probe.positional,Probe.bindField,Cx.patternField,hit] at out
      cases out
    | none =>
      have eq := fieldBinding head sites unit hit
      subst m
      simp [Probe.positional,Probe.bindField,Cx.patternField,hit] at out
      cases out
      exact .cons index after

/-- Follow the checker in source order while counting every payload
position, including wildcard fields which emit no binding. -/
theorem positionalWrites {all fs : List Check.Field} {ps : List _root_.Surface.Pattern}
    {i : Nat} {subs bs}
    (unit : c.unit < c.st.units.size)
    (cursor : ∀ j f, fs[j]? = some f → all[i+j]? = some f)
    (sites : Each (d+2) (Prefixes c (d+2)) b (ps.zip (fs.map (·.ty))))
    (checks : (checkList (d+2) (ps.zip (fs.map (·.ty)))).run b = .ok (subs,z))
    (picked : ((ps.zip (fs.map c.patternField)).zipIdx i).mapM Probe.positional = .ok bs) :
    BodyExpr.FieldWrites all (bs.filterMap id) (withRoles snapshot b) (withRoles snapshot z) := by
  unfold checkList at checks
  induction ps generalizing fs i b subs bs with
  | nil =>
    cases checks
    cases picked
    exact .nil
  | cons p ps ih =>
    cases fs with
    | nil =>
      simp only [List.map_nil,List.zip_nil_right] at checks picked
      cases checks
      cases picked
      exact .nil
    | cons f fs =>
      simp only [List.map_cons,List.zip_cons_cons,List.zipIdx_cons,List.mapM_cons] at checks picked
      rw [List.map_cons,List.zip_cons_cons,Each] at sites
      obtain ⟨pat,m,head,rest⟩ := bindRun checks
      obtain ⟨_,_,tail,last⟩ := bindRun rest
      cases last
      have more := sites.2 pat m head
      have next : ∀ j g, fs[j]? = some g → all[i+1+j]? = some g := by
        intro j g atIndex
        rw [show i+1+j = i+(j+1) by omega]
        exact cursor (j+1) g atIndex
      cases out : Probe.positional ((p,c.patternField f),i) with
      | error => rw [out] at picked; contradiction
      | ok value =>
        rw [out] at picked
        cases others : ((ps.zip (fs.map c.patternField)).zipIdx (i+1)).mapM Probe.positional with
        | error => rw [others] at picked; contradiction
        | ok values =>
          rw [others] at picked
          cases picked
          have after := ih next more tail others
          exact fieldStep unit (cursor 0 f rfl) sites.1 head out after

theorem positionalAt {fs : List Check.Field} {ps : List _root_.Surface.Pattern}
    {path sp name n subs binds} (unit : c.unit < c.st.units.size)
    (sites : Each (d+2) (Prefixes c (d+2)) b (ps.zip (fs.map (·.ty))))
    (checks : ((ps.zip fs).mapM fun (p,f) => Check.patternAt (d+2) p (Check.Field.ty f) none).run b =
      .ok (subs,z))
    (pick : patBinds name (fs.map c.patternField) (n+1) (.mk (.positional path ps) sp) =
      some (.ok binds)) : BodyExpr.FieldWrites fs binds (withRoles snapshot b) (withRoles snapshot z) := by
  rw [positionalChecks] at checks
  rw [patBinds] at pick
  dsimp only at pick
  split at pick
  · contradiction
  by_cases length : ps.length = (fs.map c.patternField).length
  · simp only [length,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at pick
    change some (do
      let bs ← ((ps.zip (fs.map c.patternField)).zipIdx 0).mapM Probe.positional
      pure (bs.filterMap id) : E (List (Nat × String))) = some (.ok binds) at pick
    cases result : ((ps.zip (fs.map c.patternField)).zipIdx 0).mapM Probe.positional with
    | error => rw [result] at pick; cases pick
    | ok bs =>
      rw [result] at pick
      cases pick
      exact positionalWrites unit (fun j f h => by simpa using h) sites checks result
  · simp only [bne_iff_ne.mpr length,↓reduceIte] at pick
    cases pick

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
