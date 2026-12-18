import Pipeline.Surface.Tr.Whole.Records.BodyRecordDecl

/-! F0019, #440. Read the same declaration at the committed literal as
the checker used. A conflicting resolution stops at the site check. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory BodyHistory.Pass PathVisit
open BodyLimits (ScanCx typed resolved fields)
open BodyLimits.Failure (resolutionClash)

namespace RecordVisit
variable {p : _root_.Surface.Path} {s : Span} {ts : List TypeExpr} {rows : List Row}
  {base : Option Expr} {t : Check.Ty} {c : ScanCx}

private theorem noStruct {i fs} (hit : c.literalCtor t (some (.ctor t i)) = some (i,fs)) :
    direct c t = none := by
  cases t <;> try rfl
  case def_ id =>
    simp only [direct]
    cases slot : c.st.types[id]? with
    | none => rfl
    | some item =>
      obtain ⟨n,k⟩ := item
      cases k <;> try rfl
      simp [Cx.literalCtor,Cx.ctorInfo,slot] at hit

theorem committedDeclaration (ok : ValueRecording c (.mk (.struct p ts rows base) s))
    (read : typed c s = some t) :
    ∃ fs, (∀ r ∈ rows, Has fs r) ∧
      (direct c t = some fs ∨ (direct c t = none ∧
        ∀ _ : resolutionClash c p.span = false, ∃ i, c.literalCtor t (resolved c p.span) = some (i,fs))) := by
  obtain ⟨d,b,w,z,run,valid,expect,unit,later,keep⟩ := ok.visit
  obtain ⟨v,a,body,eff⟩ := run.body
  obtain ⟨post,mode⟩ := run.afterBody body
  have saved := keep (u := z) (run.choose_spec.elim (fun h => .here h) (fun h => .intrinsic h))
  obtain ⟨plain,fs,all,source⟩ := declaration ok.registry valid expect body (eff.trans later).toTables
  have ty : typed c s = some v.ty := run.typedBody body plain saved
  have same := Option.some.inj (read.symm.trans ty)
  subst t
  refine ⟨fs,all,?_⟩
  rcases source with directHit | ⟨i,m,note,hit⟩
  · exact .inl directHit
  refine .inr ⟨noStruct hit,?_⟩
  intro clean
  obtain ⟨active,stable,free⟩ := saved
  have eq := Prod.mk.inj (mode.trans (resOwner note))
  have wrote := (Pass.Safe.noteRes _ _).progress (b := true) note
  have on := wrote.record.symm.trans (post.record.symm.trans active)
  have home := wrote.cur.symm.trans ((((Pass.step d).exprBodyAt _ _).progress (b := true) body).cur.trans unit)
  have recorded : resolved c p.span = some (.ctor v.ty i) := by
    refine PathVisit.selected (a := m) ?_
      (atRecordedSite free note on post.during.resolutions eq.2 home) clean
    rw [← home]
    split
    · rename_i special
      have within := eq.1.symm.trans (stable.1 (eq.2.trans special)).1
      exact (ResFrame.specialized note on special within).later (eff.trans later).resolutions
    · exact (ResFrame.ordinary note on (Bool.eq_false_iff.mpr (by assumption))).later (eff.trans later).resolutions
  exact ⟨i,by rwa [recorded]⟩

theorem declaredFields {decl} (ok : ValueRecording c (.mk (.struct p ts rows base) s))
    (read : typed c s = some t) (found : fields c t p = .ok decl) : ∀ r ∈ rows, Has decl r := by
  obtain ⟨fs,all,source⟩ := committedDeclaration ok read
  rw [fieldsRun,PathVisit.resolutionRun] at found
  rcases source with directHit | ⟨variant,ctor⟩
  · rw [directHit] at found
    cases found
    exact all
  simp only [variant] at found
  cases clash : resolutionClash c p.span with
  | true => rw [clash] at found; contradiction
  | false =>
    obtain ⟨_,hit⟩ := ctor clash
    simp only [clash,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind,hit] at found
    cases found
    exact all

theorem noDeclarationGap {kind} (ok : ValueRecording c (.mk kind s)) (why : DeclarationGap c s kind) :
    False := by
  cases why with
  | lookup read miss =>
    cases miss with
    | absent variant clean miss =>
      obtain ⟨_,_,found | ⟨_,ctor⟩⟩ := committedDeclaration ok read
      · rw [variant] at found; contradiction
      obtain ⟨_,hit⟩ := ctor clean
      exact nomatch hit.symm.trans miss
  | field read found mem miss =>
    obtain ⟨_,hit⟩ := declaredFields ok read found _ mem
    exact nomatch hit.symm.trans miss

end RecordVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
