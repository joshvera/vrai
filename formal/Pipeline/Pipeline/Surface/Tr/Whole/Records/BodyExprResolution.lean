import Pipeline.Surface.Tr.Whole.Records.BodyExprCoverage
import Pipeline.Surface.Tr.Whole.Records.BodyGenericCall
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueTables

/-! F0019, #440. Preserve the resolution written at the path span.
The ordinary table replaces a previous entry. A specialized check keeps
the first one. Both must agree with the selected, conflict-free read. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V Res)
open BodyHistory.Pass
variable {st b a z : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {sp : Span} {r : Res}

/-- A clean final instance read also excludes an earlier clash. If a
specialized write were missing at the end, the missing entry itself
would be uncontested and the write would have to be present. -/
theorem ResolutionAt.ofWrite
    (write : ResFrame.Wrote a z (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,sp.lo,sp.hi) r)
    (later : ResFrame z c.st)
    (free : (z.inMono || z.synthetic) = false →
      c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) = none)
    (clean : ScanTrace.CleanName c sp) : ResolutionAt c sp z := by
  unfold ScanTrace.CleanName at clean
  rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?] at clean
  unfold ResolutionAt Cx.resAtRec
  split
  · rename_i mono
    rw [ite_eq_left mono] at write
    have hit := write.later later
    cases read : c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) with
    | none => exact nomatch read.symm.trans (hit.2 (.inr read))
    | some x =>
      rw [read] at clean
      have ok : Uncontested c.st (some c.key) (c.unit,sp.lo,sp.hi) := .inl clean
      have earlier := (later _ _ ok).1
      have prior := write.2 earlier
      exact ⟨earlier.resolve_right (by simp [prior]),
        prior.trans ((hit.2 ok).symm.trans read)⟩
  · rename_i plain
    rw [ite_eq_right plain] at write
    have empty := free (Bool.eq_false_iff.mpr plain)
    rw [empty] at clean ⊢
    have ok : Uncontested c.st none (c.unit,sp.lo,sp.hi) := .inl clean
    exact (write.2 (later _ _ ok).1).trans ((write.later later).2 ok).symm

open BodyLayout.PathVisit
variable {p : _root_.Surface.Path} {kind : ExprKind} {d n : Nat}
  {w : Option Check.Ty} {v : V} {e : SExpr}

/-- Constants can continue through a declaration check after noteRes.
Use the resolution frame of that tail as part of the path write. -/
theorem PathForm.bodyWrites (form : PathForm p kind) :
    Writes p.span (Check.exprBodyAt d (.mk kind sp) w) := by
  cases d with
  | zero => rw [Check.exprBodyAt]; intro b v z run; contradiction
  | succ d =>
    cases form with
    | member => exact genericWrites
    | simple =>
      rw [Check.exprBodyAt.eq_def]
      dsimp only [Expr.k]
      cases d with
      | zero => rw [Check.pathExprAt]; intro b v z run; contradiction
      | succ d => exact plainWrites

theorem VisitPath.pathWrite (path : ValuePath rs c (d+2) b (.mk kind sp) w n)
    (selected : BodyLimits.roots st = .ok rs) (form : PathForm p kind)
    (body : (Check.exprBodyAt d (.mk kind sp) w).run b = .ok (v,z)) :
    ∃ a r, ResFrame.Wrote a z (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,p.span.lo,p.span.hi) r := by
  obtain ⟨a,r,u,pre,_,_,note,post,mode⟩ := form.bodyWrites body
  have owner := ((Lexical.step d).exprBodyAt _ _).run body
  have same := Prod.mk.inj mode
  have active := pre.record.trans (path.facts selected).recording.1
  have unit := pre.cur.trans (path.facts selected).caller
  have key := same.1.symm.trans (owner.2.trans path.owner)
  refine ⟨a,r,?_⟩
  rw [same.2,← unit]
  split
  · exact (ResFrame.specialized note active (by assumption) key).later post.during.resolutions
  · exact (ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later
      post.during.resolutions

/-- Ordinary writes need the absence of an instance entry at the
same name. The committed visit excludes all such entries for this
owner, even when the path and expression have different spans. -/
theorem Anchored.noShadow (site : Anchored rs c (d+2) b e w)
    (path : ValuePath rs c (d+2) b e w n)
    (selected : BodyLimits.roots st = .ok rs)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,z))
    (plain : (z.inMono || z.synthetic) = false) :
    ∀ loc, c.st.monoRes.get? (c.key,loc) = none := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  obtain ⟨full,⟨y,out,run⟩,_,_,_,_,root,lift⟩ := site
  have value : BodyLayout.ValueRun d b e w out := by
    cases full
    · exact ⟨_,.inr run⟩
    · exact ⟨_,.inl run⟩
  have nested : During b e
      (if full then Check.exprAt (d+2) e w else Check.exprInnerAt (d+2-1) e w) e out := by
    cases full
    · exact InnerNested.here run
    · exact Nested.here run
  obtain ⟨state,_,q,_,saved⟩ := root.committed h selected (lift nested)
  have mode := Prod.mk.inj (value.afterBody body).2
  have same := ((Lexical.step d).exprBodyAt _ _).run body
  have key : c.key = q.key := Option.some.inj
    ((mode.1.trans (same.2.trans path.owner)).symm.trans saved.owner)
  rw [state,key]
  exact saved.noShadow (mode.2.trans plain)

theorem VisitPath.resolution (path : ValuePath rs c (d+2) b (.mk kind sp) w n)
    (selected : BodyLimits.roots st = .ok rs) (scan : ScanTrace rs c)
    (form : PathForm p kind)
    (body : (Check.exprBodyAt d (.mk kind sp) w).run b = .ok (v,z))
    (later : ResFrame z c.st) : ResolutionAt c p.span z := by
  obtain ⟨_,_,write⟩ := path.pathWrite selected form body
  exact .ofWrite write later (fun plain => path.anchored.noShadow path selected body plain _)
    (scan.pathClean form path)


open BodyHistory
open BodyStmt (Suffixes)
variable {g : Graph} {model : String}

/-- Boundary positions retain a statement path even when no target
environment has been constructed yet. Cut the recorded interval at
that path using the same committed root as the records family. -/
theorem boundarySuffix {act ss tail Γ}
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail act d b ss n Γ c) :
    ∃ z out, Suffixes d (if act then rs.state else .bool) tail z act out b ss ∧
      Pass.During z st := by
  induction path with
  | root entry body =>
    obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,q,atQ,_,item,_,same,_,_,entered⟩ :=
      BodyRecords.committedVisit checked selected entry hit
    rw [← item] at body
    have signature : q.sig.action = act ∧
        q.sig.result = (if act then rs.state else .bool) := by
      rw [same]
      have req := entry.requested
      cases act with
      | true =>
        rcases req with ⟨_,init,_⟩ | ⟨_,next,_⟩
        · rw [init] at hit; cases hit; exact ⟨rfl,rfl⟩
        · rw [next] at hit; cases hit; exact ⟨rfl,rfl⟩
      | false =>
        obtain ⟨⟨_,test,_,rfl⟩,_⟩ := req
        have call := test.property
        unfold BodyLimits.BooleanAt at call
        rw [call] at hit
        cases hit
        exact ⟨rfl,rfl⟩
    rw [← signature.2,← signature.1]
    apply BodyRecords.rootEnd atQ body entered
    rw [signature.1,signature.2]
    cases act <;> simp
  | suffix _ head _ ih =>
    obtain ⟨_,_,trace,post⟩ := ih
    cases trace with
    | cons first _ rest =>
      rw [head] at first
      cases first
      exact ⟨_,_,rest,post⟩

private theorem intervalOf {α : Type} {f : Check.M α} {x : α}
    (run : f.run b = .ok (x,z)) (safe : Pass.Safe f) : Pass.During b z :=
  (safe.progress (b := true) run).during

private theorem suffixAfter {ret tail act out ss}
    (trace : Suffixes d ret tail z act out b ss) : Pass.During b z := by
  induction trace with
  | value run => exact intervalOf run ((Pass.step d).exprAt _ _)
  | action run => exact intervalOf run ((Pass.step d).stepAt _ _)
  | @cons step _ _ _ stmt _ head _ _ ih =>
    apply Pass.During.trans _ ih
    refine intervalOf head ?_
    have _ih := Pass.step d
    split
    · exact _ih.stepStmtAt _
    cases stmt <;> unfold BodyStmt.binding <;> checker_effect

def Followed (st : St) (d : Nat) (b : St) (e : SExpr) (w : Option Check.Ty) : Prop :=
  ∃ v z, (Check.exprAt d e w).run b = .ok (v,z) ∧ Pass.During z st

theorem Boundary.followed (root : Boundary rs c d b e w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) : Followed st d b e w := by
  cases root with
  | predicate path =>
    obtain ⟨_,_,trace,post⟩ := boundarySuffix checked selected path
    cases trace with
    | value run => exact ⟨_,_,run,post⟩
  | binding path =>
    obtain ⟨_,_,trace,post⟩ := boundarySuffix checked selected path
    cases trace with
    | cons _ head rest =>
      cases head with
      | value ann run pat _ _ =>
        cases ann
        exact ⟨_,_,run,(intervalOf pat ((Pass.step d).letPatternAt _ _ _)).trans
          ((suffixAfter rest).trans post)⟩
  | matching path =>
    obtain ⟨_,_,trace,post⟩ := boundarySuffix checked selected path
    cases trace with
    | cons _ head rest =>
      cases head with
      | matching run pat miss =>
        exact ⟨_,_,run,(intervalOf pat ((Pass.step d).patternAt _ _ _)).trans
          ((intervalOf miss (Pass.Safe.missing _ _)).trans ((suffixAfter rest).trans post))⟩
  | action site =>
    cases site with
    | guard path =>
      obtain ⟨_,_,trace,post⟩ := boundarySuffix checked selected path
      cases trace with
      | cons _ head rest =>
        cases head with
        | guard run => exact ⟨_,_,run,(suffixAfter rest).trans post⟩
    | returned path ordinary miss =>
      obtain ⟨_,_,trace,post⟩ := boundarySuffix checked selected path
      cases trace with
      | action run =>
        obtain ⟨_,expr⟩ := returnedValue ordinary miss run
        exact ⟨_,_,expr,post⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
