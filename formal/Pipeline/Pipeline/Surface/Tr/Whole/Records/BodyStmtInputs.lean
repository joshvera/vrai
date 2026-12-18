import Pipeline.Surface.Tr.Whole.Records.BodyStmtDrawSlots
import Pipeline.Surface.Tr.Whole.Records.BodyExprRestores
import Pipeline.Surface.Tr.Whole.Records.BodyExprPairs

/-! F0019, #440. Recover the environment, type and fuel for each
expression visited by a choice. A maps call has two such visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open BodyLimits (Scanned PicksScan RequestRoots)
open Front (lay layDepth)

variable {st b z u : St} {rs : RequestRoots st} {Γ : TyEnv} {c : Cx}
  {w : Option Check.Ty} {t : Check.Ty} {v : V} {ann : Ann} {d n : Nat}
  {e keys vals tail : SExpr} {xs : List SStmt} {x one : Ident} {path pat pos fn sp s : Span}

theorem Frame.restore (frame : Frame b Γ c) (keep : BodyExpr.Preserves b z) : Frame z Γ c := by
  obtain ⟨body,unit,owner,flag,_⟩ := keep
  refine ⟨unit.trans frame.unit,owner.trans frame.owner,frame.active,flag.trans frame.recording,?_,?_⟩
  · rw [body]; exact frame.scope.receiver
  · rw [body]; exact frame.scope.visible

theorem annotationPreserves (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,z)) :
    BodyExpr.Preserves b z := by
  have eff := annotationEffect read
  refine ⟨?_,eff.cur,annotationOwner read,eff.record,eff.staticOnly⟩
  cases ann with
  | none => cases read; rfl
  | some te =>
    rw [Option.mapM_some,← bind_pure_comp] at read
    obtain ⟨_,_,run,last⟩ := bindRun read
    cases last
    exact (((BodyExpr.Lexical.step d).tyAt te).run run).1

theorem BeforeRhs.preserves {step p} (start : BeforeRhs (p := p) step d b ann e w z) :
    BodyExpr.Preserves b z := by
  cases step with
  | false => exact annotationPreserves start
  | true =>
    have eff := start.effect
    have own := start.owner
    obtain ⟨_,_,ann,probe⟩ := start
    exact ⟨(BodyExpr.probePreserves probe).1.trans (annotationPreserves ann).1,
      eff.cur,own,eff.record,eff.staticOnly⟩

theorem scannedSite {depth : Nat} (seen : Scanned (depth+1) (scanCx c) n (.value e)) :
    BodyLimits.site (scanCx c) e.sp = .ok () := by
  have scan : ∃ a : BodyLimits.ScanCx, a.toCx = scanCx c ∧
      BodyLimits.Failure.visit (depth+1) a n (.value e) = .ok () := by
    unfold Scanned at seen
    exact ⟨_,rfl,seen⟩
  obtain ⟨a,eq,ok⟩ := scan
  rw [← eq]
  exact (BodyLimits.Failure.valueSite (d := depth) ok).1

theorem checkedLayout (run : (Check.exprAt d e w).run b = .ok (v,u))
    (flag : b.record = true) (slot : TypeWrite.Survives c u e.sp)
    (site : BodyLimits.site (scanCx c) e.sp = .ok ()) :
    ∃ τ, lay c.st layDepth v.ty = some τ := by
  obtain ⟨raw,read,comp,_⟩ := TypeWrite.agreement run flag slot
  rw [← BodyExpr.compatibleLayout comp]
  have hit : (scanCx c).tyAtRec (scanCx c).unit e.sp = some raw := read
  exact BodyExpr.siteLayout (c := scanCx c) site hit

namespace Picks

structure Operand (c : Cx) (Γ : TyEnv) (d : Nat) (b : St) (e : SExpr)
    (w : Option Check.Ty) (v : V) (u : St) (n : Nat) (τ : Ty) : Prop where
  frame : Frame b Γ c
  run : (Check.exprAt d e w).run b = .ok (v,u)
  slot : TypeWrite.Survives c u e.sp
  scan : Scanned 1000 (scanCx c) n (.value e)
  layout : lay c.st layDepth v.ty = some (.set τ)

theorem operand (frame : Frame b Γ c) (run : (Check.exprAt d e w).run b = .ok (v,u))
    (set : v.ty = .set t) (slot : TypeWrite.Survives c u e.sp)
    (scan : Scanned 1000 (scanCx c) n (.value e)) :
    ∃ τ, lay c.st layDepth t = some τ ∧ Operand c Γ d b e w v u n τ := by
  obtain ⟨σ,layout⟩ := checkedLayout run frame.recording slot (scannedSite scan)
  obtain ⟨τ,rfl,elem⟩ := setLayout (set ▸ layout : lay c.st layDepth (.set t) = some σ)
  exact ⟨τ,elem,frame,run,slot,scan,layout⟩

theorem checkedMaps (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ (.mk (.path ⟨[x],path⟩) pat) ann
      (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none e]) sp) s :: xs) tail n Γ c)
    (name : one.text = "one_of") (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,z))
    (expr : (Check.exprAt d e (w.map Check.Ty.set)).run z = .ok (v,u)) (set : v.ty = .set t)
    (shape : Maps e keys vals) (seen : PicksScan (scanCx c) n keys vals) :
    ∃ i p m q a κ υ, d = i+4 ∧ lay st layDepth t = some (.map κ υ) ∧
      Operand c Γ i z keys none p m (n-1) κ ∧ Operand c Γ i m vals none q a (n-1) υ := by
  obtain ⟨i,p,m,q,a,k,r,depth,left,right,hk,hv,comp,_,trace⟩ := inputs shape expr set
  obtain ⟨l,r⟩ := BodyHistory.Slots.Domain.operands shape left right trace
  have frame := here.frame.restore (annotationPreserves read)
  obtain ⟨ks,vs⟩ := scans seen
  obtain ⟨κ,_,key⟩ := operand frame left hk (l.survives selected here name read expr) ks
  obtain ⟨υ,_,val⟩ := operand (frame.restore (BodyExpr.exprPreserves left)) right hv
    (r.survives selected here name read expr) vs
  refine ⟨i,p,m,q,a,κ,υ,depth,?_,key,val⟩
  rw [← here.finalState]
  exact mapLayout comp (hk ▸ key.layout) (hv ▸ val.layout)

/-- Split at exactly the shape chosen by the scanner. In the map case
there is no scan premise for the enclosing call. -/
theorem checkedDraw (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ (.mk (.path ⟨[x],path⟩) pat) ann
      (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none e]) sp) s :: xs) tail n Γ c)
    (name : one.text = "one_of") (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,z))
    (expr : (Check.exprAt d e (w.map Check.Ty.set)).run z = .ok (v,u)) (set : v.ty = .set t) :
    Frame u Γ c ∧ ∃ σ, lay st layDepth t = some σ ∧
      ((¬ ∃ keys vals, Maps e keys vals) ∧ Operand c Γ d z e (w.map Check.Ty.set) v u n σ ∨
       ∃ keys vals i p m q a κ υ, Maps e keys vals ∧ PicksScan (scanCx c) n keys vals ∧
         d = i+4 ∧ σ = .map κ υ ∧ Operand c Γ i z keys none p m (n-1) κ ∧
         Operand c Γ i m vals none q a (n-1) υ) := by
  have frame := here.frame.restore (annotationPreserves read)
  refine ⟨frame.restore (BodyExpr.exprPreserves expr),?_⟩
  have key : Check.pathText ⟨[one],pos⟩ = "one_of" := by simp [Check.pathText,name]
  rcases (here.path.scanned selected here.scan).draw key with ⟨plain,scan⟩ | ⟨keys,vals,pair,seen⟩
  · have slot := (BodyHistory.Slots.Domain.root expr).survives selected here name read expr
    obtain ⟨σ,layout,input⟩ := operand frame expr set slot scan
    rw [here.finalState] at layout
    exact ⟨σ,layout,.inl ⟨plain,input⟩⟩
  · obtain ⟨i,p,m,q,a,κ,υ,depth,layout,left,right⟩ :=
      checkedMaps selected here name read expr set pair seen
    exact ⟨_,layout,.inr ⟨keys,vals,i,p,m,q,a,κ,υ,pair,seen,depth,rfl,left,right⟩⟩

theorem scannedCount {count : Nat} (seen : PicksScan c n keys vals)
    (closed : BodyLimits.enumeration c keys = .ok (.closed count)) :
    count < n-1 ∧ (0 < count → BodyLimits.AtTypeScan 1000 c (n-1-count) vals) := by
  unfold PicksScan at seen
  obtain ⟨_,_,rest⟩ := BodyLimits.splitRun seen
  obtain ⟨_,_,last⟩ := BodyLimits.splitRun rest
  split at last
  · contradiction
  · rename_i msg eq
    exact nomatch closed.symm.trans eq
  rename_i size eq
  cases Except.ok.inj (closed.symm.trans eq)
  obtain ⟨_,budget,expected⟩ := BodyLimits.splitRun last
  constructor
  · apply Nat.lt_of_not_ge
    intro bad
    rw [Nat.sub_eq_zero_of_le bad] at budget
    contradiction
  · intro pos
    simpa only [pos,↓reduceIte] using! expected

/-- Each recursive pick extends the environment by a fresh variable.
The final scan is sufficient for all the earlier reads. -/
theorem repeated {Φ : FnTyEnv} {τ : Ty} {is : List Nat}
    (fresh : ∀ i, pick c i ∉ c.live) (enough : is.length < n)
    (term : ∀ Δ, Preserves c Γ Δ → ∀ j, n-is.length ≤ j →
      ∃ t, trAt j Φ Δ c (.set τ) vals = .ok t) :
    Values Φ Γ c n τ vals is := by
  induction is generalizing n Γ with
  | nil => trivial
  | cons i is ih =>
    simp only [List.length_cons] at enough term
    refine ⟨term Γ (fun _ _ => rfl) _ (by omega),ih (by omega) ?_⟩
    intro Δ ext j le
    apply term Δ _ j (by omega)
    intro y mem
    exact (ext y mem).trans (preserved (Γ := Γ) (v := τ) (is := [i]) fresh y mem)

end Picks
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
