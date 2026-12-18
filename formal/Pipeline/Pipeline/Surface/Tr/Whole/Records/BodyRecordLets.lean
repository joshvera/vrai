import Pipeline.Surface.Tr.Whole.Records.BodyRecords
import Pipeline.Surface.Tr.Whole.Records.BodyStmtChildren

/-! F0019, #440. Predicate let heads. Relate the locals installed by the
actual translation plan to the source and internal writes of letPatternAt. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyStmt (StmtReached LetLookups RhsChildren Simple Ready letEnv Post)

variable {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {st b u m z : St}
  {rs : BodyLimits.RequestRoots st} {p : Pattern} {s : Span} {d k : Nat}
  {ann : Option TypeExpr} {e tail : SExpr} {xs : List SStmt}
  {w : Option Check.Ty} {v : Check.V}

theorem predicatePlan (selected : BodyLimits.roots st = .ok rs)
    (laws : LetLookups rs) (children : RhsChildren rs Φ)
    (site : StmtReached rs false d b (.let_ p ann e s :: xs) tail (k+1) Γ c)
    (annotation : (ann.mapM (Check.tyAt d)).run b = .ok (w,z))
    (expr : (Check.exprAt d e w).run z = .ok (v,u))
    (binding : (Check.letPatternAt d p v.ty v.plain).run u = .ok ((),m)) :
    ∃ σ, BodyStmt.LetChild Φ Γ c (k+1) e w v.ty σ ∧
      ((∃ x path pos, p = .mk (.path ⟨[x],path⟩) pos ∧
          BodyStmt.Frame m (Γ.extend (c.name x.text) σ) (c.bind x.text)) ∨
       ∃ raw r, c.checkTy e.sp = .ok raw ∧ BodyStmt.PatternChild Φ c (k+1) p raw σ r ∧
         Ready r.lets (Γ.extend (c.temp "l") σ) ∧
         Post st m (letEnv r.lets (Γ.extend (c.temp "l") σ)) r.cx ∧
         ∀ name, BodyBindings.SameRead u m c.deeper r.cx (BodyBindings.origins p) name) := by
  have start : BodyStmt.BeforeRhs (p := p) false d b ann e w z := annotation
  obtain ⟨σ,term,name,pattern⟩ := children.translate (step := false) (d := d) (j := k)
    selected laws site start expr binding
  refine ⟨σ,term,?_⟩
  by_cases simple : Simple p
  · obtain ⟨x,path,pos,eq⟩ := simple
    exact .inl ⟨x,path,pos,eq,name x path pos eq⟩
  obtain ⟨_,_,seen⟩ := laws.ordinary (step := false) (d := d) (j := k) selected site start
  obtain ⟨raw,read,_⟩ := seen simple
  obtain ⟨r,plan,ready,post⟩ := pattern simple raw read
  have plain := (BodyStmt.rhsEffect start expr).structLets.trans (site.plain selected)
  exact .inr ⟨raw,r,read,plan,ready,post,BodyBindings.valueReads plain binding plan.matched⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
