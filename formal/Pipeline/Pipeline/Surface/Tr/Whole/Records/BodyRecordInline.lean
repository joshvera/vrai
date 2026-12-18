import Pipeline.Surface.Tr.Whole.Records.BodyExprGetter

/-! F0019, #440. Apply shared getter inlining to records visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open ValueScan (scanCx)

variable {st b mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ σ : Ty}
  {depth d n fuel id : Nat} {e : SExpr} {s : Span} {f : Ident} {key : String}

/-- Use the scanner's caller for the expression lane's site. The
translator retains its own bindings and conversion marker. -/
theorem DerivedSite.getter
    (site : DerivedSite c d b e f raw mid depth n id key σ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ) :
    BodyExpr.GetterSite (scanCx c) d b e f raw mid n id key σ := by
  obtain ⟨method,sig⟩ := site.dispatch selected here
  obtain ⟨v,u,_,_,run,ty,_,_,_,write,_⟩ := site.checked
  obtain ⟨seen,q,same,_,call⟩ := site.scan
  exact ⟨⟨v,u,run,ty,write⟩,site.layout,site.resolved,method,sig,depth,q,same,seen,call⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
