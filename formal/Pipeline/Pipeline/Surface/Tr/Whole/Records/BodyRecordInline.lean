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

private theorem noRecBindings {tail step xs}
    (pos : BodyStmt.StmtPath rs tail step d b xs fuel Γ c) : c.recs = [] := by
  induction pos with
  | root entry _ =>
    have req := entry.requested
    unfold BodyEntry.Requested at req
    split at req
    · rcases req with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · rfl
      · unfold Cx.bindState; split <;> rfl
    · obtain ⟨_,rfl⟩ := req
      unfold Cx.bindState; split <;> rfl
  | suffix _ _ move ih => exact (congrArg Cx.recs (BodyStmt.moveCaller move)).trans ih

/-- Records paths can bind temporaries and mark conversions, but no
edge installs a recursive retry binding. -/
theorem ValuePath.noRecBindings (path : ValuePath rs Γ c d b e w fuel) : c.recs = [] := by
  induction path with
  | predicate site | returned site _ _ | rhs site _ | guard site =>
    exact BodyRecords.noRecBindings site.path
  | _ => assumption

open BodyExpr.GetterInline in
theorem Visit.getterRoute {home mark}
    (here : Visit rs d b e w raw mid result after fuel Γ c τ) :
    (home = c.unit ∧ key = c.key) ∨ Inactive {c with met := mark} key home := by
  by_cases foreign : (home != c.unit) = true
  · exact .inr (by unfold Inactive; rw [ite_eq_left foreign]; rfl)
  by_cases same : key = c.key
  · exact .inl ⟨by simpa using foreign,same⟩
  right
  unfold Inactive
  rw [ite_eq_right foreign]
  change ((c.recs.lookup key).isSome || c.active.contains key) = false
  simp [here.path.noRecBindings,here.frame.active,same]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
