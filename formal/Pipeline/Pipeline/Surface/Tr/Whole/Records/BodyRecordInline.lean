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

open BodyExpr.GetterInline

/-- Retain the scanner's block and its actual budget. The translation
caller has the same stacks but may carry bindings and a marker. -/
def GetterBlock (c : Cx) (key : String) (fn : _root_.Surface.FnItem) (home n : Nat) : Prop :=
  let q := scanCx c
  let caller := if home != q.unit then {q with stack := [], recs := []} else q
  ∃ j, BodyLimits.Failure.visit j (BodyLimits.Failure.callScope caller key fn home)
    (n-2) (.block false fn.body) = .ok ()

theorem DerivedSite.getterChecks {mark}
    (site : DerivedSite c d b e f raw mid depth n id key σ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ) :
    ∃ fn home t ρ, BodyHistory.Declaration c.st key fn home ⟨[t],false,raw.ty⟩ ∧
      fn.selfParam.isSome = true ∧ fn.params = [] ∧
      c.st.callables.get? key = some (.fn [t] raw.ty) ∧
      Front.lay c.st Front.layDepth t = some ρ ∧
      (home ≠ c.unit → τ = .int ∨ τ = .bool) ∧
      ((home = c.unit ∧ key = c.key) ∨
        Inactive {c with met := mark} key home ∧ 2 < n ∧ GetterBlock c key fn home n) := by
  have g := site.getter selected here
  obtain ⟨fn,home,t,decl,receiver,empty⟩ := g.declaration here.checked selected here.finalState
  obtain ⟨_,⟨ρ,param⟩,foreign,body⟩ := g.checks decl receiver
  obtain ⟨ps,sig⟩ := g.signature
  have same := decl.callable
  rw [sig] at same
  cases same
  refine ⟨fn,home,t,ρ,decl,receiver,empty,sig,param,?_,?_⟩
  · intro other
    have layout : Front.lay (scanCx c).st Front.layDepth raw.ty = some τ := by
      change Front.lay c.st Front.layDepth raw.ty = some τ
      rw [here.finalState]
      exact here.rawLayout
    simpa only [layout,Option.some.injEq] using foreign other
  rcases here.getterRoute (home := home) (key := key) (mark := mark) with active | off
  · exact .inl active
  have inactive : Inactive (scanCx c) key home := by
    unfold Inactive at off ⊢
    split <;> rename_i h
    · rfl
    split at off
    · exact False.elim (h (by assumption))
    exact off
  obtain ⟨j,seen⟩ := body inactive
  exact .inr ⟨off,room seen,j,seen⟩

/-- The residual work is a retry or the callee's own body and return
conversion. A successful ordinary call requires no inlineFn premise. -/
def GetterWork (c : Cx) (n : Nat) (key : String) (e : SExpr) (r : Check.Ty) (τ : Ty)
    (recv : Tm Φ Γ σ) : Prop :=
  ∀ ⦃fn home t⦄, BodyHistory.Declaration c.st key fn home ⟨[t],false,r⟩ →
    fn.selfParam.isSome = true → fn.params = [] →
    let done := ∃ a, inlineFn n Φ Γ c key (some ⟨σ,recv⟩) (some e) [] = .ok ⟨τ,a⟩
    let a := scope c key home
    (home = c.unit → key = c.key → done) ∧
    (Inactive c key home → 2 < n → GetterBlock c key fn home n →
      (once (n-2) c a recv fn.body = .error (recErr key) ∧ done) ∨
        (ReturnScan c key home r fn.body ∧ BodyTerm (n-2) a recv fn.body τ))

theorem DerivedSite.inlineTerm {mark} {recv : Tm Φ Γ σ}
    (site : DerivedSite c d b e f raw mid depth n id key σ)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.field e f) s) w raw mid result after fuel Γ c τ)
    (work : GetterWork {c with met := mark} n key e raw.ty τ recv) :
    ∃ a, inlineFn n Φ Γ {c with met := mark} key (some ⟨σ,recv⟩) (some e) [] = .ok ⟨τ,a⟩ := by
  obtain ⟨fn,home,t,ρ,decl,receiver,empty,sig,param,foreign,route⟩ :=
    site.getterChecks (mark := mark) selected here
  obtain ⟨active,other⟩ := work decl receiver empty
  rcases route with ⟨unit,same⟩ | ⟨off,paid,block⟩
  · exact active unit same
  rcases other off paid block with ⟨_,retry⟩ | ⟨scan,body⟩
  · exact retry
  have target : Front.lay c.st Front.layDepth raw.ty = some τ := by
    rw [here.finalState]
    exact here.rawLayout
  rw [← Nat.sub_add_cancel (Nat.le_of_lt paid)]
  exact BodyExpr.GetterInline.ordinary (c := {c with met := mark}) decl.item sig decl.kind receiver empty param target foreign off scan body

/-- Residual callee work for the exact receiver returned by the
smaller induction. Both field routes select the same budget here. -/
def GetterBodies (rs : BodyLimits.RequestRoots st) (Φ : FnTyEnv) : Prop :=
  ∀ {Γ c d b e field s w r m v z f τ depth n id key σ},
    Visit rs (d+1) b (.mk (.field e field) s) w r m v z f Γ c τ → n ≤ f →
    BodyLimits.Scanned depth (scanCx c) n (.value (.mk (.field e field) s)) →
    let remaining := n - BodyLimits.Failure.charge c s
    let caller := if (c.wantAtRec c.unit s).isSome then {c with met := some (c.unit,s.lo,s.hi)} else c
    1 < remaining → DerivedSite c d b e field r m (depth-1) (remaining-1) id key σ →
    c.wantAtRec c.unit e.sp = none →
    ∀ base : Tm Φ Γ σ, tr (remaining-1) Φ Γ caller e = .ok ⟨σ,base⟩ →
      GetterWork caller (remaining-1) key e r.ty τ base

theorem ScanBranches.withGetters (branches : ScanBranches rs Φ)
    (selected : BodyLimits.roots st = .ok rs) (bodies : GetterBodies rs Φ) :
    ScanCases rs Φ := by
  refine ⟨branches,?_⟩
  intro Γ c d b e field s w r m v z f τ depth n id key σ ps here fits scan
  dsimp only
  intro paid site free _ base term
  have work := bodies here fits scan paid site free base term
  split at work <;> rename_i h
  · rw [ite_eq_left h]
    exact site.inlineTerm selected here work
  rw [ite_eq_right h]
  exact site.inlineTerm (mark := c.met) selected here work

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
