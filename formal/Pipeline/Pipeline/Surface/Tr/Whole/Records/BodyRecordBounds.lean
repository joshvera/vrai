import Pipeline.Surface.Tr.Whole.Records.BodyRecords

/-! F0019, #440. The cache may retain an earlier spelling of a bound.
Use its own unit and owner when invoking the expression hypothesis. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (ScanCx ValueVisit)
open BodyHistory (bindRun)

variable {Φ : FnTyEnv} {Γ : TyEnv} {c : ScanCx} {s : Span}
  {b z : St} {e : SExpr} {lo hi key : String} {d n : Nat} {visit : ValueVisit}

private theorem liftedWrite {u y : St} {payload : Check.BoundPayload} {name : String}
    (hit : (liftM (Check.recordBound u payload name) : Check.M _).run u =
      .ok ((key,z),y)) : Check.recordBound u payload name = .ok (key,z) := by
  cases h : Check.recordBound u payload name with
  | error => rw [h] at hit; contradiction
  | ok pair => cases pair; rw [h] at hit; cases hit; rfl

set_option maxHeartbeats 1000000 in
theorem boundWrite {dec : Bool}
    (run : (Check.boundConstAt d e dec).run b = .ok (key,z)) :
    ∃ u name, Check.recordBound u (Check.boundPayload e u.cur dec) name = .ok (key,z) := by
  cases d with
  | zero => rw [Check.boundConstAt] at run; contradiction
  | succ d =>
    rw [Check.boundConstAt.eq_def] at run
    dsimp only at run
    obtain ⟨v,m,_,rest⟩ := bindRun run
    split at rest <;> obtain ⟨name,u,_,ok⟩ := bindRun rest
    all_goals
      rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
      dsimp only at ok
      obtain ⟨⟨k,t⟩,y,hit,last⟩ := bindRun ok
      cases last
      exact ⟨u,name,liftedWrite hit⟩

/-- Only the lower endpoint is required to have no pending adjustment.
For a folded upper literal, even an exclusive bound may have none. -/
theorem checkedBounds {l h : SExpr} {inclusive : Bool} {m : St}
    (left : (Check.boundConstAt d l false).run b = .ok (lo,m))
    (right : (Check.boundConstAt d h (!inclusive)).run m = .ok (hi,z))
    (keepLo : c.st.boundExprs.get? lo = m.boundExprs.get? lo)
    (keepHi : c.st.boundExprs.get? hi = z.boundExprs.get? hi) :
    (∃ x u, c.st.boundExprs.get? lo = some (x,u,false)) ∧
    (∃ x u adj, c.st.boundExprs.get? hi = some (x,u,adj)) := by
  obtain ⟨_,_,lower⟩ := boundWrite left
  obtain ⟨_,_,upper⟩ := boundWrite right
  rw [keepLo,keepHi]
  obtain ⟨⟨x,u,adj⟩,hit,_⟩ := (BodyLimits.recordBound_preserves upper).1
  exact ⟨BodyLimits.recordBound_lower lower, x,u,adj,hit⟩

def boundSite (c : ScanCx) (key : String) (u : Nat) : ScanCx :=
  { c with
    unit := u, key := c.st.boundOwner key,
    source := Thunk.mk fun _ => some (c.st.boundContext key) }

private def visitKeys (visit : ValueVisit) (c : ScanCx) (s : Span) (keys : List String) :
    BodyLimits.Result := do
  for key in keys do
    let some (x,u,_) := c.st.boundExprs.get? key | BodyLimits.missing c s s!"range bound {key}"
    visit (boundSite c key u) 998 x

private theorem seenKey {keys : List String} {u : Nat} {adj : Bool}
    (scan : visitKeys visit c s keys = .ok ())
    (member : key ∈ keys) (hit : c.st.boundExprs.get? key = some (e,u,adj)) :
    visit (boundSite c key u) 998 e = .ok () := by
  induction keys with
  | nil => simp at member
  | cons j js ih =>
    unfold visitKeys at scan
    rw [List.forIn_cons] at scan
    cases h : c.st.boundExprs.get? j with
    | none =>
      simp only [h,Bind.bind,Except.bind] at scan
      contradiction
    | some payload =>
      obtain ⟨x,v,flag⟩ := payload
      cases child : visit (boundSite c j v) 998 x with
      | error =>
        simp only [h,child,Bind.bind,Except.bind] at scan
        contradiction
      | ok a =>
        cases a
        rcases List.mem_cons.mp member with rfl | later
        · rw [hit] at h
          cases h
          exact child
        simp only [h,child,Bind.bind,Except.bind,pure,Except.pure] at scan
        exact ih scan later

/-- A child is requested only after a successful scan of that exact key. -/
def BoundChildren (visit : ValueVisit) (c : ScanCx) (Φ : FnTyEnv) (Γ : TyEnv) (key : String) :=
  ∀ {x u adj}, c.st.boundExprs.get? key = some (x,u,adj) →
    visit (boundSite c key u) 998 x = .ok () →
    ∃ a, tr 998 Φ Γ { c.toCx with
      unit := u, key := c.st.boundOwner key,
      locals := [], self := none } x = .ok ⟨.int,a⟩

private theorem scannedBound {u : Nat} {adj : Bool}
    (scan : BodyLimits.bounds visit c s (n+1) (.range lo hi) = .ok ())
    (member : key ∈ [lo,hi]) (hit : c.st.boundExprs.get? key = some (e,u,adj))
    (child : BoundChildren visit c Φ Γ key) :
    ∃ a, trBound 1000 Φ Γ c.toCx key = .ok (a,adj) := by
  rw [BodyLimits.bounds] at scan
  change visitKeys visit c s [lo,hi] = .ok () at scan
  obtain ⟨a,run⟩ := child hit (seenKey scan member hit)
  refine ⟨a,boundChild hit ?_⟩
  rw [trAt]
  · simp only [run,Bind.bind,Except.bind] <;> rfl
  all_goals intros; contradiction

theorem scannedRange {main : Nat} {x : SOpen Φ} {a : Tm Φ Γ .int}
    (scan : BodyLimits.bounds visit c s (n+1) (.range lo hi) = .ok ())
    (lower : ∃ e u, c.st.boundExprs.get? lo = some (e,u,false))
    (upper : ∃ e u adj, c.st.boundExprs.get? hi = some (e,u,adj))
    (left : BoundChildren visit c Φ Γ lo) (right : BoundChildren visit c Φ Γ hi)
    (field : x Γ = .ok ⟨.int,a⟩) :
    ∃ p, tyOk c.toCx main (n+1) (.range lo hi) x = .ok (some p) ∧ ∃ q, p Γ = .ok q := by
  obtain ⟨_,_,l⟩ := lower
  obtain ⟨_,_,_,h⟩ := upper
  obtain ⟨_,first⟩ := scannedBound scan (by simp) l left
  obtain ⟨_,last⟩ := scannedBound scan (by simp) h right
  obtain ⟨p,build,run⟩ := rangeField (k := n) (main := main) first last field
  exact ⟨p,build,_,run⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
