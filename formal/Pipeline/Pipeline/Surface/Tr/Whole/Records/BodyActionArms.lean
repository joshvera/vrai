import Pipeline.Surface.Tr.Whole.Records.BodyArmRecorded
/-! F0019, #440. Recover both the pattern and the branch checker
visits in an action match, using the state left by preceding arms. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M IPat)
open BodyHistory
open BodyHistory.Index (Good Bound)
open BodyHistory.Pass (Tables)
namespace ActionArms

variable {c : BodyLimits.ScanCx} {d : Nat} {xs : List Arm} {b z : St}
    {t state : Check.Ty} {acc out : List IPat}

private def arms (d : Nat) (t state : Check.Ty) (xs : List Arm) (acc : List IPat) :
    M (List IPat) :=
  forIn xs acc fun (.mk q e _) pats => do
    let pat ← Check.scope do
      let pat ← Check.patternAt d q t none
      Check.stepBranchAt d e state
      return pat
    return .yield (pats ++ [pat])

def Visit (c : BodyLimits.ScanCx) (d : Nat) (t state : Check.Ty) (q : Pattern) (e : Expr) :=
  ∃ a v u w, (Check.patternAt d q t none).run a = .ok (v,u) ∧
    (Check.stepBranchAt d e state).run u = .ok ((),w) ∧
    Index.State (Index.extent a) a ∧ Good (Index.extent a) t ∧
    a.cur = c.unit ∧ Tables u c.st ∧
    Index.State (Index.extent u) u ∧ Good (Index.extent u) state ∧
    u.cur = c.unit ∧ Tables w c.st

/-- Unlike a value match, an action checks every row in source order.
Keep the states on both sides of each scoped stepBranchAt. -/
inductive Rows (d : Nat) (t state : Check.Ty) : St → List Arm → St → Prop where
  | nil {u : St} : Rows d t state u [] u
  | cons {a u v w h z : St} {q e sp ip rest}
      (enter : Check.enter.run a = .ok ((),u))
      (pat : (Check.patternAt d q t none).run u = .ok (ip,v))
      (body : (Check.stepBranchAt d e state).run v = .ok ((),w))
      (leave : Check.leave.run w = .ok ((),h))
      (tail : Rows d t state h rest z) : Rows d t state a (.mk q e sp :: rest) z

private theorem rows (run : (arms d t state xs acc).run b = .ok (out,z)) :
    Rows d t state b xs z := by
  induction xs generalizing b acc with
  | nil => cases run; exact .nil
  | cons row xs ih =>
    obtain ⟨q,e,sp⟩ := row
    unfold arms at run
    rw [List.forIn_cons] at run
    obtain ⟨_,_,head,tail⟩ := bindRun run
    obtain ⟨_,_,localRun,last⟩ := bindRun head
    cases last
    obtain ⟨_,_,en,check,ex⟩ := scopeRun localRun
    obtain ⟨_,_,pat,rest⟩ := bindRun check
    obtain ⟨_,_,body,last⟩ := bindRun rest
    cases last
    exact .cons en pat body ex (ih tail)

private theorem trace (run : Rows d t state b xs z)
    (safe : Index.State (Index.extent b) b)
    (ty : Good (Index.extent b) t) (ret : Good (Index.extent b) state)
    (unit : b.cur = c.unit) (later : Tables z c.st) :
    Tables b c.st ∧ ∀ q e site, Arm.mk q e site ∈ xs → Visit c d t state q e := by
  induction run with
  | nil => exact ⟨later,by intro _ _ _ mem; contradiction⟩
  | cons en pat body ex _ ih =>
    have entry := Pass.Safe.enter.progress (b := true) en
    have test := ((Pass.step d).patternAt _ _ _).progress (b := true) pat
    have branch := ((Pass.step d).stepBranchAt _ _).progress (b := true) body
    have finish := Pass.Safe.leave.progress (b := true) ex
    obtain ⟨l₁,s₁,_⟩ := Index.Safe.enter (Index.Extent.refl _) safe en
    have field := Bound.more l₁ ty
    obtain ⟨l₂,s₂,_⟩ := (Index.step d).patternAt _ _ none field Good.none
      (Index.Extent.refl _) s₁ pat
    have dest := Bound.more l₂ (Bound.more l₁ ret)
    obtain ⟨l₃,s₃,_⟩ := (Index.step d).stepBranchAt _ _ dest (Index.Extent.refl _) s₂ body
    obtain ⟨l₄,s₄,_⟩ := Index.Safe.leave (Index.Extent.refl _) s₃ ex
    have home := entry.cur.trans unit
    have localUnit := test.cur.trans home
    obtain ⟨after,more⟩ := ih s₄
      (Bound.more l₄ (Bound.more l₃ (Bound.more l₂ field))) (Bound.more l₄ (Bound.more l₃ dest))
      (finish.cur.trans (branch.cur.trans localUnit)) later
    have post := (finish.tables rfl).trans after
    have checked := (branch.tables rfl).trans post
    refine ⟨(entry.tables rfl).trans ((test.tables rfl).trans checked),?_⟩
    intro p x site mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact ⟨_,_,_,_,pat,body,s₁,field,home,checked,s₂,dest,localUnit,post⟩
    exact more _ _ _ mem


variable {x : Expr} {s : Span}

theorem ordered (run : (Check.stepAt (d+1) (.mk (.match_ x xs) s) state).run b = .ok ((),z)) :
    ∃ v u a pats, (Check.exprAt d x none).run b = .ok (v,u) ∧ Rows d v.ty state u xs a ∧
      (Check.exhaustive v.ty pats s).run a = .ok ((),z) := by
  rw [Check.stepAt.eq_def] at run
  dsimp only at run
  obtain ⟨v,u,expr,rest⟩ := bindRun run
  obtain ⟨pats,a,loop,finish⟩ := bindRun rest
  exact ⟨v,u,a,pats,expr,rows (acc := []) loop,finish⟩

theorem checked (run : (Check.stepAt (d+1) (.mk (.match_ x xs) s) state).run b = .ok ((),z))
    (safe : Index.State (Index.extent b) b) (ret : Good (Index.extent b) state)
    (unit : b.cur = c.unit) (later : Tables z c.st) :
    ∃ v u, (Check.exprAt d x none).run b = .ok (v,u) ∧ Tables u c.st ∧
      ∀ q e site, Arm.mk q e site ∈ xs → Visit c d v.ty state q e := by
  obtain ⟨v,u,_,_,expr,loop,done⟩ := ordered run
  have last := (Pass.Safe.exhaustive _ _ _).tables done
  obtain ⟨le,mid,val⟩ := (Index.step d).exprAt _ none Good.none (Index.Extent.refl _) safe expr
  have start := (((Pass.step d).exprAt _ _).progress (b := true) expr).cur.trans unit
  exact ⟨v,u,expr,trace loop mid (Good.val val) (Bound.more le ret)
    start (last.trans later)⟩

/-- After a successful action match check, any missing-record failure
at the match itself requires a lost or changed scrutinee slot. -/
theorem scrutineeGap {p : BodyLimits.Problem} {i fuel : Nat}
    (reg : BodyStmt.Guard.Registry c.st) (ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = [])
    (run : (Check.stepAt (d+1) (.mk (.match_ x xs) s) state).run b = .ok ((),z))
    (safe : Index.State (Index.extent b) b) (ret : Good (Index.extent b) state)
    (unit : b.cur = c.unit) (later : Tables z c.st)
    (bad : Frontier p i (.job c fuel (.action (.mk (.match_ x xs) s)))) :
    ∃ v u, (Check.exprAt d x none).run b = .ok (v,u) ∧ Tables u c.st ∧
      BodyLimits.typed c x.sp ≠ some v.ty := by
  obtain ⟨v,u,expr,after,visits⟩ := checked run safe ret unit later
  refine ⟨v,u,expr,after,fun read => ?_⟩
  apply bad.actionMatch.checked read reg ready
  intro q e site mem
  obtain ⟨a,pat,w,_,hit,_,start,valid,home,tables,_⟩ := visits q e site mem
  exact ⟨d,a,pat,w,hit,start,valid,home,tables⟩

/-- A scanner-selected branch is checked even when it is picked during
the flat prefix and an ordered retry follows. -/
theorem selected {n m : Nat} {e : Expr}
    (run : (Check.stepAt (d+1) (.mk (.match_ x xs) s) state).run b = .ok ((),z))
    (safe : Index.State (Index.extent b) b) (ret : Good (Index.extent b) state)
    (unit : b.cur = c.unit) (later : Tables z c.st)
    (edge : ControlChild c n (.mk (.match_ x xs) s) (.job c m (.action e))) :
    ∃ a u, (Check.stepBranchAt d e state).run a = .ok ((),u) ∧
      Index.State (Index.extent a) a ∧ Good (Index.extent a) state ∧
      a.cur = c.unit ∧ Tables u c.st := by
  obtain ⟨_,_,_,_,visits⟩ := checked run safe ret unit later
  rcases edge.armSource with wrong | ⟨_,_,q,site,eq,mem⟩
  · cases wrong
  cases eq
  obtain ⟨_,_,a,u,_,body,_,_,_,_,valid⟩ := visits q _ site mem
  exact ⟨a,u,body,valid⟩

end ActionArms

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
