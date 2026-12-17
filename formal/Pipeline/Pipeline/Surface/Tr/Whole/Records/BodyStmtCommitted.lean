import Pipeline.Surface.Tr.Whole.Records.BodyStmtOccurrence
import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdered
import Pipeline.Surface.Tr.Whole.Records.BodyStmtCost

/-! F0019, #440. Constructor tables at a reached guard follow from the
same selected recording history as its expression and pattern checks. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (RequestRoots)
open BodyStmt (scanCx StmtReached)

variable {g : Graph} {model : String} {st start b u z : St} {rs : RequestRoots st}
  {i : Nat} {ss xs : List SStmt} {tail e : SExpr} {p : Pattern}
  {sp site : Span} {v : V} {pat : Check.IPat} {a : Cx}

namespace BodyHistory

private theorem Before.indices {d}
    (h : Before d start ss b xs) (ok : Index.State (Index.extent start) start) :
    Index.State (Index.extent b) b := by
  induction h with
  | here => exact ok
  | next _ head ih => exact ((Index.step d).stepStmtAt _ (Index.Extent.refl _) ih head).2.1

/-- Starting at the actual committed action is essential. The checker can
allocate instances both before this guard and in its earlier children. -/
theorem committedPattern (w : History g model st)
    (selected : BodyLimits.roots st = .ok rs) {q : Block}
    (atBlock : At w i q) (action : q.sig.action = true)
    (body : q.item.body = .mk ss tail site)
    (entered : Check.enter.run q.start = .ok ((),start))
    (prev : Before (checkDepth-1) start ss b (.requireLet p e sp :: xs))
    (expr : (Check.exprAt (checkDepth-2) e none).run b = .ok (v,u))
    (checked : (Check.patternAt (checkDepth-2) p v.ty none).run u = .ok (pat,z))
    (finalState : a.st = st) (caller : a.unit = q.start.cur) :
    a.unit < st.units.size ∧ st.opaqueTys = [] ∧
      BodyStmt.Guard.Prefixes a (checkDepth-2) u p v.ty ∧ BodyLayout.PatternKnown a p v.ty := by
  obtain ⟨cur,later⟩ := guardInterval atBlock action body entered prev expr checked
  have entry := (Index.Safe.enter (Index.Extent.refl _) (Index.stateAt atBlock) entered).2.1
  obtain ⟨_,state,val⟩ := (Index.step (checkDepth-2)).exprAt _ none Index.Good.none
    (Index.Extent.refl _) (prev.indices entry) expr
  subst st
  have ready : a.unit < a.st.units.size ∧ a.st.opaqueTys = [] :=
    ⟨caller.symm ▸ Pass.unitAt atBlock,Pass.noOpaque w⟩
  obtain ⟨facts,keys⟩ := BodyStmt.Guard.orderedFacts (a := a)
    (BodyStmt.Guard.registered w selected) state (Index.Good.val val) checked
    (cur.trans caller.symm) later
  exact ⟨ready.1,ready.2,facts,keys ready⟩

theorem committedConstructorTables (w : History g model st)
    (selected : BodyLimits.roots st = .ok rs) {q : Block}
    (atBlock : At w i q) (action : q.sig.action = true)
    (body : q.item.body = .mk ss tail site)
    (entered : Check.enter.run q.start = .ok ((),start))
    (prev : Before (checkDepth-1) start ss b (.requireLet p e sp :: xs))
    (expr : (Check.exprAt (checkDepth-2) e none).run b = .ok (v,u))
    (checked : (Check.patternAt (checkDepth-2) p v.ty none).run u = .ok (pat,z))
    (finalState : a.st = st) (caller : a.unit = q.start.cur) :
    a.unit < st.units.size ∧ st.opaqueTys = [] ∧
      BodyStmt.Guard.Prefixes a (checkDepth-2) u p v.ty := by
  obtain ⟨home,clear,probes,_⟩ := committedPattern w selected atBlock action body entered
    prev expr checked finalState caller
  exact ⟨home,clear,probes⟩

end BodyHistory

namespace BodyStmt

/-- The recording equality for the scrutinee remains a separate law. -/
def ConstructorFacts (rs : RequestRoots st) : Prop :=
  ∀ {d b p e s xs tail n Γ c v u pat a},
    StmtReached rs true (d+1) b (.requireLet p e s :: xs) tail n Γ c →
    (Check.exprAt d e none).run b = .ok (v,u) →
    (Check.patternAt d p v.ty none).run u = .ok (pat,a) →
    c.unit < c.st.units.size ∧ c.st.opaqueTys = [] ∧ Guard.Prefixes (scanCx c) d u p v.ty

theorem constructorFacts (selected : BodyLimits.roots st = .ok rs) : ConstructorFacts rs := by
  intro d b p e s xs tail n Γ c v u pat z here expr checked
  obtain ⟨g,m,hc⟩ := here.checked
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨depth,i,q,ss,site,start,atBlock,action,body,entered,prev⟩ :=
    here.path.actionOccurrence w selected rfl
  have eq : d = checkDepth-2 := Nat.succ.inj depth
  subst d
  have caller : (scanCx c).unit = q.start.cur := by
    have unit := prev.progress.cur
    cases entered
    exact here.frame.unit.symm.trans unit
  obtain ⟨home,clear,probes⟩ := BodyHistory.committedConstructorTables (a := scanCx c) w selected atBlock
    action body entered prev expr checked here.finalState caller
  exact ⟨by rw [here.finalState]; exact home,by rw [here.finalState]; exact clear,probes⟩

end BodyStmt
end Pipeline.Surface.Tr.Fragment.Whole.Records
