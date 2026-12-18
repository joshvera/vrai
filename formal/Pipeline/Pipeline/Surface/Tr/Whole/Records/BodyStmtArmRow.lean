import Pipeline.Surface.Tr.Whole.Records.BodyStmtFlatArms
import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdered

/-! F0019, #440. Retain checker indices and the table suffix at the
same row as the scoped arm, including a seed visited out of order. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyExpr (ArmSteps ArmRow armPattern armBody)

variable {d i : Nat} {arms : List _root_.Surface.Arm} {t target : Check.Ty}
  {a b z st : St} {w : Option Check.Ty} {indices : List Nat} {rows : List ArmRow}

private theorem progress (steps : ArmSteps d arms t target b indices w z rows) :
    Pass.Progress true b z := by
  induction steps with
  | nil => exact .refl _
  | cons enter pat body leave _ _ ih =>
    exact (Pass.Safe.enter.progress enter).trans
      ((((Pass.step d).patternAt _ _ _).progress pat).trans
        ((((Pass.step d).exprAt _ _).progress body).trans
          ((Pass.Safe.leave.progress leave).trans ih)))

/-- A scrutinee type allocated at arm entry still has a row after
all sibling visits and the final coverage check. -/
theorem scheduleSize {sp result} (plan : BodyExpr.ArmSchedule d arms t sp b w result z) :
    b.types.size ≤ z.types.size := by
  obtain ⟨_,_,_,_,steps,finish,_⟩ := plan
  exact Nat.le_trans ((progress steps).tables rfl).size
    ((Pass.Safe.exhaustive _ _ _).tables finish).size

structure ArmIndices (st : St) (t : Check.Ty) (u m : St) (hint : Option Check.Ty) : Prop where
  state : Index.State (Index.extent u) u
  input : Index.Good (Index.extent u) t
  tables : Pass.Tables m st
  body : Index.State (Index.extent m) m
  expected : Index.Good (Index.extent m) hint

private theorem selectRow (steps : ArmSteps d arms t target b indices w z rows)
    (mem : i ∈ indices) (valid : Index.State (Index.extent b) b)
    (input : Index.Good (Index.extent b) t) (dest : Index.Good (Index.extent b) w)
    (later : Pass.Tables z st) :
    ∃ pre post s hint u m, indices = pre ++ i :: post ∧
      BodyExpr.Prefix d arms t b pre w s hint ∧ Check.enter.run s = .ok ((),u) ∧
      (∃ pat, (Check.patternAt d (armPattern arms[i]!) t none).run u = .ok (pat,m)) ∧
      (∃ y last, (Check.exprAt d (armBody arms[i]!) hint).run m = .ok (y,last) ∧
        BodyExpr.LayoutEq y.ty target) ∧ ArmIndices st t u m hint := by
  induction steps with
  | nil => contradiction
  | @cons _ _ _ _ _ _ _ _ hint _ _ _ enter pat body leave layout tail ih =>
    obtain ⟨l₁,s₁,_⟩ := Index.Safe.enter (Index.Extent.refl _) valid enter
    have field := Index.Bound.more l₁ input
    obtain ⟨l₂,s₂,_⟩ := (Index.step d).patternAt _ _ none field Index.Good.none
      (Index.Extent.refl _) s₁ pat
    have expected := Index.Bound.more l₂ (Index.Bound.more l₁ dest)
    rcases List.mem_cons.mp mem with rfl | next
    · have finish := (Pass.Safe.leave.progress leave).trans (progress tail)
      have post := (((Pass.step d).exprAt _ _).progress body).trans finish
      exact ⟨[],_,_,_,_,_,rfl,.nil,enter,⟨_,pat⟩,⟨_,_,body,layout⟩,
        s₁,field,(post.tables rfl).trans later,s₂,expected⟩
    obtain ⟨l₃,s₃,val⟩ := (Index.step d).exprAt _ _ expected (Index.Extent.refl _) s₂ body
    obtain ⟨l₄,s₄,_⟩ := Index.Safe.leave (Index.Extent.refl _) s₃ leave
    have ty := Index.Bound.more l₄ (Index.Bound.more l₃ (Index.Bound.more l₂ field))
    obtain ⟨pre,post,s,hint,u,m,rfl,start,rest⟩ := ih next s₄ ty (by
      cases hint with
      | some _ => exact Index.Bound.more l₄ (Index.Bound.more l₃ expected)
      | none => exact Index.Good.some (Index.Good.siblingTy (Index.Bound.more l₄ (Index.Good.val val)))) later
    exact ⟨_::pre,post,s,hint,u,m,rfl,.cons enter pat body leave start,rest⟩

theorem checkedRow {sp result p e site}
    (schedule : BodyExpr.ArmSchedule d arms t sp a w result z)
    (valid : Index.State (Index.extent a) a)
    (input : Index.Good (Index.extent a) t) (dest : Index.Good (Index.extent a) w)
    (later : Pass.Tables z st) (mem : _root_.Surface.Arm.mk p e site ∈ arms) :
    ∃ u m hint, BodyExpr.RowAt d arms t result.ty a w p e u m hint ∧
      ArmIndices st t u m hint := by
  obtain ⟨i,lt,hit⟩ := List.getElem_of_mem mem
  have eq : arms[i]! = .mk p e site := by rw [getElem!_pos arms i lt,hit]
  obtain ⟨order,rows,last,perm,steps,finish,_⟩ := schedule
  obtain ⟨pre,post,s,hint,u,m,rfl,start,enter,test,body,ok⟩ :=
    selectRow steps (perm.perm.mem_iff.mpr (List.mem_range.mpr lt)) valid input dest
      (((Pass.Safe.exhaustive _ _ _).tables finish).trans later)
  rw [eq] at test body
  exact ⟨u,m,hint,⟨⟨pre,i,post,s,site,perm,start,eq,enter⟩,test,body⟩,ok⟩

private theorem remainder {f : Check.M Check.IPat} {ip}
    (run : f.run b = .ok (ip,z)) (lex : BodyExpr.Lexical.Safe f) (eff : Pass.Safe f) :
    BodyExpr.Preserves b z ∧ Pass.Tables b z := by
  obtain ⟨body,owner⟩ := lex.run run
  have post := eff.run (b := true) run
  exact ⟨⟨body,post.cur,owner,post.record,post.staticOnly⟩,eff.tables run⟩

set_option maxHeartbeats 800000 in
private theorem firstRun {p ps sp ip}
    (run : (Check.patternAt (d+1) (.mk (.or (p::ps)) sp) t none).run b = .ok (ip,z)) :
    ∃ v u, (Check.patternAt d p t none).run b = .ok (v,u) ∧
      BodyExpr.Preserves u z ∧ Pass.Tables u z := by
  rw [Check.patternAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,_,read,rest⟩ := bindRun run
  cases read
  obtain ⟨v,u,head,rest⟩ := bindRun rest
  refine ⟨v,u,head,remainder rest ?_ ?_⟩
  · have ih := BodyExpr.Lexical.step d
    lexical_effect
  · have ih := Pass.step d
    checker_effect

/-- Follow only first alternatives. Each expansion consumes one unit
from the queue budget, leaving enough depth for a lookup at the leaf. -/
inductive Leading (leaf : _root_.Surface.Pattern) (k : Nat) :
    Nat → _root_.Surface.Pattern → Prop where
  | direct {n} (lt : k < n) : Leading leaf k n leaf
  | first {n p ps sp} (child : Leading leaf k n p) :
      Leading leaf k (n+1) (.mk (.or (p::ps)) sp)

theorem Leading.checked {p leaf k n ip} {c : Cx}
    (path : Leading leaf k n p)
    (run : (Check.patternAt d p t none).run b = .ok (ip,z)) (room : n ≤ d)
    (valid : Index.State (Index.extent b) b) (input : Index.Good (Index.extent b) t)
    (home : b.cur = c.unit) (post : Pass.Tables z c.st) (registry : Guard.Registry c.st)
    (unit : c.unit < c.st.units.size) (clear : c.st.opaqueTys = [])
    (scan : BodyLimits.pattern c false k t leaf = .ok ()) :
    ∃ j pat last, (Check.patternAt j leaf t none).run b = .ok (pat,last) ∧
      Guard.Lookups c j b leaf t ∧ BodyExpr.Preserves last z := by
  induction path generalizing d ip z with
  | direct lt =>
    have facts := Guard.orderedPrefixes registry valid input run home post
    exact ⟨d,ip,z,run,facts.lookups unit clear (Nat.lt_of_lt_of_le lt room) scan,
      rfl,rfl,rfl,rfl,rfl⟩
  | first child ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨_,_,head,⟨body,cur,owner,record,mode⟩,later⟩ := firstRun run
      obtain ⟨j,pat,last,check,look,lex,home',name,log,flag⟩ :=
        ih head (by omega) (later.trans post)
      exact ⟨j,pat,last,check,look,body.trans lex,cur.trans home',owner.trans name,
        record.trans log,mode.trans flag⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
