import Pipeline.Surface.Tr.Whole.Records.BodyStmt
import Pipeline.Surface.Tr.Whole.Records.CheckerTables

/-! F0019, #440. Cut the checked action at a statement occurrence.
The suffix still runs in the same successful block, including the guard's
coverage check, scope exit and restoration of the enclosing job. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyStmt (steps stepsCons stepBlockRun)
open Pass

variable {g : Graph} {model : String} {st start b u z : St} {w : History g model st}
  {i d : Nat} {q : Block} {xs ss : List SStmt} {tail e : SExpr} {p : Pattern}
  {sp site : Span} {v : V} {pat : Check.IPat}

/-- The actual left-to-right path to a suffix. No span lookup or
reconstruction of an earlier sibling's state is involved. -/
inductive Before (d : Nat) (start : St) (ss : List SStmt) : St → List SStmt → Prop where
  | here : Before d start ss start ss
  | next {b u s xs} (prev : Before d start ss b (s :: xs))
      (head : (Check.stepStmtAt d s).run b = .ok ((),u)) : Before d start ss u xs

theorem Before.progress (h : Before d start ss b xs) : Progress true start b := by
  induction h with
  | here => exact .refl _
  | next _ head ih => exact ih.trans (((step d).stepStmtAt _).progress head)

private theorem Before.rest {state} (h : Before d start ss b xs)
    (run : (steps d state ss tail).run start = .ok ((),z)) :
    (steps d state xs tail).run b = .ok ((),z) := by
  induction h with
  | here => exact run
  | next _ head ih =>
    obtain ⟨_,hit,rest⟩ := stepsCons ih
    rw [head] at hit; cases hit; exact rest

private theorem stepsTables {state} (run : (steps d state xs tail).run b = .ok ((),z)) :
    Tables b z := by
  induction xs generalizing b with
  | nil =>
    simp only [steps,List.forIn_nil,pure_bind] at run
    exact ((step d).stepAt _ _).tables run
  | cons _ _ ih =>
    obtain ⟨_,head,rest⟩ := stepsCons run
    exact (((step d).stepStmtAt _).tables head).trans (ih rest)

private theorem guardEnd {m : St}
    (head : (Check.stepStmtAt (d+1) (.requireLet p e sp)).run b = .ok ((),m))
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (checked : (Check.patternAt d p v.ty none).run u = .ok (pat,z)) :
    Tables z m := by
  rw [Check.stepStmtAt.eq_def] at head
  simp only [StateT.run_bind,expr,okBind,checked] at head
  obtain ⟨⟨r,x⟩,coverage,done⟩ := bindResult head
  split at done
  · contradiction
  cases done
  exact (Safe.missing _ _).tables coverage

theorem guardInterval (atBlock : At w i q) (action : q.sig.action = true)
    (body : q.item.body = .mk ss tail site)
    (entered : Check.enter.run q.start = .ok ((),start))
    (prev : Before (checkDepth-1) start ss b (.requireLet p e sp :: xs))
    (expr : (Check.exprAt (checkDepth-2) e none).run b = .ok (v,u))
    (checked : (Check.patternAt (checkDepth-2) p v.ty none).run u = .ok (pat,z)) :
    u.cur = q.start.cur ∧ Tables z st := by
  obtain ⟨visit,hit,pos⟩ := Option.bind_eq_some_iff.mp atBlock.position
  have mem := List.mem_of_getElem? hit
  obtain ⟨ph⟩ := phases w
  have after := ((intervals ph).cut _ mem).2.toTables
  obtain ⟨_,finish,block,last⟩ := blockTables (w.completed _ mem) pos action
  rw [body,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at block
  obtain ⟨_,endState,entry,run,exit⟩ := scopeRun block
  rw [entered] at entry; cases entry
  obtain ⟨_,head,rest⟩ := stepsCons (prev.rest run)
  have post := guardEnd (d := checkDepth-2) head expr checked
  have close : Tables endState finish := by cases exit; exact .same rfl rfl rfl rfl rfl rfl rfl
  refine ⟨?_,post.trans ((stepsTables rest).trans (close.trans (last.trans after)))⟩
  have eff := prev.progress.trans (((step _).exprAt _ _).progress expr)
  cases entered
  exact eff.cur

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
