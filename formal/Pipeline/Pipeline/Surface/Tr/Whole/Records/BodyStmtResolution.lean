import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogOwner
import Pipeline.Surface.Tr.Whole.Records.BodyStmtMode
import Pipeline.Surface.Tr.Whole.Records.BodyStmtHead
import Pipeline.Surface.Tr.Whole.Records.BodyStmtOccurrence
import Pipeline.Surface.Tr.Whole.Records.BodyStmtCalls

/-! F0019, #440. The lifetime of a dispatch write in an action let. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyHistory
open BodyLimits (RequestRoots)

variable {st b m z : St} {rs : RequestRoots st} {d n : Nat} {tail : SExpr}
  {xs : List SStmt} {c : Cx} {Γ : TyEnv}

namespace Log

theorem writes (ws : List BodyBindings.Write) (b : St) :
    Progress true b (ws.foldl BodyBindings.push b) := by
  induction ws generalizing b with
  | nil => exact .refl _
  | cons w _ ih =>
    refine Progress.trans ?_ (ih (BodyBindings.push b w))
    apply sameFields <;> rfl

private theorem prefixRun {ss start}
    (prev : Before d start ss b xs) :
    Progress true start b ∧ b.within = start.within := by
  induction prev with
  | here => exact ⟨.refl _,rfl⟩
  | next _ head ih =>
    exact ⟨ih.1.trans (((step d).stepStmtAt _).run head),(stepStmtOwner head).trans ih.2⟩

private theorem suffixRun {ss stmt start finish state}
    (prev : Before d start ss b (stmt :: xs))
    (run : (steps d state ss tail).run start = .ok ((),finish)) :
    ∃ a, (Check.stepStmtAt d stmt).run b = .ok ((),a) ∧ Progress true a finish := by
  have rest {u ys} (h : Before d start ss u ys) :
      (steps d state ys tail).run u = .ok ((),finish) := by
    induction h with
    | here => exact run
    | next _ head ih =>
      obtain ⟨_,hit,next⟩ := stepsCons ih
      rw [head] at hit; cases hit; exact next
  obtain ⟨a,head,last⟩ := stepsCons (rest prev)
  refine ⟨a,head,?_⟩
  clear prev head
  induction xs generalizing a with
  | nil =>
    simp only [steps,List.forIn_nil,pure_bind] at last
    exact ((step d).stepAt _ _).run last
  | cons _ _ ih =>
    obtain ⟨_,one,more⟩ := stepsCons last
    exact (((step d).stepStmtAt _).run one).trans (ih _ more)

structure Retained (c : Cx) (z : St) : Prop extends History true z c.st where
  fallback : owner z = none → ∀ i, c.st.monoRes.get? (c.key,i) = none

theorem Retained.before (h : Retained c m) (pre : Progress true z m) : Retained c z :=
  ⟨pre.toHistory.trans h.toHistory,fun off => h.fallback (pre.mode.trans off)⟩

theorem atHead {stmt} (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true d b (stmt :: xs) tail n Γ c) :
    ∃ m, (Check.stepStmtAt d stmt).run b = .ok ((),m) ∧ Retained c m := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨w⟩ := checkedHistory hc
  obtain ⟨rfl,i,q,ss,site,start,atBlock,action,body,entered,prev⟩ :=
    here.path.actionOccurrence w selected rfl
  obtain ⟨finish,block,after,_⟩ := afterBlock atBlock
  rw [checkBlock,ite_eq_left action,body,Check.stepBlock,
    show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at block
  obtain ⟨_,_,entry,run,leave⟩ := scopeRun block
  rw [entered] at entry; cases entry
  obtain ⟨a,head,suffix⟩ := suffixRun prev run
  have last := suffix.trans (Safe.leave.run leave)
  obtain ⟨pre,caller⟩ := prefixRun prev
  have key : c.key = q.key := by
    cases entered
    exact Option.some.inj (here.frame.owner.symm.trans (caller.trans atBlock.owner))
  have mode := (((Safe.enter.run entered).trans pre).trans
    (((step (checkDepth-1)).stepStmtAt _).run head)).mode
  refine ⟨a,head,?_⟩
  constructor
  · rw [here.finalState]; exact last.toHistory.trans after
  · intro plain i
    rw [here.finalState,key]
    exact noShadow selected atBlock (mode.symm.trans plain) i

theorem Retained.dispatch {sp tag} (h : Retained c z)
    (written : Calls.Written z c.key c.unit sp tag) (clear : Calls.Clear c sp) :
    (c.resAtRec c.unit sp).bind target = target tag := by
  unfold Calls.Clear at clear
  unfold Cx.resAtRec
  unfold Calls.Written at written
  split at written
  · obtain ⟨r,hit,choice⟩ := written
    have same := h.mono _ _ hit
    have mem : c.st.monoRes.contains (c.key,c.unit,sp.lo,sp.hi) = true := by
      rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,same]; rfl
    simp only [mem,↓reduceIte] at clear
    have ok := h.clean _ clear
    rcases choice with eq | bad
    · rw [same]; exact eq
    · rw [bad] at ok; contradiction
  · rename_i plain
    have miss := h.fallback (by simp [owner,plain]) (c.unit,sp.lo,sp.hi)
    have absent : c.st.monoRes.contains (c.key,c.unit,sp.lo,sp.hi) = false := by
      rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,miss]; rfl
    simp only [absent,Bool.false_eq_true,↓reduceIte] at clear
    obtain ⟨r,hit,eq⟩ := h.ordinary _ _ written clear
    rw [miss,hit]; exact eq

theorem Retained.resolve {sp k} (h : Retained c z)
    (written : Calls.Written z c.key c.unit sp (.fn k)) (clear : Calls.Clear c sp) :
    c.resAtRec c.unit sp = some (.fn k) := by
  have eq := h.dispatch written clear
  cases read : c.resAtRec c.unit sp with
  | none => rw [read] at eq; contradiction
  | some r =>
    rw [read] at eq
    cases r <;> try contradiction
    cases eq; rfl

end Log
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
