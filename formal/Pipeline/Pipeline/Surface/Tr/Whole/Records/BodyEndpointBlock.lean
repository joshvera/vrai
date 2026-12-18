import Pipeline.Surface.Tr.Whole.Records.BodyEndpointChain
import Pipeline.Surface.Tr.Whole.Records.BodyNameBlock

/-! F0019, #440. An endpoint can contain a scoped value block.
Keep the annotation before the initializer and the binding writes
after it. The tail sees all the bindings before the scope exits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyHistory.Index (extent TypeTrail)
open BodyStmt (values valuesCons)
open BodyLimits (ScanCx)
open NamedDispatch (BlockInputs)

variable {cut : Check.St} {c : ScanCx} {b a z : St} {ss : List Stmt} {t : Expr} {s : Span}
  {v : V} {w : Option Check.Ty} {d : Nat} {q : _root_.Surface.Block}

namespace EndpointRegion

/-- The recursive result supplies a trail across all later statements
to the first initializer, and receives the scope after its pattern. -/
theorem sequence (valid : Index.State (extent b) b) (good : Index.Good (extent b) w)
    (run : (values d w ss t).run b = .ok (v,z)) :
    TypeTrail b z ∧ Pass.During b z ∧ (EndpointRegion c cut b z → BlockInputs (EndpointValue c cut) (.mk ss t s)) := by
  induction ss generalizing b with
  | nil =>
    simp only [values,List.forIn_nil,pure_bind] at run
    have le := ((Index.step d).exprAt _ _ good (Index.Extent.refl _) valid run).1
    exact ⟨Index.Extent.trail le,(((Pass.step d).exprAt _ _).progress run).during,
      fun reg => ⟨reg.full run good,by simp⟩⟩
  | cons stmt ss ih =>
    obtain ⟨mid,head,rest⟩ := valuesCons run
    cases stmt with
    | require | requireLet => contradiction
    | let_ p ann rhs pos =>
      obtain ⟨_,_,⟨before,r,after,read,expr,_,pat⟩⟩ := BodyStmt.rhsRun head
      have _ih := Index.step d
      have safe : Index.Safe (extent b) (ann.mapM (Check.tyAt d)) := by checker_index
      obtain ⟨lo,start,dest⟩ := safe (Index.Extent.refl _) valid read
      obtain ⟨body,checked,val⟩ := _ih.exprAt _ _ dest (Index.Extent.refl _) start expr
      obtain ⟨hi,next,_⟩ := _ih.letPatternAt _ _ _ (Index.Good.val val)
        (Index.Extent.refl _) checked pat
      have grow := Index.Extent.trans lo (Index.Extent.trans body hi)
      obtain ⟨later,calls,inputs⟩ := ih next (Index.Bound.more grow good) rest
      have prefixPass : Pass.Safe (ann.mapM (Check.tyAt d)) := by
        have _ih := Pass.step d
        checker_effect
      have headPass : Pass.Progress true b mid := ((prefixPass.progress read).trans
        (((Pass.step d).exprAt _ _).progress expr)).trans (((Pass.step d).letPatternAt _ _ _).progress pat)
      refine ⟨(Index.Extent.trail grow).trans later,headPass.during.trans calls,?_⟩
      intro reg
      have atRhs := reg.after (prefixPass.progress read) (annotationOwner read) start
      have input := (atRhs.before ((Index.Extent.trail hi).trans later)
        ((((Pass.step d).letPatternAt _ _ _).progress pat).during.trans calls)).full expr dest
      have atPattern := atRhs.after (((Pass.step d).exprAt _ _).progress expr)
        (PathVisit.exprOwner expr) checked
      have same := PathVisit.inactiveOwner (b := after) (z := mid) fun {_} _ h =>
        ((Slots.step d).letPatternAt _ _ _ h pat).1
      obtain ⟨tail,others⟩ := inputs (atPattern.after
        (((Pass.step d).letPatternAt _ _ _).progress pat) same next)
      refine ⟨tail,?_⟩
      intro x hit
      rcases List.mem_cons.mp hit with rfl | mem
      · exact ⟨_,_,_,_,rfl,bindingKnown pat,input⟩
      exact others x mem

theorem block (reg : EndpointRegion c cut b z) (good : Index.Good (extent b) w)
    (run : (Check.blockAt d q w).run b = .ok (v,z)) : BlockInputs (EndpointValue c cut) q := by
  obtain ⟨ss,t,s⟩ := q
  cases d with
  | zero => rw [Check.blockAt] at run; contradiction
  | succ d =>
    rw [BodyStmt.blockRun] at run
    obtain ⟨_,_,enter,body,leave⟩ := scopeRun run
    obtain ⟨_,_,seq,last⟩ := bindRun body
    cases last
    obtain ⟨scope,dest⟩ := Conditions.pastScope reg.valid enter leave good (.mk ss t s)
    have inside := reg.after scope.pre (PathVisit.inactiveOwner scope.inactive) scope.valid
    apply (sequence scope.valid dest seq).2.2
    refine inside.before ?_ (Pass.Safe.leave.progress leave).during
    cases leave
    exact ⟨Index.KeepsSlots.refl _,Index.PreservesTypes.refl _,Pass.ResFrame.same rfl rfl rfl⟩

end EndpointRegion

theorem EndpointValue.block (seen : EndpointValue c cut (.mk (.block q) s)) :
    BlockInputs (EndpointValue c cut) q := by
  obtain ⟨_,_,_,_,_,body,good,reg⟩ := seen.body
  rw [Check.exprBodyAt.eq_def] at body
  simp only [Expr.k] at body
  exact reg.block good body

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
