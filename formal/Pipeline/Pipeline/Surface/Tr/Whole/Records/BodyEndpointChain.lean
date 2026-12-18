import Pipeline.Surface.Tr.Whole.Records.BodyReplayMember
import Pipeline.Surface.Tr.Whole.Records.BodyEndpointBinary

/-! F0019, #440. Recover actual leaf visits in flattened endpoint
expressions. An accumulator is a checked value, but its syntax need
not have a separate type-table entry. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory Operand
open BodyHistory.Index (extent)
open BodyLimits (ScanCx)
open StatementSlot (Position Spine)

variable {cut : Check.St} {op : BinaryOp} {l r x y e : Expr} {s t : Span} {b a z : St}
  {d i n j k : Nat} {v : V} {w : Option Check.Ty} {c : ScanCx} {flat : Prop}

namespace EndpointRegion

theorem lastOperand (reg : EndpointRegion c cut b z) (pre : Pass.Progress true b a)
    (owner : PathVisit.owner a = PathVisit.owner b) (mid : Index.State (extent a) a)
    (run : ValueRun d a r w z) (dest : Index.Good (extent a) w) :
    EndpointValue c cut r ∧ EndpointRegion c cut b a :=
  ⟨⟨_,_,_,_,run,dest,reg.after pre owner mid⟩,
    reg.before (Index.Extent.trail (run.growth mid dest).1) run.progressOwner.1.toEffect.calls⟩

/-- The implication case keeps both visits even if its left operand
is itself an implication. For a flattened prefix recurse to its leaves. -/
theorem spine (reg : EndpointRegion c cut b z) (tree : Spine flat op d k b e z)
    (branch : k ≠ d) (eq : e = .mk (.binary op l r) s)
    (pos : Position flat op l r x) : EndpointValue c cut x := by
  induction tree generalizing l r s with
  | atom => contradiction
  | @step k left right sp b a z w v join prev run good ih =>
    cases eq
    have first := intervalSpine prev.visits
    have owner := PathVisit.inactiveOwner (b := b) (z := a) fun {_} off h =>
      first.safe (Or.inr (fun on => (off on).elim)) h
    obtain ⟨_,last⟩ := ValueRun.full run
    obtain ⟨hit,earlier⟩ := reg.lastOperand first.progress owner (first.indices reg.valid) last good
    cases pos with
    | last => exact hit
    | first atomic =>
      have single : k = d := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨_,_,_,same⟩ := prev.top ne
        exact atomic (join ne) _ _ _ same
      subst k
      cases prev with
      | atom _ check want => exact earlier.full check want
    | prior same inside =>
      have nested : k ≠ d := by
        cases prev with
        | atom stop => exact False.elim (stop same _ _ _ rfl)
        | step => omega
      exact ih earlier nested rfl inside

/-- A typed fold has an explicit binary result check after its last
operand. Preserve the earlier interval across both operations. -/
theorem peel (reg : EndpointRegion c cut b z) (good : Index.Good (extent b) w)
    (run : (Check.typedChainAt (d+1) op (.mk (.binary op x y) t) r w s).run b = .ok (v,z)) :
    EndpointValue c cut r ∧ ∃ a acc, (Check.typedChainAt (d+1) op x y w t).run b = .ok (acc,a) ∧
      EndpointRegion c cut b a := by
  obtain ⟨a,acc,u,pair,lhs,rhs,post⟩ := Chain.peel run
  obtain ⟨_,mid,base⟩ := (Index.step (d+1)).typedChainAt _ _ _ _ _ good
    (Index.Extent.refl _) reg.valid lhs
  have pre := ((Pass.step (d+1)).typedChainAt _ _ _ _ _).progress (b := true) lhs
  have owner := PathVisit.inactiveOwner (b := b) (z := a) fun {_} off h =>
    ((Slots.step (d+1)).typedChainAt _ _ _ _ _ (Or.inr (fun on => (off on).elim))
      (Or.inr (fun on => (off on).elim)) h lhs).1
  unfold Chain.operand at rhs
  split at rhs
  · obtain ⟨_,_,check,done⟩ := bindRun rhs
    cases done
    have dest := Index.Good.some (Index.Good.operand (op := op) (Index.Good.val base))
    obtain ⟨le,valid,val⟩ := (Index.step d).exprAt _ _ dest (Index.Extent.refl _) mid check
    have finish := reg.beforeBinary valid (Index.Bound.more le base) val post
    obtain ⟨_,last⟩ := ValueRun.full check
    obtain ⟨hit,prior⟩ := finish.lastOperand pre owner mid last dest
    exact ⟨hit,_,_,lhs,prior⟩
  obtain ⟨_,valid,inputs⟩ := (Index.step d).pairRhsAt _ _ base (Index.Extent.refl _) mid rhs
  have finish := reg.beforeBinary valid (Index.Good.first inputs) (Index.Good.second inputs) post
  obtain ⟨_,_,last,dest⟩ := intrinsicRight base rhs
  obtain ⟨hit,prior⟩ := finish.lastOperand pre owner mid last dest
  exact ⟨hit,_,_,lhs,prior⟩

theorem typedChain (reg : EndpointRegion c cut b z) (good : Index.Good (extent b) w)
    (kind : Chain.Typed op) (pos : Position True op l r e)
    (run : (Check.typedChainAt (d+1) op l r w s).run b = .ok (v,z)) : EndpointValue c cut e := by
  induction pos generalizing s v z with
  | first atomic =>
    rw [Chain.first kind (atomic trivial)] at run
    exact (reg.defaultPair good run).1
  | @last l r =>
    by_cases nested : ∃ x y t, l = .mk (.binary op x y) t
    · obtain ⟨_,_,_,rfl⟩ := nested
      exact (reg.peel good run).1
    rw [Chain.first kind (fun x y t eq => nested ⟨x,y,t,eq⟩)] at run
    exact (reg.defaultPair good run).2
  | prior _ _ ih =>
    obtain ⟨_,_,_,pre,part⟩ := reg.peel good run
    exact ih part pre

end EndpointRegion

theorem EndpointValue.binary {leaf err} (seen : EndpointValue c cut (.mk (.binary op l r) s))
    (other : op ≠ .in_)
    (path : ChildPath i (.job c n (.value (.mk (.binary op l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f x, k < i ∧ EndpointValue c cut x ∧ ChildPath k (.job c f (.value x)) j leaf := by
  cases ValueRecording.Paired.binary (l := l) (r := r) other with
  | logic logic =>
    obtain ⟨_,_,_,lt,pos,tail⟩ := Position.descend (op ≠ .implies) other path gap
    obtain ⟨_,_,_,_,_,body,_,reg⟩ := seen.body
    obtain ⟨_,_,_,tree⟩ := BodyExpr.logicRun logic body
    exact ⟨_,_,_,lt,reg.spine (Spine.logical tree) (by omega) rfl pos,tail⟩
  | arithmetic kind same =>
    obtain ⟨_,_,_,lt,pos,tail⟩ := Position.descend True other path gap
    obtain ⟨_,_,_,_,_,body,_,reg⟩ := seen.body
    obtain ⟨_,_,either⟩ := BodyExpr.arithmeticRun kind body
    rcases either with ⟨no,_⟩ | ⟨_,_,_,tree⟩
    · exact False.elim (no same)
    exact ⟨_,_,_,lt,reg.spine (Spine.arithmetic tree) (by omega) rfl pos,tail⟩
  | chain kind =>
    obtain ⟨_,_,_,lt,pos,tail⟩ := Position.descend True other path gap
    obtain ⟨_,_,_,_,_,body,good,reg⟩ := seen.body
    obtain ⟨_,run⟩ := Chain.checked kind body
    exact ⟨_,_,_,lt,reg.typedChain good kind pos run,tail⟩
  | direct ordinary =>
    obtain ⟨left,right⟩ := seen.direct ordinary
    obtain ⟨_,rfl,steps⟩ := binaryStep other path gap
    rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
    · exact ⟨_,_,_,Nat.lt_succ_self _,left,tail⟩
    · exact ⟨_,_,_,Nat.lt_succ_self _,right,tail⟩

/-- Membership can keep the intrinsic probe of the left operand,
recheck it with an expectation, or check the domain first. -/
theorem EndpointRegion.member (reg : EndpointRegion c cut b z)
    (order : StatementSlot.MemberOrder l r b z) : EndpointValue c cut l ∧ EndpointValue c cut r := by
  induction order with
  | context check _ ih => exact ih (reg.afterContext check)
  | forward lhs rhs first last => exact reg.pair lhs rhs first last
  | reverse rhs lhs last => exact (reg.pair rhs lhs Index.Good.none last).symm
  | @probe b a z v p d w dest lhs rhs first last =>
    cases d with
    | zero => rw [Check.exprInnerAt] at lhs; contradiction
    | succ =>
      obtain ⟨_,second⟩ := ValueRun.full rhs
      exact reg.siblings ⟨_,.inr lhs⟩ second first last

theorem EndpointValue.membership (seen : EndpointValue c cut (.mk (.binary .in_ l r) s)) :
    EndpointValue c cut l ∧ EndpointValue c cut r := by
  obtain ⟨_,_,_,_,_,body,_,reg⟩ := seen.body
  exact reg.member (StatementSlot.MemberOrder.checked reg.valid body)

/-- Follow the scanner through any binary operator, including the
optimized range and bitvector-set paths that skip the domain root. -/
theorem EndpointValue.operator {leaf err} (seen : EndpointValue c cut (.mk (.binary op l r) s))
    (path : ChildPath i (.job c n (.value (.mk (.binary op l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f x, k < i ∧ EndpointValue c cut x ∧ ChildPath k (.job c f (.value x)) j leaf := by
  by_cases member : op = .in_
  · subst op
    obtain ⟨lhs,rhs⟩ := seen.membership
    exact StatementSlot.memberDescent lhs rhs (fun hit => hit.rangePair)
      (fun form mem hit => hit.element form mem) path gap
  exact seen.binary member path gap

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
