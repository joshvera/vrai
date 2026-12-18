import Pipeline.Surface.Tr.Whole.Records.BodyEndpointElements

/-! F0019, #440. Follow pair inference at a computed endpoint. The
checker may start on the right, or check only the intrinsic value of
the right operand before comparing the two types. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyHistory.Index (extent)
open BodyLimits (ScanCx)
open StatementSlot (Pieces)

variable {cut : Check.St} {b a z : St} {l r x : Expr} {op : BinaryOp} {s : Span} {d : Nat}
  {v p : V} {w : Option Check.Ty} {c : ScanCx}

namespace EndpointRegion

theorem afterContext {test} (reg : EndpointRegion c cut b z)
    (probe : (Check.needsContext x).run b = .ok (test,a)) : EndpointRegion c cut a z := by
  have frame := Arguments.frame (Pass.Safe.needsContext x) (fun {_} => Slots.Safe.needsContext x) probe
  exact reg.after frame.progress (PathVisit.inactiveOwner fun {_} _ h => frame.safe h)
    ((Index.Safe.needsContext x (Index.Extent.refl _) reg.valid probe).2.1)

/-- The pair comparison coerces the returned values without another
expected-value write at either occurrence. -/
theorem pairState {out} (post : (Check.pairCheckedV v p s).run b = .ok (out,z)) :
    z = b := by
  unfold Check.pairCheckedV at post
  obtain ⟨_,_,ok,done⟩ := bindRun post
  unfold Check.expectTy at ok
  split at ok
  · cases ok
    split at done <;> cases done <;> rfl
  obtain ⟨_,_,_,rest⟩ := bindRun ok
  obtain ⟨_,_,_,bad⟩ := bindRun rest
  contradiction

theorem intrinsicRight {out} (good : Index.Good (extent b) v)
    (run : (Check.pairRhsAt d v r).run b = .ok (out,z)) :
    ∃ i w, ValueRun i b r w z ∧ Index.Good (extent b) w := by
  cases d with
  | zero => rw [Check.pairRhsAt] at run; contradiction
  | succ i =>
    rw [Check.pairRhsAt.eq_def] at run
    obtain ⟨_,_,inner,post⟩ := bindRun run
    rw [pairState post]
    cases i with
    | zero => rw [Check.exprInnerAt] at inner; contradiction
    | succ =>
      exact ⟨_,_,⟨_,.inr inner⟩,Index.Good.some (Index.Good.siblingTy (Index.Good.val good))⟩

theorem inferredPair (reg : EndpointRegion c cut b z) (order : Pieces.Order l r b z) :
    EndpointValue c cut l ∧ EndpointValue c cut r := by
  induction order with
  | context probe _ ih => exact ih (reg.afterContext probe)
  | checked _ post ih =>
    rw [pairState post] at reg
    exact ih reg
  | @reversed d b a z v p w rhs lhs dest =>
    have good : Index.Good (extent a) w := by
      rcases dest with rfl | rfl
      · exact Index.Good.none
      exact Index.Good.some (Index.Good.val (((Index.step d).exprAt _ _ Index.Good.none
        (Index.Extent.refl _) reg.valid rhs).2.2))
    exact (reg.pair rhs lhs Index.Good.none good).symm
  | sibling lhs rhs =>
    have left := ((Index.step _).exprAt _ _ Index.Good.none (Index.Extent.refl _) reg.valid lhs).2.2
    obtain ⟨_,_,right,dest⟩ := intrinsicRight left rhs
    obtain ⟨_,first⟩ := ValueRun.full lhs
    exact reg.siblings first right Index.Good.none dest

theorem beforeBinary {q : V} (reg : EndpointRegion c cut b z)
    (valid : Index.State (extent a) a) (left : Index.Good (extent a) v)
    (right : Index.Good (extent a) p)
    (post : (Check.binaryValuesAt d op v p s).run a = .ok (q,z)) :
    EndpointRegion c cut b a :=
  reg.before (Index.Extent.trail (((Index.step d).binaryValuesAt _ _ _ _ left right
    (Index.Extent.refl _) valid post).1))
    (((Pass.step d).binaryValuesAt _ _ _ _).run (b := true) post).calls

/-- A collection expectation can flow to both operands. Otherwise the
context probes select an inference order independently of scan order. -/
theorem defaultPair (reg : EndpointRegion c cut b z) (good : Index.Good (extent b) w)
    (run : (Check.defaultBinaryAt d op l r w s).run b = .ok (v,z)) :
    EndpointValue c cut l ∧ EndpointValue c cut r := by
  cases d with
  | zero => rw [Check.defaultBinaryAt] at run; contradiction
  | succ i =>
    rw [Check.defaultBinaryAt.eq_def] at run
    dsimp only at run
    rcases Pieces.branch run with run | run
    · obtain ⟨_,_,lhs,rest⟩ := bindRun run
      obtain ⟨_,_,rhs,rest⟩ := bindRun rest
      obtain ⟨_,_,done,post⟩ := bindRun rest
      cases done
      have left := Index.Good.optionMap (f := Check.operandTy op) good (fun _ h => Index.Good.operand h)
      obtain ⟨_,mid,base⟩ := (Index.step i).exprAt _ _ left (Index.Extent.refl _) reg.valid lhs
      have right := Index.Good.some (Index.Good.operand (op := op) (Index.Good.val base))
      obtain ⟨le,valid,key⟩ := (Index.step i).exprAt _ _ right (Index.Extent.refl _) mid rhs
      exact (reg.beforeBinary valid (Index.Bound.more le base) key post).pair lhs rhs left right
    · obtain ⟨_,_,check,post⟩ := bindRun run
      obtain ⟨_,valid,inputs⟩ := (Index.step i).pairAt _ _ (Index.Extent.refl _) reg.valid check
      exact (reg.beforeBinary valid (Index.Good.first inputs) (Index.Good.second inputs) post).inferredPair
        (Pieces.orderOf check)

end EndpointRegion

theorem EndpointValue.direct (seen : EndpointValue c cut (.mk (.binary op l r) s))
    (kind : Operand.Direct op l) : EndpointValue c cut l ∧ EndpointValue c cut r := by
  obtain ⟨_,_,_,_,_,body,good,reg⟩ := seen.body
  obtain ⟨_,run⟩ := kind.defaultRun body
  exact reg.defaultPair good run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
