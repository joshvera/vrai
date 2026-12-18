import Pipeline.Surface.Tr.Whole.Records.BodyIfPath
import Pipeline.Surface.Tr.Whole.Records.BodyTypedChain
import Pipeline.Surface.Tr.Whole.Records.BodyMemberSlots
import Pipeline.Surface.Tr.Whole.Records.BodySingleSlots

/-! F0019, #440. Reduce missing-record paths through checked operands
and conditional branches, including match scrutinees. Keep the remaining
path to the original error. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory
open BodyLimits (ScanCx Problem)

namespace Operand
variable {b a z : St} {l r e : Expr} {sp : Span} {d : Nat} {c : ScanCx}

theorem recordedPair {v w left right}
    (reg : Region c b z e false) (pair : Pair l r e)
    (first : (Check.exprAt d l left).run b = .ok (v,a))
    (last : (Check.exprAt d r right).run a = .ok (w,z))
    (good : Index.Good (Index.extent b) left)
    (dest : Index.Good (Index.extent a) right) :
    ValueRecording c l ∧ ValueRecording c r := by
  obtain ⟨one,two⟩ := reg.split pair (interval first good) (interval last dest)
  exact ⟨one.checked first good,two.checked last dest⟩

theorem rangePair {closed} (ok : ValueRecording c (.mk (.range l r closed) sp)) :
    ValueRecording c l ∧ ValueRecording c r := by
  obtain ⟨_,_,_,_,_,body,_,reg⟩ := Region.body ok
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  obtain ⟨_,_,first,rest⟩ := bindRun body
  obtain ⟨_,_,last,done⟩ := bindRun rest
  cases done
  exact recordedPair reg .range first last (Index.Good.some (Index.Nominal.scalar (by trivial)))
    (Index.Good.some (Index.Nominal.scalar (by trivial)))

theorem indexPair (ok : ValueRecording c (.mk (.index l r) sp)) :
    ValueRecording c l ∧ ValueRecording c r := by
  obtain ⟨d,_,_,_,_,body,_,reg⟩ := Region.body ok
  obtain ⟨base,a,k,_,first,domain,last⟩ := BodyExpr.indexRun body
  apply recordedPair reg .index first last Index.Good.none
  have key : Index.Good (Index.extent a) base.ty :=
    ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) reg.valid first).2.2
  apply Index.Good.some
  generalize eq : base.ty = t at key domain
  cases domain with
  | seq => exact Index.Nominal.scalar (by trivial)
  | map => exact (Index.Good.mapTy key).1

end Operand

namespace ValueRecording
variable {g : Graph} {m : String} {c : ScanCx} {e : Expr} {i n j : Nat}
  {leaf : Child} {p : Problem}

/-- The next recursive case must have a smaller scanner depth. In
particular the expected-type edge alone would not justify recursion. -/
inductive Paired : ExprKind → Prop where
  | logic (op : BodyExpr.Logical o) : Paired (.binary o l r)
  | direct (ordinary : Operand.Direct o l) : Paired (.binary o l r)
  | chain (kind : Operand.Chain.Typed o) : Paired (.binary o l r)
  | arithmetic (kind : BodyExpr.Arithmetic o) (same : BodyExpr.sameLeft o l = true) :
      Paired (.binary o l r)
  | index : Paired (.index l r)
  | range : Paired (.range l r closed)

theorem Paired.binary {op l r} (other : op ≠ .in_) : Paired (.binary op l r) := by
  have arith : ∀ o, BodyExpr.Arithmetic o → Paired (.binary o l r) := by
    intro o kind
    by_cases same : BodyExpr.sameLeft o l = true
    · exact .arithmetic kind same
    · cases kind <;> exact .direct (Bool.eq_false_iff.mpr same)
  cases op with
  | in_ => contradiction
  | implies | and | or => exact .logic (by simp [BodyExpr.Logical])
  | add | mul | div | rem => exact arith _ (by constructor)
  | sub | union | intersect | concat => exact .chain (by constructor)
  | eq | ne | lt | le | gt | ge | xor | shl | shr => exact .direct trivial

theorem paired {kind sp} (ok : ValueRecording c (.mk kind sp)) (form : Paired kind)
    (path : ChildPath i (.job c n (.value (.mk kind sp))) j leaf)
    (gap : Frontier p j leaf) :
    ∃ k f y, k < i ∧ ValueRecording c y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  cases form with
  | logic logic => exact ok.logical logic path gap
  | arithmetic kind same => exact ok.arithmetic kind same path gap
  | chain kind => exact Operand.Chain.throughChain kind ok path gap
  | direct ordinary =>
    obtain ⟨left,right⟩ := ok.binary ordinary
    obtain ⟨k,rfl,steps⟩ := Operand.binaryStep ordinary.other path gap
    rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
    · exact ⟨k,_,_,Nat.lt_succ_self _,left,tail⟩
    · exact ⟨k,_,_,Nat.lt_succ_self _,right,tail⟩
  | index | range =>
    obtain ⟨left,right⟩ := (by first | exact Operand.indexPair ok | exact Operand.rangePair ok :
      ValueRecording c _ ∧ ValueRecording c _)
    obtain ⟨k,rfl,steps⟩ := Operand.twoStep (by constructor) ⟨_,_,rfl⟩ path gap
    rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
    · exact ⟨k,_,_,Nat.lt_succ_self _,left,tail⟩
    · exact ⟨k,_,_,Nat.lt_succ_self _,right,tail⟩

theorem lookup {kind sp} (ok : ValueRecording c (.mk kind sp))
    (hc : Check.checkModel g m true = .ok c.st)
    (gap : Frontier p i (.job c n (.value (.mk kind sp))))
    (bad : Child.run i (.job c n (.value (.mk kind sp))) = .error p) :
    (∃ path args fields base, kind = .struct path args fields base) ∨ CompoundForm kind := by
  have stuck := gap
  cases gap with
  | path form missing loc why => exact False.elim (form.remaining ok hc bad missing why)
  | compound form => exact .inr form
  | record => exact .inl ⟨_,_,_,_,rfl⟩
  | emptyType => exact False.elim (ok.checkedValue.noLiteral stuck)
  | nonValue form => exact False.elim (ok.checkedValue.isValue form)
  | missing _ _ why => cases why <;> exact False.elim (ok.scrutinee.2 stuck)

/-- Keep the actual unresolved suffix, including the child's exact
context. The local case has no unresolved path, collection or match. -/
inductive Remaining (c : ScanCx) (j : Nat) (leaf : Child) : Prop where
  | lookup {kind sp n} (ok : ValueRecording c (.mk kind sp))
      (same : leaf = .job c n (.value (.mk kind sp)))
      (form : (∃ path args fields base, kind = .struct path args fields base) ∨ CompoundForm kind) :
      Remaining c j leaf
  | arm {x : Expr} {xs : List Arm} {s d n} (hit : Arm.mk q body site ∈ xs)
      (read : BodyLimits.typed c x.sp = some ty) (visit : ValueArms.Visit c d ty q body)
      (parent : ValueRecording c (.mk (.match_ x xs) s))
      (path : ChildPath k (.expected c n body) j leaf) : Remaining c j leaf
  | block {b n k} (ok : Conditions.BlockRecording c b)
      (path : ChildPath k (.job c n (.block false b)) j leaf) : Remaining c j leaf
  | child {i : Nat} {kind sp n} (ok : ValueRecording c (.mk kind sp))
      (different : ∀ x xs, kind ≠ .match_ x xs) (other : ¬ ValueOperands.Form kind)
      (notMember : ∀ l r, kind ≠ .binary .in_ l r)
      (notLiteral : ∀ a : CollectionLiteral, kind ≠ a.kind)
      (notConditional : ¬ Conditions.Form kind)
      (edge : ChildEdge i (.job c n (.value (.mk kind sp))) k child)
      (path : ChildPath k child j leaf) : Remaining c j leaf

theorem memberChild {x y sp k child} (ok : ValueRecording c (.mk (.binary .in_ x y) sp))
    (edge : ChildEdge i (.job c n (.value (.mk (.binary .in_ x y) sp))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier p j leaf)
    (ih : ∀ {f e}, k < i → ValueRecording c e →
      ChildPath k (.job c f (.value e)) j leaf → Remaining c j leaf) : Remaining c j leaf := by
  obtain ⟨rfl,step⟩ := MemberVisit.edgeOf edge
  obtain ⟨lhs,rhs⟩ := ok.membership
  have source := MemberVisit.source (x := x) rhs
  clear edge
  generalize MemberVisit.right c x y = plan at step source
  have next : ∀ {e f}, ValueRecording c e → ChildPath k (.expected c f e) j leaf →
      Remaining c j leaf := by
    intro e f hit tail
    obtain ⟨_,rest⟩ := Operand.expected tail gap
    exact ih (Nat.lt_succ_self _) hit rest
  cases step with
  | left => exact next lhs path
  | lower => cases source with | range hit => exact next (Operand.rangePair hit).1 path
  | upper => cases source with | range hit => exact next (Operand.rangePair hit).2 path
  | @operand flag _ =>
    cases source with
    | operand hit =>
      cases flag
      · exact ih (Nat.lt_succ_self _) hit path
      · exact next hit path
  | entry row =>
    cases source with
    | literal hit =>
      obtain ⟨_,_,item,rest⟩ := CollectionLiteral.itemRecording hit row path gap
      exact ih (Nat.lt_succ_self _) item rest

theorem descend (ok : ValueRecording c e) (hc : Check.checkModel g m true = .ok c.st)
    (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier p j leaf) (bad : leaf.run j = .error p) :
    Remaining c j leaf := by
  induction i using Nat.strongRecOn generalizing n e with
  | ind i ih =>
    obtain ⟨kind,sp⟩ := e
    by_cases pair : Paired kind
    · obtain ⟨_,_,_,lt,child,rest⟩ := ok.paired pair path gap
      exact ih _ lt child rest
    by_cases conditional : Conditions.Form kind
    · obtain ⟨_,lt,hit⟩ := Conditions.reduce conditional ok path gap
      cases hit with
      | value child tail => exact ih _ lt child tail
      | block body tail => exact .block body tail
    cases path with
    | here => exact .lookup ok rfl (ok.lookup hc gap bad)
    | down edge rest =>
      by_cases branch : ∃ x xs, kind = .match_ x xs
      · obtain ⟨x,xs,rfl⟩ := branch
        obtain ⟨depth,child⟩ := MatchSlot.source (act := false) edge
        cases depth
        rcases child with ⟨_,rfl⟩ | ⟨_,_,_,_,hit,rfl⟩
        · exact ih _ (Nat.lt_succ_self _) ok.scrutinee.1 rest
        obtain ⟨_,_,read,visit⟩ := ok.arm hit
        exact .arm hit read visit ok rest
      by_cases form : ValueOperands.Form kind
      · cases form with
        | digits =>
          obtain ⟨_,h⟩ := Operand.edgeOf .digits edge
          cases h
        | index => exact False.elim (pair .index)
        | range => exact False.elim (pair .range)
        | binary other => exact False.elim (pair (.binary other))
        | projection | unary =>
          obtain ⟨_,_,lt,hit,tail⟩ :=
            Operand.Single.step (by constructor) ok (.down edge rest) gap
          exact ih _ lt hit tail
      by_cases member : ∃ l r, kind = .binary .in_ l r
      · obtain ⟨l,r,rfl⟩ := member
        exact memberChild ok edge rest gap fun lt hit tail => ih _ lt hit tail
      by_cases literal : ∃ a : CollectionLiteral, kind = a.kind
      · obtain ⟨rfl,_,rfl,entry⟩ := CollectionLiteral.fromEdge literal edge
        obtain ⟨_,_,item,tail⟩ := CollectionLiteral.itemRecording ok entry rest gap
        exact ih _ (Nat.lt_succ_self _) item tail
      exact .child ok (fun x xs eq => branch ⟨x,xs,eq⟩) form
        (fun l r eq => member ⟨l,r,eq⟩) (fun a eq => literal ⟨a,eq⟩) conditional edge rest

end ValueRecording

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
