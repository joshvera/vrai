import Pipeline.Surface.Tr.Whole.Records.BodyEndpointExprWrite

/-! F0019, #440. Locate the first ordinary type write in an operand
check. A folded left prefix has no expression wrapper. Its operands
can still write, including a sibling checked only for its raw type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory Operand
open _root_.Surface.Check (St V)
open BodyHistory.Index (extent)
open StatementSlot (Position Spine Slice Pieces)

variable {b a m z : St} {u d i : Nat} {s t : Span} {e l r x y : Expr}
  {op : BinaryOp} {flat : Prop} {w : Option Check.Ty} {p q v : V}

/-- A real child interval, with the expected type at its own entry
and the empty and occupied ends of the watched slot. -/
def ChildWrite (u : Nat) (t : Span) (b z : St) (e x : Expr) : Prop :=
  ∃ a m d w, Slice b z e a m x ∧ Index.Good (extent a) w ∧
    ValueRun d a x w m ∧ Written u t a m

theorem ChildWrite.under (child : ChildWrite u t a m x y) (part : Slice b z e a m x) :
    ChildWrite u t b z e y := by
  obtain ⟨_,_,_,_,inside,good,run,hit⟩ := child
  exact ⟨_,_,_,_,part.trans inside,good,run,hit⟩

private theorem full (part : Slice b z e a m x)
    (run : (Check.exprAt d x w).run a = .ok (v,m))
    (good : Index.Good (extent a) w) (hit : Written u t a m) : ChildWrite u t b z e x := by
  obtain ⟨_,visit⟩ := ValueRun.full run
  exact ⟨_,_,_,_,part,good,visit,hit⟩

private theorem valueInterval (run : ValueRun d b x w z) (good : Index.Good (extent b) w) :
    Interval b z x := by
  obtain ⟨_,check | check⟩ := run
  · exact interval check good
  exact intrinsicInterval check good

theorem Written.singleInput {kind} (hit : Written u t b z) (valid : Valid b)
    (form : Single kind x)
    (body : (Check.exprBodyAt (d+1) (.mk kind s) w).run b = .ok (v,z)) :
    ChildWrite u t b z (.mk kind s) x := by
  rcases form.schedule body with ⟨_,run⟩ | ⟨rfl,_⟩
  · exact full (Slice.single form valid) run Index.Good.none hit
  exact (hit.changed rfl).elim

/-- The first visit may be the domain of a membership test, or the
intrinsic probe of the element. Cut in checker order, retaining both
slots in the source expression's original coordinate system. -/
theorem Written.orderedPair (hit : Written u t b z) (valid : Valid b)
    (order : Pair x y e ∨ Pair y x e)
    (first : ValueRun d b x w a) (good : Index.Good (extent b) w)
    {dest} (last : ValueRun i a y dest z) (want : Index.Good (extent a) dest) :
    ChildWrite u t b z e x ∨ ChildWrite u t b z e y := by
  have parts : Slice b z e b a x ∧ Slice b z e a z y := by
    rcases order with forward | reverse
    · exact Slice.sibling forward valid (valueInterval first good) (valueInterval last want)
    exact (Slice.reverse reverse valid (valueInterval first good) (valueInterval last want)).symm
  rcases hit.cut a with early | late
  · exact .inl ⟨_,_,_,_,parts.1,good,first,early⟩
  exact .inr ⟨_,_,_,_,parts.2,want,last,late⟩

/-- Cut at the actual left exit. The right visit can be full or intrinsic. -/
theorem Written.joined (hit : Written u t b z) (valid : Valid b) (pair : Pair l r e)
    (left : (Check.exprAt d l w).run b = .ok (v,a)) (good : Index.Good (extent b) w)
    {dest} (right : ValueRun i a r dest z) (want : Index.Good (extent a) dest) :
    ChildWrite u t b z e l ∨ ChildWrite u t b z e r := by
  obtain ⟨_,first⟩ := ValueRun.full left
  exact hit.orderedPair valid (.inl pair) first good right want

theorem Written.indexInputs (hit : Written u t b z) (valid : Valid b)
    (body : (Check.exprBodyAt (d+1) (.mk (.index l r) s) w).run b = .ok (v,z)) :
    ChildWrite u t b z (.mk (.index l r) s) l ∨
    ChildWrite u t b z (.mk (.index l r) s) r := by
  obtain ⟨_,_,_,_,base,domain,key⟩ := BodyExpr.indexRun body
  obtain ⟨_,right⟩ := ValueRun.full key
  exact hit.joined valid .index base Index.Good.none right (indexExpected valid base domain)

theorem Written.rangeInputs {closed} (hit : Written u t b z) (valid : Valid b)
    (body : (Check.exprBodyAt (d+1) (.mk (.range l r closed) s) w).run b = .ok (v,z)) :
    ChildWrite u t b z (.mk (.range l r closed) s) l ∨
    ChildWrite u t b z (.mk (.range l r closed) s) r := by
  obtain ⟨_,_,_,lo,hi⟩ := rangeVisits body
  obtain ⟨_,right⟩ := ValueRun.full hi
  exact hit.joined valid .range lo (Index.Good.some (Index.Nominal.scalar trivial))
    right (Index.Good.some (Index.Nominal.scalar trivial))

/-- Pair inference may visit the right operand first. The context
queries and compatibility test cannot be the source of the slot. -/
theorem Written.pair (hit : Written u t b z) (valid : Valid b)
    (order : Pieces.Order l r b z) :
    ChildWrite u t b z (.mk (.binary op l r) s) l ∨
    ChildWrite u t b z (.mk (.binary op l r) s) r := by
  induction order with
  | context probe _ ih =>
    cases BodyExpr.contextState probe
    exact ih hit valid
  | checked _ post ih =>
    cases EndpointRegion.pairState post
    exact ih hit valid
  | @reversed d b a z v p w rhs lhs dest =>
    have good : Index.Good (extent a) w := by
      rcases dest with rfl | rfl
      · exact Index.Good.none
      exact Index.Good.some (((Index.step d).exprAt _ _ Index.Good.none
        (Index.Extent.refl _) valid rhs).2.2 : Index.Good (extent a) v.ty)
    obtain ⟨_,first⟩ := ValueRun.full rhs
    obtain ⟨_,last⟩ := ValueRun.full lhs
    exact (hit.orderedPair valid (.inr .binary) first Index.Good.none last good).symm
  | @sibling d b a z v out lhs rhs =>
    have base := ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) valid lhs).2.2
    obtain ⟨_,_,right,want⟩ := EndpointRegion.intrinsicRight base rhs
    exact hit.joined valid .binary lhs Index.Good.none right want

theorem Written.membership (hit : Written u t b z) (valid : Valid b)
    (body : (Check.exprBodyAt (d+1) (.mk (.binary .in_ l r) s) w).run b = .ok (v,z)) :
    ChildWrite u t b z (.mk (.binary .in_ l r) s) l ∨
    ChildWrite u t b z (.mk (.binary .in_ l r) s) r := by
  have order := StatementSlot.MemberOrder.checked valid body
  clear body
  induction order with
  | context check _ ih =>
    cases BodyExpr.contextState check
    exact ih hit valid
  | forward lhs rhs first last =>
    obtain ⟨_,right⟩ := ValueRun.full rhs
    exact hit.joined valid .binary lhs first right last
  | reverse rhs lhs want =>
    obtain ⟨_,first⟩ := ValueRun.full rhs
    obtain ⟨_,last⟩ := ValueRun.full lhs
    exact (hit.orderedPair valid (.inr .binary) first Index.Good.none last want).symm
  | @probe b a z v p d w dest lhs rhs first last =>
    cases d with
    | zero => rw [Check.exprInnerAt] at lhs; contradiction
    | succ =>
      obtain ⟨_,right⟩ := ValueRun.full rhs
      exact hit.orderedPair valid (.inl .binary) ⟨_,.inr lhs⟩ first right last

open BodyExpr.Lexical in
private theorem binaryState (run : (Check.binaryValuesAt d op p q s).run b = .ok (v,z)) :
    z = b := by
  have read : Keeps (· = b) (Check.binaryValuesAt d op p q s) := by
    rw [Check.binaryValuesAt.eq_def]
    dsimp only
    repeat' first
      | apply ret
      | apply BodyExpr.Lexical.failure
      | apply either
      | solve
        | intro st _ val last h
          obtain ⟨_,_,_,bad⟩ := bindRun h
          contradiction
      | refine seq ?_ (fun _ => ?_)
      | split
  exact read rfl run

theorem Written.defaultPair (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w)
    (run : (Check.defaultBinaryAt d op l r w s).run b = .ok (v,z)) :
    ChildWrite u t b z (.mk (.binary op l r) s) l ∨
    ChildWrite u t b z (.mk (.binary op l r) s) r := by
  cases d with
  | zero => rw [Check.defaultBinaryAt] at run; contradiction
  | succ i =>
    rw [Check.defaultBinaryAt.eq_def] at run
    dsimp only at run
    rcases Pieces.branch run with run | run
    · obtain ⟨base,mid,lhs,rest⟩ := bindRun run
      obtain ⟨_,_,rhs,rest⟩ := bindRun rest
      obtain ⟨_,_,done,post⟩ := bindRun rest
      cases done
      cases binaryState post
      have left := Index.Good.optionMap (f := Check.operandTy op) good (fun _ h => Index.Good.operand h)
      have ty : Index.Good (extent mid) base.ty :=
        ((Index.step i).exprAt _ _ left (Index.Extent.refl _) valid lhs).2.2
      obtain ⟨_,right⟩ := ValueRun.full rhs
      exact hit.joined valid .binary lhs left right (Index.Good.some (Index.Good.operand ty))
    obtain ⟨_,_,check,post⟩ := bindRun run
    cases binaryState post
    exact hit.pair valid (Pieces.orderOf check)

/-- At each join the right operand has its own visit, even when
its root uses the same operator. Only the left side is flattened. -/
theorem Written.spine (hit : Written u t b z) (valid : Valid b)
    (tree : Spine flat op d i b e z) (branch : i ≠ d)
    (shape : e = .mk (.binary op l r) s) :
    ∃ x, Position flat op l r x ∧ ChildWrite u t b z e x := by
  induction tree generalizing l r s with
  | atom => contradiction
  | @step k left right sp b a z w v join prev run good ih =>
    cases shape
    obtain ⟨lo,hi⟩ := Slice.sibling (.binary (op := op) (sp := sp)) valid
      (intervalSpine prev.visits) (interval run good)
    rcases hit.cut a with early | late
    · by_cases first : k = d
      · subst k
        cases prev with
        | atom stop lhs want => exact ⟨_,.first stop,full lo lhs want early⟩
      obtain ⟨_,_,_,rfl⟩ := prev.top first
      obtain ⟨_,pos,child⟩ := ih early valid first rfl
      exact ⟨_,.prior (join first) pos,child.under lo⟩
    exact ⟨_,.last,full hi run good late⟩

/-- Conjunction and disjunction skip same-operator left prefixes.
Implication checks even a nested implication as its own operand. -/
theorem Written.logical (hit : Written u t b z) (valid : Valid b) (logic : BodyExpr.Logical op)
    (body : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) w).run b = .ok (v,z)) :
    ∃ x, Position (op ≠ .implies) op l r x ∧ ChildWrite u t b z (.mk (.binary op l r) s) x := by
  obtain ⟨_,_,_,tree⟩ := BodyExpr.logicRun logic body
  exact hit.spine valid (Spine.logical tree) (by omega) rfl

private theorem operandVisit {pair}
    (base : Index.Good (extent a) p)
    (rhs : (Chain.operand d op w p r).run a = .ok (pair,z)) :
    ∃ i dest, ValueRun i a r dest z ∧ Index.Good (extent a) dest := by
  unfold Chain.operand at rhs
  split at rhs
  · obtain ⟨_,_,check,done⟩ := bindRun rhs
    cases done
    obtain ⟨_,right⟩ := ValueRun.full check
    exact ⟨_,_,right,Index.Good.some (Index.Good.operand (Index.Good.val base))⟩
  exact EndpointRegion.intrinsicRight base rhs

private theorem firstPair (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w) (single : ∀ x y sp, l ≠ .mk (.binary op x y) sp)
    (run : (Check.defaultBinaryAt d op l r w s).run b = .ok (v,z)) :
    ∃ x, Position True op l r x ∧ ChildWrite u t b z (.mk (.binary op l r) s) x := by
  rcases hit.defaultPair valid good run with left | right
  · exact ⟨_,.first (fun _ => single),left⟩
  exact ⟨_,.last,right⟩

/-- Typed folds such as subtraction keep the same checker depth
while peeling prefixes. Recurse on the left syntax instead. -/
theorem Written.typedChain (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w) (kind : Chain.Typed op)
    (run : (Check.typedChainAt (d+1) op l r w s).run b = .ok (v,z)) :
    ∃ x, Position True op l r x ∧ ChildWrite u t b z (.mk (.binary op l r) s) x := by
  let tail : List (Expr × Span) := []
  induction l, tail using Check.chain.go.induct op generalizing r s v z with
  | case1 tail op' x y sp same ih =>
    have eq : op' = op := by cases op' <;> cases op <;> first | rfl | contradiction
    subst op'
    obtain ⟨a,acc,_,_,lhs,rhs,post⟩ := Chain.peel run
    cases binaryState post
    have idx := (Index.step (d+1)).typedChainAt op x y w sp good
    have base := (idx (Index.Extent.refl _) valid lhs).2.2
    obtain ⟨_,_,right,want⟩ := operandVisit base rhs
    have first : Interval b a (.mk (.binary op x y) sp) := by
      refine ⟨((Pass.step (d+1)).typedChainAt _ _ _ _ _).progress lhs,
        fun h => (idx (Index.Extent.refl _) h lhs).2.1,?_⟩
      intro k safe state
      have kids : Slots.Good k x ∧ Slots.Good k y := safe.decompose.2
      exact ((Slots.step (d+1)).typedChainAt _ _ _ _ _ kids.1 kids.2 state lhs).1
    obtain ⟨lo,hi⟩ := Slice.sibling (.binary (op := op) (sp := s)) valid first
      (valueInterval right want)
    rcases hit.cut a with early | late
    · obtain ⟨_,pos,child⟩ := ih early lhs
      exact ⟨_,.prior trivial pos,child.under lo⟩
    exact ⟨_,.last,_,_,_,_,hi,want,right,late⟩
  | case2 tail op' x y sp other =>
    have single : ∀ a b loc, Expr.mk (.binary op' x y) sp ≠ .mk (.binary op a b) loc := by
      intro a b loc eq
      cases eq
      apply other
      cases op <;> rfl
    rw [Chain.first kind single] at run
    exact firstPair hit valid good single run
  | case3 x tail other =>
    rw [Chain.first kind (other op)] at run
    exact firstPair hit valid good (other op) run

/-- A successful arithmetic body can first fill the watched slot
only inside a checked operand, never at a skipped accumulator. -/
theorem Written.arithmetic (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w) (kind : IntegerOp op)
    (body : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) w).run b = .ok (v,z)) :
    ∃ x, Position True op l r x ∧ ChildWrite u t b z (.mk (.binary op l r) s) x := by
  cases kind with
  | sub =>
    obtain ⟨_,run⟩ := Chain.checked .sub body
    exact hit.typedChain valid good .sub run
  | arithmetic arith =>
    cases same : BodyExpr.sameLeft op l with
    | true =>
      obtain ⟨_,_,either⟩ := BodyExpr.arithmeticRun arith body
      rcases either with ⟨no,_⟩ | ⟨_,_,_,tree⟩
      · exact (no same).elim
      exact hit.spine valid (Spine.arithmetic tree) (by omega) rfl
    | false =>
      have direct : Direct op l := by cases arith <;> exact same
      obtain ⟨_,run⟩ := direct.defaultRun body
      refine firstPair hit valid good ?_ run
      intro x y sp eq
      rw [eq] at same
      cases op <;> contradiction

/-- Use the checker families to describe when the left operand can
itself be a skipped accumulator. Implication always visits both sides. -/
def Flattens (op : BinaryOp) : Prop :=
  BodyExpr.Arithmetic op ∨ Chain.Typed op ∨ (BodyExpr.Logical op ∧ op ≠ .implies)

private theorem directStop (direct : Direct op l) (flat : Flattens op) :
    ∀ x y sp, l ≠ .mk (.binary op x y) sp := by
  rintro x y sp rfl
  rcases flat with arith | typed | ⟨logic,_⟩
  · cases arith <;> contradiction
  · cases typed <;> contradiction
  · rcases logic with rfl | rfl | rfl <;> contradiction

/-- Locate a real visit for every operator. Neither the operator
classification nor the selected position is a caller premise. -/
theorem Written.binary (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) w).run b = .ok (v,z)) :
    ∃ x, Position (Flattens op) op l r x ∧ ChildWrite u t b z (.mk (.binary op l r) s) x := by
  by_cases member : op = .in_
  · subst op
    rcases hit.membership valid body with left | right
    · refine ⟨_,.first ?_,left⟩
      rintro (arith | typed | ⟨logic,_⟩)
      · cases arith
      · cases typed
      · rcases logic with h | h | h <;> contradiction
    exact ⟨_,.last,right⟩
  cases ValueRecording.Paired.binary (l := l) (r := r) member with
  | logic logic =>
    have eq : Flattens op = (op ≠ .implies) := by
      apply propext
      refine ⟨?_,fun h => .inr (.inr ⟨logic,h⟩)⟩
      rintro (arith | typed | ⟨_,h⟩) rfl
      · cases arith
      · cases typed
      · exact h rfl
    rw [eq]
    exact hit.logical valid logic body
  | arithmetic kind _ =>
    rw [eq_true (show Flattens op from .inl kind)]
    exact hit.arithmetic valid good (.arithmetic kind) body
  | chain kind =>
    rw [eq_true (show Flattens op from .inr (.inl kind))]
    obtain ⟨_,run⟩ := Chain.checked kind body
    exact hit.typedChain valid good kind run
  | direct ordinary =>
    obtain ⟨_,run⟩ := ordinary.defaultRun body
    rcases hit.defaultPair valid good run with left | right
    · exact ⟨_,.first (directStop ordinary),left⟩
    exact ⟨_,.last,right⟩

theorem ChildWrite.finish (child : ChildWrite u t b a e x) (run : ValueRun d b e w z)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,a)) : ChildWrite u t b z e x := by
  obtain ⟨_,_,_,_,part,good,visit,hit⟩ := child
  exact ⟨_,_,_,_,part.finish run body,good,visit,hit⟩

/-- At a full or intrinsic check, either the wrapper recorded the
first type or a strictly smaller operand did. Keep the original
parent exit in the slice even when expectedV narrowed the result. -/
theorem Written.binaryValue (hit : Written u t b z) (valid : Valid b)
    (good : Index.Good (extent b) w) (run : ValueRun d b (.mk (.binary op l r) s) w z) :
    (∃ raw a m, (Check.exprBodyAt d (.mk (.binary op l r) s) w).run b = .ok (raw,a) ∧
      (Check.exprInnerAt (d+1) (.mk (.binary op l r) s) w).run b = .ok (raw,m) ∧
      RootWrite u t b a m (.mk (.binary op l r) s) raw) ∨
    ∃ x, Position (Flattens op) op l r x ∧ sizeOf x < sizeOf (Expr.mk (.binary op l r) s) ∧
      ChildWrite u t b z (.mk (.binary op l r) s) x := by
  obtain ⟨_,_,_,body,inner,_,child | root⟩ := hit.value run
  · cases d with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ =>
      obtain ⟨_,pos,write⟩ := child.binary valid good body
      exact .inr ⟨_,pos,pos.smaller,write.finish run body⟩
  exact .inl ⟨_,_,_,body,inner,root⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
