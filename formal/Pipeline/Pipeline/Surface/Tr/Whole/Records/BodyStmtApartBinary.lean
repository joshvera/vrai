import Pipeline.Surface.Tr.Whole.Records.BodyExprRuns
import Pipeline.Surface.Tr.Whole.Records.BodyStmtApartMatch

/-! F0019, #440. A flattened binary chain visits only operands of the
original tree, including when the checker takes an uncoerced probe. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
open _root_.Surface
open BodyLimits.Occurrence Sites
open BodyHistory (bindRun)
variable {r : Slot} {d : Nat}

set_option maxHeartbeats 1600000 in
theorem expectedTables {e v w a t u}
    (expected : (Check.expectedV e v w).run a = .ok (u,t)) :
    t.resAt = a.resAt ∧ t.monoRes = a.monoRes := by
  cases w with
  | none => cases expected; exact ⟨rfl,rfl⟩
  | some ty =>
    have ok := (BodyExpr.expectedResult expected).1 ty rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at expected
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at expected
    split at expected <;> split at expected <;> (try split at expected)
    all_goals try solve | cases expected
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun expected
      cases get
      repeat' first | solve | cases final; exact ⟨rfl,rfl⟩
                    | split at final

theorem Safe.expectedV e v w : Safe r (Check.expectedV e v w) := by
  intro s t a run hit
  unfold Slot.hit at hit
  rw [(expectedTables run).2] at hit
  exact hit

theorem Safe.pairCheckedV l v pos : Safe r (Check.pairCheckedV l v pos) := by
  unfold Check.pairCheckedV
  check_apart

theorem Safe.binaryValuesAt d op l v pos : Safe r (Check.binaryValuesAt d op l v pos) := by
  cases d <;> rw [Check.binaryValuesAt.eq_def] <;> dsimp only <;> check_apart

theorem operands {sp op x y pos} (room : Clear sp (.expr (.mk (.binary op x y) pos))) :
    Clear sp (.expr x) ∧ Clear sp (.expr y) := by
  obtain ⟨n,h⟩ := room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := h; contradiction
  | succ n =>
    rw [visit.eq_def] at h
    obtain ⟨a,b⟩ := (h.split mark (AtLeast.seq node node)).2.split node node
    exact ⟨⟨n,a⟩,⟨n,b⟩⟩

private theorem chainAux {sp} (op : BinaryOp) (x : Expr) (tail : List (Expr × Span)) (room : Clear sp (.expr x))
    (items : ∀ i ∈ tail, Clear sp (.expr i.1)) :
    Clear sp (.expr (Check.chain.go op x tail).1) ∧
    ∀ i ∈ (Check.chain.go op x tail).2, Clear sp (.expr i.1) := by
  induction x, tail using Check.chain.go.induct op
  all_goals rw [Check.chain.go.eq_def]
  case case1 eq ih =>
    simp only [eq,↓reduceIte]
    obtain ⟨l,u⟩ := operands room
    exact ih l (List.forall_mem_cons.mpr ⟨u,items⟩)
  case case2 ne =>
    simp only [ne]
    exact ⟨room,items⟩
  case case3 no =>
    split
    · exact False.elim (no _ _ _ _ rfl)
    · exact ⟨room,items⟩

theorem chain {sp op x y pos} (left : Clear sp (.expr x)) (right : Clear sp (.expr y)) :
    Clear sp (.expr (Check.chain op x y pos).1) ∧
    ∀ i ∈ (Check.chain op x y pos).2, Clear sp (.expr i.1) :=
  chainAux op x [(y,pos)] left (by simpa using right)

theorem Bodies.prev (b : Bodies r (d+1)) : Bodies r d :=
  fun _ lt => b _ (Nat.lt_succ_of_lt lt)

theorem Bodies.probe {x w} (b : Bodies r d) (room : Clear r.sp (.expr x)) :
    Safe r (Check.exprInnerAt d x w) := by
  cases d with
  | zero => rw [Check.exprInnerAt.eq_def]; exact failure
  | succ d => exact inner (b d (Nat.lt_succ_self _) x w room)

theorem pairRhs {x l} (b : Bodies r d) (room : Clear r.sp (.expr x)) :
    Safe r (Check.pairRhsAt d l x) := by
  cases d with
  | zero => rw [Check.pairRhsAt.eq_def]; exact failure
  | succ d =>
    rw [Check.pairRhsAt.eq_def]
    exact seq (b.prev.probe room) fun _ => Safe.pairCheckedV _ _ _

theorem pair {x y} (values : Values r d) (b : Bodies r d)
    (left : Clear r.sp (.expr x)) (right : Clear r.sp (.expr y)) :
    Safe r (Check.pairAt d x y) := by
  cases d with
  | zero => rw [Check.pairAt.eq_def]; exact failure
  | succ d =>
    have l : ∀ w, Safe r (Check.exprAt d x w) := fun _ => values.prev.here _ _ left
    have u := values.prev.here y none right
    have rhs : ∀ a, Safe r (Check.pairRhsAt d a y) := fun _ => pairRhs b.prev right
    rw [Check.pairAt.eq_def]
    dsimp only
    check_apart

theorem defaultBinary {op x y w pos} (values : Values r d) (b : Bodies r d)
    (left : Clear r.sp (.expr x)) (right : Clear r.sp (.expr y)) :
    Safe r (Check.defaultBinaryAt d op x y w pos) := by
  cases d with
  | zero => rw [Check.defaultBinaryAt.eq_def]; exact failure
  | succ d =>
    have l : ∀ w, Safe r (Check.exprAt d x w) := fun _ => values.prev.here _ _ left
    have u : ∀ w, Safe r (Check.exprAt d y w) := fun _ => values.prev.here _ _ right
    have p := pair values.prev b.prev left right
    rw [Check.defaultBinaryAt.eq_def]
    dsimp only
    check_apart

theorem typedChain {op x y w pos} (values : Values r d) (b : Bodies r d)
    (left : Clear r.sp (.expr x)) (right : Clear r.sp (.expr y)) :
    Safe r (Check.typedChainAt d op x y w pos) := by
  cases d with
  | zero => rw [Check.typedChainAt.eq_def]; exact failure
  | succ d =>
    have parts := chain (op := op) (pos := pos) left right
    rw [Check.typedChainAt.eq_def]
    dsimp only
    generalize Check.chain op x y pos = q at parts ⊢
    have h : Clear r.sp (.expr q.2.head!.1) := by
      obtain ⟨a,_|⟨v,s⟩,xs⟩ := q
      · exact defaultClear _
      · exact parts.2 _ (.head _)
    have l : ∀ w, Safe r (Check.exprAt d q.1 w) := fun _ => values.prev.here _ _ parts.1
    have u : ∀ w, Safe r (Check.exprAt d q.2.head!.1 w) := fun _ => values.prev.here _ _ h
    have p := pair values.prev b.prev parts.1 h
    have rhs : ∀ i ∈ q.2.tail, ∀ a, Safe r (Check.pairRhsAt d a i.1) :=
      fun i m _ => pairRhs b.prev (parts.2 i (List.mem_of_mem_tail m))
    have item : ∀ i ∈ q.2.tail, ∀ w, Safe r (Check.exprAt d i.1 w) :=
      fun i m _ => values.prev.here _ _ (parts.2 i (List.mem_of_mem_tail m))
    check_apart

set_option maxHeartbeats 1200000 in
theorem binary {op x y pos w} (values : Values r d) (b : Bodies r d)
    (room : Clear r.sp (.expr (.mk (.binary op x y) pos))) :
    Safe r (Check.binaryAt d op x y w pos) := by
  cases d with
  | zero => rw [Check.binaryAt.eq_def]; exact failure
  | succ d =>
    obtain ⟨left,right⟩ := operands room
    have parts := chain (op := op) (pos := pos) left right
    have first : ∀ w, Safe r (Check.exprAt d (Check.chain op x y pos).1 w) :=
      fun _ => values.prev.here _ _ parts.1
    have next : ∀ i ∈ (Check.chain op x y pos).2, ∀ w, Safe r (Check.exprAt d i.1 w) :=
      fun i m _ => values.prev.here _ _ (parts.2 i m)
    have l : ∀ w, Safe r (Check.exprAt d x w) := fun _ => values.prev.here _ _ left
    have u : ∀ w, Safe r (Check.exprAt d y w) := fun _ => values.prev.here _ _ right
    have test : ∀ w, Safe r (Check.exprInnerAt d x w) := fun _ => b.prev.probe left
    have plain := defaultBinary (op := op) (w := w) (pos := pos) values.prev b.prev left right
    have typed := typedChain (op := op) (w := w) (pos := pos) values.prev b.prev left right
    rw [Check.binaryAt.eq_def]
    dsimp only
    check_apart

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
