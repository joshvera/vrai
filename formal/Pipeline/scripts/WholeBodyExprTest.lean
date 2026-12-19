import Lean.CoreM
import Pipeline.Surface.Tr.Whole.Records.BodyExprAddress
import Pipeline.Surface.Tr.Whole.Records.BodyExprEnclosed
import Pipeline.Surface.Tr.Whole.Records.BodyExprNested
import Pipeline.Surface.Tr.Whole.Records.BodyExprActionSlots
import Pipeline.Surface.Tr.Whole.Records.BodyExprDispatch
import Pipeline.Surface.Tr.Whole.Records.BodyExprResolution
import Pipeline.Surface.Tr.Whole.Records.BodyExprShort
import Pipeline.Surface.Tr.Whole.Records.BodyExprArmNames
import Pipeline.Surface.Tr.Whole.Records.BodyExprIndices
import Pipeline.Surface.Tr.Whole.Records.BodyExprInline
import Pipeline.Surface.Tr.Whole.Records.BodyExprGetterOwner
import Pipeline.Surface.Tr.Whole.Records.BodyExprReplay
import Pipeline.Surface.Tr.Whole.Records.BodyExprGetter
import Pipeline.Surface.Tr.Whole.Records.BodyExprImmediate
import Pipeline.Surface.Tr.Whole.Records.BodyExprIfRows
import Pipeline.Surface.Tr.Whole.Records.BodyExprVisitEdges
import Pipeline.Surface.Tr.Whole.Records.BodyExprAtoms
import Pipeline.Surface.Tr.Whole.Records.BodyExprConstantReplay
import Lean.Util.CollectAxioms
import SpockIR.Eval
import Pipeline.Surface.Tr.Whole.Records.BodyExpr
import Pipeline.Surface.Tr.Whole.Records.BodyExprDigits
import Pipeline.Surface.Tr.Whole.Records.BodyExprMatch

/-! Keep the proved parts of the expression induction independent of
the local, incomplete case split. -/
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr

-- The guard can read a tuple returned by a flattened conditional.
-- Neither wrapper is the conditional's own statement boundary.
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem projectedJoinVacant {g model st} {rs : BodyLimits.RequestRoots st}
    {c : Cx} {d b w test arm other rows sites last} {p q r t : Span}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (pos : Boundary rs c d b (.mk (.unary .not
      (.mk (.component (.mk (.if_ test arm (some other)) p) 0 q) r)) t) w)
    (chain : IfChain other rows sites last) :
    ∀ s ∈ sites.toList, c.wantAtRec c.unit s = none := by
  have neg := (pos.coverJoins history selected).descend fun op =>
    op.unary (by intro bad; contradiction)
  exact (neg.descend fun op => op.component).vacant chain

-- The selected endpoint is inside a container which can be checked
-- before the element. Both orders preserve all nested join destinations.
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem memberBoundJoinVacant {g model st} {rs : BodyLimits.RequestRoots st}
    {c : Cx} {d b w x lo inc test arm other rows sites last} {p q r : Span}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (pos : Boundary rs c d b (.mk (.binary .in_ x
      (.mk (.range lo (.mk (.if_ test arm (some other)) p) inc) q)) r) w)
    (chain : IfChain other rows sites last) :
    ∀ s ∈ sites.toList, c.wantAtRec c.unit s = none := by
  have container := (pos.coverJoins history selected).descend fun op => JoinOperand.member (.inr op)
  exact (container.descend fun op => JoinOperand.range (.inr op)).vacant chain

-- The inner subtraction is a skipped accumulator, so the checked
-- conditional is a leaf of the outer fold, even with no operand hint.
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem typedLeafJoinVacant {g model st} {rs : BodyLimits.RequestRoots st}
    {c : Cx} {d b w x y test arm other rows sites last} {p q r : Span}
    (history : BodyHistory.History g model st) (selected : BodyLimits.roots st = .ok rs)
    (pos : Boundary rs c d b (.mk (.binary .sub
      (.mk (.binary .sub x (.mk (.if_ test arm (some other)) p)) q) y) r) w)
    (chain : IfChain other rows sites last) :
    ∀ s ∈ sites.toList, c.wantAtRec c.unit s = none := by
  have flat : Surface.BinaryOp.sub ≠ Surface.BinaryOp.implies := by intro bad; contradiction
  exact ((pos.coverJoins history selected).descend fun op =>
    JoinSpine.typed .sub (.extend flat (.inl (.extend flat (.inr op))))).vacant chain

-- Both range forms are collection elements. The exclusive upper
-- endpoint is an arithmetic expression and the other range starts below zero.
open Surface Pipeline.Surface.Tr TypedTLA Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem constantRangeList {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d e f g h i j : Span} :
    let upper := Expr.mk (.binary .add (.mk (.int 2) a) (.mk (.int 3) b)) c
    let first := Expr.mk (.range (.mk (.int 1) d) upper false) e
    let lower := Expr.mk (.unary .neg (.mk (.int 1) f)) g
    let second := Expr.mk (.range lower (.mk (.int 4) h) true) i
    ComponentReplay (BodyLayout.PathVisit.home q key item) Φ Γ
      (.mk (.seq [first,second]) j) := by
  intro upper first lower second
  apply ConstantTree.replay
  apply ConstantTree.seq
  intro x mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact .range (.number (.digits .pos))
      (.number (.binary .add (.digits .pos) (.digits .pos)))
  · exact .range (.number (.digits .neg)) (.number (.digits .pos))

-- The first index has a Boolean key. Its value is itself indexed
-- with the integer hint from the sequence domain.
open Surface Pipeline.Surface.Tr TypedTLA Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem constantNestedIndex {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d e f g h : Span} :
    let values := Expr.mk (.seq [.mk (.int 7) a]) b
    let table := Expr.mk (.map [(.mk (.bool true) c,values)]) d
    let row := Expr.mk (.index table (.mk (.bool true) e)) f
    ComponentReplay (BodyLayout.PathVisit.home q key item) Φ Γ
      (.mk (.index row (.mk (.int 0) g)) h) := by
  intro values table row
  apply ConstantTree.replay
  refine .index (.index (.map ?_) (.boolean .literal)) (.number (.digits .pos))
  intro e mem
  simp only [BodyLayout.Operand.entries,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact .boolean .literal
  apply ConstantTree.seq
  intro y member
  obtain rfl := List.mem_singleton.mp member
  exact .number (.digits .pos)

-- Select the second field, then project from the singleton product
-- stored there. The two product layouts erase differently.
open Surface Pipeline.Surface.Tr TypedTLA Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem constantNestedProjection {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d e f g h : Span} :
    let one := Expr.mk (.tuple [.mk (.int 7) a]) b
    let two := Expr.mk (.tuple [.mk (.bool true) c,one]) d
    let selected := Expr.mk (.component two 1 e) f
    ComponentReplay (BodyLayout.PathVisit.home q key item) Φ Γ
      (.mk (.component selected 0 g) h) := by
  intro one two selected
  apply ConstantTree.replay
  refine .component (.component (.tuple ?_))
  intro x mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact .boolean .literal
  apply ConstantTree.tuple
  intro y member
  obtain rfl := List.mem_singleton.mp member
  exact .number (.digits .pos)

-- The operand is outside the Boolean operator-chain induction.
open Surface Pipeline.Surface.Tr TypedTLA Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem constantNotIndex {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d e : Span} :
    let values := Expr.mk (.seq [.mk (.bool false) a]) b
    let selected := Expr.mk (.index values (.mk (.int 0) c)) d
    ComponentReplay (BodyLayout.PathVisit.home q key item) Φ Γ
      (.mk (.unary .not selected) e) := by
  intro values selected
  apply ConstantTree.replay
  refine .invert (.index (.seq ?_) (.number (.digits .pos)))
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  exact .boolean .literal

-- The projection forces the computed path even though its source
-- is a literal and the singleton product erases to that literal.
open Surface Pipeline.Surface.Tr TypedTLA Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem constantMinusProjection {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d e : Span} :
    let values := Expr.mk (.tuple [.mk (.int 4) a]) b
    let selected := Expr.mk (.component values 0 c) d
    ComponentReplay (BodyLayout.PathVisit.home q key item) Φ Γ
      (.mk (.unary .neg selected) e) := by
  intro values selected
  apply ConstantTree.replay
  refine .minus (.component (.tuple ?_))
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  exact .number (.digits .pos)

-- The outer block returns a set, so the inner block must replay
-- its value before the parent selects the expected-type path.
open Surface Pipeline.Surface.Tr TypedTLA Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem constantBlockSet {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d e f : Span} :
    let values := Expr.mk (.set [.mk (.int 1) a]) b
    let inner := Expr.mk (.block (.mk [] values c)) d
    ComponentReplay (BodyLayout.PathVisit.home q key item) Φ Γ
      (.mk (.block (.mk [] inner e)) f) := by
  intro values inner
  apply ConstantTree.replay
  refine .block (.block (.set ?_))
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  exact .number (.digits .pos)

-- A repeated key forces the second value under the guard. Replay
-- supplies translation even though evaluating this map must fail.
open Surface Pipeline.Surface.Tr TypedTLA Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem constantGuardedMap {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d e f g : Span} :
    let first := (Expr.mk (.int 1) a, Expr.mk (.seq [.mk (.bool true) b]) c)
    let second := (Expr.mk (.int 1) d, Expr.mk (.seq [.mk (.bool false) e]) f)
    ComponentReplay (BodyLayout.PathVisit.home q key item) Φ Γ
      (.mk (.map [first,second]) g) := by
  intro first second
  apply ConstantTree.replay
  apply ConstantTree.map
  intro x mem
  simp only [BodyLayout.Operand.entries,first,second,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact .number (.digits .pos)
  · apply ConstantTree.seq
    intro y member
    obtain rfl := List.mem_singleton.mp member
    exact .boolean .literal
  · exact .number (.digits .pos)
  · apply ConstantTree.seq
    intro y member
    obtain rfl := List.mem_singleton.mp member
    exact .boolean .literal

-- An empty set needs its sibling's type. The probe selects index one
-- before the list translator starts at index zero.
open Surface Pipeline.Surface.Tr TypedTLA Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem constantLaterSeed {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d : Span} (st : Surface.Check.St) :
    let empty := Expr.mk (.set []) a
    let seed := Expr.mk (.set [.mk (.bool true) b]) c
    let xs := [empty,seed]
    (seedIndex xs (List.range xs.length)).run st = .ok (some 1,st) ∧
    ComponentReplay (BodyLayout.PathVisit.home q key item) Φ Γ (.mk (.seq xs) d) := by
  intro empty seed xs
  constructor
  · rfl
  apply ConstantTree.replay
  apply ConstantTree.seq
  intro e mem
  simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply ConstantTree.set
    simp
  apply ConstantTree.set
  intro y member
  obtain rfl := List.mem_singleton.mp member
  exact .boolean .literal

-- A flattened arithmetic component lies between a Boolean and a
-- singleton tuple whose signed literal can narrow at its own span.
open Surface Pipeline.Surface.Tr TypedTLA Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem constantNestedTuple {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d e f g h i j : Span} :
    let first := Expr.mk (.binary .add (.mk (.int 1) b) (.mk (.int 2) c)) d
    let sum := Expr.mk (.binary .add first (.mk (.int 3) e)) f
    let last := Expr.mk (.tuple [.mk (.unary .neg (.mk (.int 4) g)) h]) i
    ComponentReplay (BodyLayout.PathVisit.home q key item) Φ Γ
      (.mk (.tuple [.mk (.bool true) a,sum,last]) j) := by
  intro first sum last
  apply ConstantTree.replay
  apply ConstantTree.tuple
  intro x mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact .boolean .literal
  · exact .number (.binary .add (.binary .add (.digits .pos) (.digits .pos)) (.digits .pos))
  · apply ConstantTree.tuple
    intro y member
    obtain rfl := List.mem_singleton.mp member
    exact .number (.digits .neg)

-- The outer addition skips its left wrapper, while the remainder
-- still checks a literal against the width supplied by its right side.
open Surface Pipeline.Surface.Tr TypedTLA in
theorem constantMixedArithmetic {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d e f g : Span} {text : String} :
    let first := Expr.mk (.binary .add (.mk (.bitVec text) a) (.mk (.int 1) b)) c
    let last := Expr.mk (.binary .rem (.mk (.int 2) d) (.mk (.bitVec text) e)) f
    NumberReplay q key item Φ Γ (.mk (.binary .add first last) g) := by
  intro first last
  apply ConstantArithmeticChain.replay
  exact .binary .add (.binary .add .suffix (.digits .pos)) (.binary .rem (.digits .pos) .suffix)

-- The inner equality compares an integer comparison with a Boolean.
-- The outer inequality replays that result against a negated literal.
open Surface Pipeline.Surface.Tr TypedTLA Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem constantBooleanEquality {q : BodyLimits.ScanCx} {key item mark j n depth}
    {Φ : FnTyEnv} {Γ : TyEnv} {a b c d e f g h : Span} :
    let cmp := Expr.mk (.binary .le (.mk (.int 1) a) (.mk (.int 2) b)) c
    let lhs := Expr.mk (.binary .eq cmp (.mk (.bool true) d)) e
    let rhs := Expr.mk (.unary .not (.mk (.bool false) f)) g
    let x := Expr.mk (.binary .ne lhs rhs) h
    let home := BodyLayout.PathVisit.home q key item
    ConstantBoolRun home x .bool → ConstantPairs home x →
    BodyLimits.Failure.visit j home n (.value x) = .ok () →
    Ready n Φ Γ (BodyStmt.Picks.constantCx {q.toCx with met := mark, tempDepth := depth} key item.valueUnit) x .bool := by
  intro cmp lhs rhs x home step pairs scan
  refine ConstantBoolChain.ready (q := q) (key := key) (item := item) rfl ?_ step pairs scan
  exact .equal .ne
    (.equal .eq (.compare (.inr (.inr rfl)) (.digits .pos) (.digits .pos)) .literal)
    (.invert .literal)

-- The two typed operators each skip a left prefix. The right
-- argument must supply the width at both outer operations.
open Surface Pipeline.Surface.Tr TypedTLA in
theorem constantMaskChain {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d e f g h i : Span} {text : String} :
    let first := Expr.mk (.binary .intersect (.mk (.int 3) a) (.mk (.bitVec text) b)) c
    let both := Expr.mk (.binary .intersect first (.mk (.int 2) d)) e
    let merged := Expr.mk (.binary .union both (.mk (.int 1) f)) g
    NumberReplay q key item Φ Γ (.mk (.binary .union merged (.mk (.int 4) h)) i) := by
  intro first both merged
  apply ConstantArithmeticChain.replay
  exact .mask (.inl rfl) (.mask (.inl rfl)
    (.mask (.inr rfl) (.mask (.inr rfl) (.digits .pos) .suffix) (.digits .pos))
    (.digits .pos)) (.digits .pos)

-- The XOR infers its left literal from the right. Both shifts then
-- check their counts against the width of the preceding result.
open Surface Pipeline.Surface.Tr TypedTLA in
theorem constantShiftChain {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d e f g : Span} {text : String} :
    let mixed := Expr.mk (.binary .xor (.mk (.int 1) a) (.mk (.bitVec text) b)) c
    let shifted := Expr.mk (.binary .shl mixed (.mk (.int 2) d)) e
    NumberReplay q key item Φ Γ (.mk (.binary .shr shifted (.mk (.int 1) f)) g) := by
  intro mixed shifted
  apply ConstantArithmeticChain.replay
  exact .bitwise .shr (.bitwise .shl (.bitwise .xor (.digits .pos) .suffix) (.digits .pos))
    (.digits .pos)

-- The first pair obtains its width from the suffix on the right.
-- The next subtraction reuses the accumulator without a prefix slot.
open Surface Pipeline.Surface.Tr TypedTLA in
theorem constantSubtractionChain {q key item} {Φ : FnTyEnv} {Γ : TyEnv}
    {a b c d e : Span} {text : String} :
    let first := Expr.mk (.binary .sub (.mk (.int 9) a) (.mk (.bitVec text) b)) c
    NumberReplay q key item Φ Γ (.mk (.binary .sub first (.mk (.int 2) d)) e) := by
  intro first
  apply ConstantArithmeticChain.replay
  exact .sub (.sub (.digits .pos) .suffix) (.digits .pos)

-- The flattened conjunction contains an integer equality and an
-- ordering whose right operand determines the scalar width.
open Surface Pipeline.Surface.Tr in
theorem constantComparisonChain {a b c d e f g h i : Span} {text : String} :
    let equal := Expr.mk (.binary .eq (.mk (.int 1) a) (.mk (.int 2) b)) c
    let ordered := Expr.mk (.binary .le (.mk (.int 3) d) (.mk (.bitVec text) e)) f
    let both := Expr.mk (.binary .and equal ordered) g
    ConstantBoolChain (.mk (.binary .and both (.mk (.bool true) h)) i) := by
  intro equal ordered both
  exact .binary (.inl rfl)
    (.binary (.inl rfl)
      (.compare (.inr (.inl .eq)) (.digits .pos) (.digits .pos))
      (.compare (.inr (.inr rfl)) (.digits .pos) .suffix))
    .literal

-- A checked match can be the predicate tail. Neither the family
-- inputs nor the lexical extensions carry separate pattern facts.
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem predicateMatchOfCore {st b z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d n Γ c x arms s v}
    (laws : ∀ {step d b ss tail n Γ c}, BodyStmt.StmtReached rs step d b ss tail n Γ c →
      ∀ {cx}, NestedScopes rs c cx → CoreRules rs cx)
    (probe : ∀ {d b e n Γ c u},
      BodyStmt.StmtReached rs true (d+1) b [] e (n+1) Γ c → BodySound.CallForm e →
      (Check.actionCallAt d e).run b = .ok (none,u) →
      Preserves b u ∧ calledAction c e = none)
    (modes : BodySound.Modes) (selected : BodyLimits.roots st = .ok rs)
    (here : BodyStmt.ValueReached rs d (some .bool) b [] (.mk (.match_ x arms) s) v z n Γ c .bool)
    (run : (Check.exprAt d (.mk (.match_ x arms) s) (some .bool)).run b = .ok (v,z)) :
    ∃ t, tr n .empty Γ c (.mk (.match_ x arms) s) = .ok ⟨.bool,t⟩ :=
  BodySound.predicateTail modes (expressionsOfCore laws probe) selected here run

-- A widened term still reads the original range when used directly as self.
open Surface Pipeline.Surface.Tr TypedTLA in
theorem widenedGetterSelf {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {s p : Span} {v : Var}
    (bound : Γ v = some (.range 1 2)) (plain : c.wantAtRec c.unit s = none) :
    let recv : Tm Φ Γ .int := ⟨.var v,.sub (.var bound) (.rangeInt 1 2)⟩
    let body : SBlock := .mk [] (.mk .selfValue s) p
    GetterInline.BodyTerm 2 c recv body (.range 1 2) ∧
      ¬ GetterInline.BodyTerm 2 c recv body .int := by
  intro recv body
  have exactType : GetterInline.bindingType recv = .range 1 2 := by
    simp [GetterInline.bindingType,recv,bound]
  have pass : GetterInline.BodyTerm 2 c recv body (.range 1 2) := by
    apply GetterInline.Tail.ordinary
    rw [exactType]
    exact GetterInline.Tail.selfValue plain
  refine ⟨pass,?_⟩
  obtain ⟨t,ok⟩ := pass
  rintro ⟨u,bad⟩
  rw [ok] at bad
  cases bad

-- Retry installs and reads the declared receiver, even if the outer
-- variable at the same name has a narrower type.
open Surface Pipeline.Surface.Tr TypedTLA in
theorem unpackedGetterSelf {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {s p : Span}
    {key : String} {home : Nat} (plain : ({c with key} : Cx).wantAtRec home s = none) :
    GetterInline.RetryTerm 2 Φ Γ c key home .int .int (.mk [] (.mk .selfValue s) p) := by
  have leaf : GetterInline.Leaf (GetterInline.scope c key home) .int (.mk .selfValue s) .int :=
    .selfValue plain
  exact GetterInline.Tail.retry (leaf.tail [(key,.int,.int)])

open Surface Pipeline.Surface.Tr in
theorem nestedBindingOperand (c : Cx) (b : Check.St) (s p q r t : Span) :
    BindingOperand c b (.mk (.block (.mk [] (.mk (.block (.mk [] (.mk .selfValue s) p)) q) r)) t) :=
  .block rfl (.block rfl (.direct .self))

open Surface Pipeline.Surface.Tr in
theorem storedBindingOperand (c : Cx) (b : Check.St) (s p q r t : Span) (f g : Ident)
    (first : c.resAtRec c.unit f.span = none) (second : c.resAtRec c.unit g.span = none) :
    BindingOperand c b (.mk (.field
      (.mk (.block (.mk [] (.mk (.field (.mk .selfValue s) f) p) q)) r) g) t) :=
  .stored (fun _ _ => .block rfl (.stored (fun _ _ => .direct .self) first)) second

-- The same self on both sides still translates to a conditional.
open Surface Pipeline.Surface.Tr in
theorem conditionalBindingOperand (c : Cx) (b : Check.St) (s p q r t : Span) (test : SExpr) (f : Ident)
    (stored : c.resAtRec c.unit f.span = none) :
    BindingOperand c b (.mk (.field
      (.mk (.if_ test (.mk [] (.mk .selfValue s) p) (some (.mk .selfValue q))) r) f) t) :=
  .stored (fun _ _ => .conditional) stored

-- No binding hypothesis on x, including when x is a call.
open Surface Pipeline.Surface.Tr in
theorem pairBindingOperand (c : Cx) (b : Check.St) (x : SExpr) (s : Span) (f : Ident)
    (stored : c.resAtRec c.unit f.span = none) (layout : storedTypes c x = .ok [.int,.bool]) :
    BindingOperand c b (.mk (.field x f) s) := by
  apply BindingOperand.stored _ stored
  intro σ single
  simp [layout] at single

open Surface Pipeline.Surface.Tr in
theorem tupleBindingOperand (c : Cx) (b : Check.St) (s p q r : Span) (x : SExpr) :
    BindingOperand c b (.mk (.component
      (.mk (.if_ x (.mk [] (.mk .selfValue s) p) (some (.mk .selfValue s))) q) 0 r) r) :=
  .component (fun _ _ => .conditional)

open Surface Pipeline.Surface.Tr in
theorem pairComponentOperand (c : Cx) (b : Check.St) (x : SExpr) (s p : Span)
    (read : c.tyAtRec c.unit x.sp = some (.tuple [.int,.bool])) :
    BindingOperand c b (.mk (.component x 1 p) s) := by
  apply BindingOperand.component
  intro t one
  simp [read] at one

-- A singleton can retain a narrower binding. Both projections of
-- the pair create terms at their selected types.
open Pipeline.Surface.Tr TypedTLA in
theorem widenedGetterFields {Φ : FnTyEnv} {Γ : TyEnv} {v w : Var}
    (one : Γ v = some (.range 1 2)) (two : Γ w = some (.pair (.range 1 2) .bool)) :
    let x : Tm Φ Γ .int := ⟨.var v,.sub (.var one) (.rangeInt 1 2)⟩
    let y : Tm Φ Γ (.pair .int .bool) := ⟨.var w,.sub (.var two) (.pair (.rangeInt 1 2) (.refl _))⟩
    (∃ a, Tm.field [.int] 0 x = .ok ⟨.int,a⟩ ∧ GetterInline.bindingType a = .range 1 2) ∧
    (∃ a, Tm.field [.int,.bool] 0 y = .ok ⟨.int,a⟩ ∧ GetterInline.bindingType a = .int) ∧
    (∃ a, Tm.field [.int,.bool] 1 y = .ok ⟨.bool,a⟩ ∧ GetterInline.bindingType a = .bool) := by
  intro x y
  refine ⟨⟨x,rfl,by simp [GetterInline.bindingType,x,one]⟩,?_,?_⟩
  · have fst : Tm.field [.int,.bool] 0 y = .ok ⟨.int,Tm.fst y⟩ := rfl
    exact ⟨_,fst,GetterInline.bindingType.field fst (by simp)⟩
  · have snd : Tm.field [.int,.bool] 1 y = .ok ⟨.bool,Tm.snd y⟩ := rfl
    exact ⟨_,snd,GetterInline.bindingType.field snd (by simp)⟩

-- A keyed literal may narrow at exactly the protected ordinary address.
-- The intrinsic body returns immediately, so the interval begins at entry.
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
theorem keyedLiteralFrame {b z : Check.St} {i : Nat} {sp : Span} {n : Int} {v : Check.V}
    {name : String} (owner : b.within = some name) (keyed : (b.inMono || b.synthetic) = true)
    (run : (Check.exprAt i (.mk (.int n) sp) (some .nat)).run b = .ok (v,z)) :
    ordinaryPair b.cur sp z = ordinaryPair b.cur sp b := by
  obtain ⟨d,r,u,_,trace⟩ := traceExpr run
  have body := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at body
    simp only [Surface.Expr.k] at body
    cases body
    refine Ordinary.keep (Ordinary.finish (a := ⟨b.cur,none,sp,none,none⟩) trace rfl ?_ .empty)
    right
    intro live
    have bad := live.2
    simp [BodyHistory.Slots.Mode.owner,BodyHistory.Slots.Mode.ofState,keyed,owner] at bad

-- A nested operand at two different enclosing checks uses the same
-- occurrence, even though the boundary can have an expected type.
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
example {st b : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {d i : Nat} {x : Expr} {p s t : Span} {w}
    (root : Boundary rs c (d+3+3) b (.mk (.unary .not (.mk (.component x i p) s)) t) w) :
    Enclosed rs c d b x none :=
  (root.enclosed.unary (by intro h; contradiction)).component

-- A boundary membership records the container even when the scan skips it.
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
example {st b : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {i n : Nat} {l lo hi : Expr} {incl : Bool} {p s : Span} {w j a t u hint}
    (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs c (i+4) b (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) s) w n)
    (root : Boundary rs c (i+4) b (.mk (.binary .in_ l (.mk (.range lo hi incl) p)) s) w)
    (order : MemberOrder i b l (.mk (.range lo hi incl) p) j a t u hint) :
    c.tyAtRec c.unit p = some (.set .int) :=
  VisitSite.rangeRead selected path order (.inl root.enclosed)

-- Equality checks its right sibling through pairRhsAt. The range is
-- one more level down and has no ValuePath of its own.
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
example {st start b z : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {i n : Nat} {first member l lo hi : Expr} {incl : Bool} {p s t : Span} {w}
    {y q r : Check.V} (shape : member = .mk (.binary .in_ l (.mk (.range lo hi incl) p)) t)
    (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs c (i+4+6) start (.mk (.binary .eq first member) s) w n)
    (root : Boundary rs c (i+4+6) start (.mk (.binary .eq first member) s) w)
    (plain : c.wantAtRec c.unit s = none) (order : LeftFirst start first member)
    (lhs : (Check.exprAt (i+4) first none).run start = .ok (y,b))
    (rhs : (Check.pairRhsAt (i+4) y member).run b = .ok ((q,r),z)) :
    c.tyAtRec c.unit p = some (.set .int) := by
  subst member
  have child := VisitPath.compared path (.inl .eq) plain (.left order lhs rhs) (.sibling order lhs)
  rw [Check.pairRhsAt.eq_def] at rhs
  obtain ⟨_,_,inner,_⟩ := BodyHistory.bindRun rhs
  obtain ⟨_,body⟩ := innerRun inner
  obtain ⟨_,_,_,_,_,_,_,depth,checked⟩ := memberRun body
  cases depth
  exact VisitSite.rangeRead selected child checked
    (VisitSite.sibling (.inl root.enclosed) (.inr (.inl (.inl .eq))) order lhs inner)

-- The predicate has no outer statements. The tail of the nested
-- block has a different lexical context from its statement boundary.
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
private theorem nestedLetRange {st b : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {i n : Nat} {Γ : TypedTLA.TyEnv} {name : Ident} {p q s t u block outer : Span}
    {rhs l lo hi : Expr} {e : Expr}
    (shape : e = .mk (.block (.mk [.let_ (.mk (.path ⟨[name],q⟩) p) none rhs s]
      (.mk (.binary .in_ l (.mk (.range lo hi true) t)) u) block)) outer)
    (selected : BodyLimits.roots st = .ok rs)
    (predicate : BodyStmt.StmtReached rs false (i+4+4) b [] e (n+1) Γ c)
    (plain : c.wantAtRec c.unit outer = none) :
    c.bind name.text ≠ c ∧
    (c.bind name.text).tyAtRec c.unit t = some (.set .int) := by
  subst e
  constructor
  · intro eq
    have impossible := congrArg (fun cx : Cx => cx.locals.length) eq
    simp [Cx.bind,Cx.bindVar] at impossible
  have path := VisitPath.predicate predicate
  have root := (Boundary.predicate predicate.path).enclosed
  obtain ⟨_,_,run⟩ := root.checked
  rw [Check.exprAt] at run
  obtain ⟨_,_,inner,_⟩ := BodyHistory.bindRun run
  obtain ⟨_,body⟩ := innerRun inner
  rw [Check.exprBodyAt.eq_def] at body
  simp only [Expr.k] at body
  rw [BodyStmt.blockRun] at body
  obtain ⟨_,_,enter,loop,_⟩ := BodyHistory.scopeRun body
  obtain ⟨_,_,values,_⟩ := BodyHistory.bindRun loop
  obtain ⟨_,head,_⟩ := BodyStmt.valuesCons values
  obtain ⟨_,_,⟨_,v,_,ann,run,_,pat⟩⟩ := BodyStmt.rhsRun head
  cases ann
  obtain ⟨_,_,checked⟩ := predicate.checked
  obtain ⟨history⟩ := BodyHistory.checkedHistory checked
  have start : Frame st b Γ c := ⟨predicate.frame.scope,predicate.finalState,
    predicate.frame.unit,predicate.frame.owner,predicate.frame.recording,
    (predicate.path.indexes history selected).2.1⟩
  have init := VisitPath.blockChild path plain enter
    (.rhs (.direct (by intro _ _ h; contradiction)) rfl)
  have site := ((VisitScan.scans selected predicate.scan c).budgetAt init).1
  obtain ⟨raw,read,compat⟩ := (root.anchored.blockChild (n := n) enter
    (.rhs (.direct (by intro _ _ h; contradiction)) rfl)).bindingRead checked selected (start.entered enter) run
  have slot : c.tyAtRec c.unit rhs.sp = some raw := by
    unfold Cx.checkTy at read
    split at read <;> try contradiction
    cases read
    assumption
  obtain ⟨σ,lay⟩ := siteLayout site slot
  have layout : Pipeline.Surface.Front.lay st Pipeline.Surface.Front.layDepth v.ty = some σ := by
    rw [← predicate.finalState]
    exact (compatibleLayout compat).symm.trans lay
  have next := ((start.entered enter).transport (exprPreserves run)).namedLet path.matchScope pat layout
  have child := VisitPath.blockChild path plain enter (.later (Γ := Γ)
    (Δ := Γ.extend (c.name name.text) σ) (cost := 1) (next := c.bind name.text) head
    (.name (by intro h; contradiction) (by intro h; contradiction) next.scope) .tailValue)
  have tail := root.letTail enter head
  obtain ⟨_,_,checked⟩ := tail.checked
  rw [Check.exprAt] at checked
  obtain ⟨_,_,inside,_⟩ := BodyHistory.bindRun checked
  obtain ⟨_,member⟩ := innerRun inside
  obtain ⟨_,_,_,_,_,_,_,depth,order⟩ := memberRun member
  cases depth
  exact VisitSite.rangeRead selected child order (.inl tail)

-- Two skipped additions, ((x + y) + z) + t. The first prefix is
-- vacant for direct declarations (including synthetic copies) and
-- for queued instances without an omitted formula-shaped source.
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
private theorem doubleAddPrefix {st b : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {d n : Nat} {x y z t : Expr} {p q s : Span} {w}
    (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs c (d+4) b (.mk (.binary .add
      (.mk (.binary .add (.mk (.binary .add x y) p) z) q) t) s) w n)
    (root : Boundary rs c (d+4) b (.mk (.binary .add
      (.mk (.binary .add (.mk (.binary .add x y) p) z) q) t) s) w)
    (separated : b.inMono = false ∨ ¬ Registry.FormulaOverlap c.st c.key c.unit p) :
    BodyStmt.TypeWrite.slot b c.key p = none ∧ c.tyAtRec c.unit p = none ∧
    c.wantAtRec c.unit p = none := by
  have vacant := VisitSite.arithmetic selected path (.inl root.enclosed) .add
    (.left (.here rfl))
  have absent := vacant.untyped fun queued overlap =>
    False.elim ((separated.resolve_left (by simp [queued])) overlap)
  exact ⟨vacant.early,absent,vacant.uncoerced absent⟩

-- Entering a lazy declaration can reset the owner. Both the plain and
-- keyed coverage facts survive the scope and the return to the caller.
open Surface in
private theorem declarationTrace {d u sub x w} :
    Lexical.Keeps CoercionsTyped
      (Check.inDeclaration u sub (Check.scope (Check.exprAt d x w))) :=
  Coercion.Safe.inDeclaration (Coercion.Safe.scope ((Coercion.step d).exprAt x w))

-- The bit-vector membership probe below cannot use the same descent.
open Surface Pipeline.Surface.Tr.Fragment.Whole.Records in
example {b a z : Check.St} {x : Expr} {d : Nat} {v y : Check.V}
    (h : (Check.exprInnerAt d x (some .int)).run b = .ok (v,a))
    (bits : Check.isBv v.ty = true) :
    (Check.exprAt (d+1) x (some .int)).run b ≠ .ok (y,z) := by
  intro full
  rw [Check.exprAt,StateT.run_bind,h,BodyHistory.okBind] at full
  have ok := (expectedResult full).1 .int rfl
  cases eq : v.ty <;> rw [eq] at bits ok <;> contradiction

-- Exercise the direct exit on the checker branch where expectedV fails.
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
example {st b a z : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {d n : Nat} {x r : Expr} {s : Span} {w} {v y : Check.V}
    (selected : BodyLimits.roots st = .ok rs)
    (parent : ValuePath rs c (d+5) b (.mk (.binary .in_ x r) s) w n)
    (outer : Enclosed rs c (d+5) b (.mk (.binary .in_ x r) s) w)
    (plain : c.wantAtRec c.unit s = none) (literal : Check.literalSet r = true)
    (inner : (Check.exprInnerAt (d+1) x (some .int)).run b = .ok (v,a))
    (bits : Check.isBv v.ty = true)
    (rhs : (Check.exprAt (d+1) r (some (.set v.ty))).run a = .ok (y,z)) :
    RetainedSlot c a x.sp :=
  (InnerSite.bitProbe outer literal inner bits).retained selected
    (.probe parent plain (.bits literal inner bits rhs)) inner

-- An inferred chain has no expectedV for its sibling, even after an
-- accumulator prefix. Recover the address at that exact post-state.
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records in
example {st start b a : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    {d n i : Nat} {op : BinaryOp} {x l : Expr} {s : Span} {w} {v y : Check.V}
    (selected : BodyLimits.roots st = .ok rs)
    (parent : ValuePath rs c (i+5) start (.mk (.binary op l x) s) w n)
    (outer : Enclosed rs c (i+5) start (.mk (.binary op l x) s) w)
    (kind : TypedOp op) (plain : c.wantAtRec c.unit s = none)
    (prev : TypedOp.Sibling op w start l x i (d+2) y b)
    (inner : (Check.exprInnerAt (d+1) x (some (Check.siblingTy y.ty))).run b = .ok (v,a)) :
    RetainedSlot c a x.sp :=
  (InnerSite.typedSibling outer kind prev inner).retained selected
    (.typedSibling parent kind plain prev) inner

-- A one-field tuple can hide the direct bit-vector set layout.
open Surface Pipeline.Surface.Tr in
example (a : Check.Ty) (c : Cx) (s w)
    (layout : Pipeline.Surface.Front.lay c.st 999 a = some (TypedTLA.Ty.set (.bv s w)))
    (src : Check.Ty) : Check.needsCoerce src (.tuple [a]) ≠ true := by
  intro need
  refine NoMeetLayout.reject (st := c.st) (n := 1001) (τ := .set (.bv s w)) .bitSet ?_ need
  rw [Pipeline.Surface.Front.lay,Pipeline.Surface.Front.layAll,layout,
    Pipeline.Surface.Front.layAll]
  rfl

open Surface in
example (q : Quant) (bs : List Binder) (b : Block) (sp : Span) :
    Ordinary (.mk (.quant q bs b) sp) ↔ q = .choose ∨ q = .sum := by
  cases q <;> simp [Ordinary,Expr.k]

open Surface in
example (a z : Check.St) (d : Nat) (x y : Ident) (p q : Span) (e f : Expr)
    (info : List Check.Ty × List String)
    (run : (Check.bindersAt d
      [.mk (.mk (.path ⟨[x],p⟩) p) (.in_ e) p, .mk (.mk (.path ⟨[y],q⟩) q) (.in_ f) q]
      true).run a = .ok (info,z)) :
    ∃ k b v t h j, d = k+2 ∧ (Check.exprAt k f none).run b = .ok (v,h) ∧
      (v.ty = .set t ∨ v.ty = .seq t) ∧ (Check.notePat q t).run h = .ok ((),j) ∧
      (Check.bind y.text t).run j = .ok ((),z) := by
  obtain ⟨i,_,_,_,b,rfl,_,_,_,tail⟩ := seqConsRun run
  obtain ⟨t,h,j,w,term,record,bound,done⟩ := tail y q q (.in_ f) q rfl
  change z = w at done
  subst w
  obtain ⟨k,v,rfl,checked,ty⟩ := seqValueDomainRun term
  exact ⟨k,b,v,t,h,j,rfl,checked,ty,record,bound⟩

open Surface Pipeline.Surface.Tr in
example (c : Cx) (visit : Nat → Expr → Prop) (n : Nat) (a b : Binder) (bs : List Binder)
    (x : Expr) (xs : List Expr) (domain : LiteralDomain c a (x::xs))
    (steps : SeqPrefix c visit n (a::b::bs)) :
    1 < n ∧ SeqHead c b ∧ ∀ e ∈ x::xs, visit (n-2) e := by
  obtain ⟨elements,rest⟩ := steps.2.2 x xs domain
  have pos : 0 < n-1 := rest.1
  exact ⟨by omega,rest.2.1,elements⟩

open Surface Pipeline.Surface.Tr in
example (c : Cx) (visit : Nat → Expr → Prop) (pat : Pattern) (p s : Span) (bs : List Binder)
    (first : SeqHead c (.mk pat (.in_ (.mk (.seq []) p)) s)) :
    SeqPrefix c visit 1 (.mk pat (.in_ (.mk (.seq []) p)) s :: bs) := by
  refine ⟨by decide,first,?_⟩
  rintro x xs ⟨_,_,_,_,eq,_⟩
  cases eq

#eval show Lean.CoreM Unit from do
  let proofs := [
    ``innerRun, ``expectedResult, ``traceExpr, ``stepValue, ``traceHead, ``traceSuffixes,
    ``traceBlock, ``checkedExpressions, ``expectedRun, ``boolValue, ``intValue,
    ``narrowedValue, ``suffixedValue, ``receiver, ``localRead, ``negation, ``intAt,
    ``interval, ``intervalRun, ``bodyInduction, ``checkedBool, ``checkedInt, ``selfRun,
    ``ExprReached.selfPresent, ``rootTrace, ``entryFrame, ``Frame.transport,
    ``checkedReached, ``Trace.boolLayout, ``Trace.intLayout, ``logicRun, ``notRun,
    ``Descent.child, ``emptyBlockRun, ``Descent.emptyBlock,
    ``ScanTrace.valueBranches, ``Descent.ifTerm, ``IfFirst.preserves, ``ScanTrace.valueBlockReads, ``contextProbe, ``valueChainRun,
    ``blockPreserves, ``IfPrefix.preserves, ``Descent.ifGuard,
    ``IfChain.final, ``strippedElse, ``ElsePosition.checked, ``ElsePosition.preserves,
    ``Trace.boolVacant, ``Spine.vacant,
    ``changedWant, ``MeetInputs.ofWrite,
    ``NoMeetLayout.reject, ``VisitPath.unmet, ``ScanTrace.recordedConversion, ``MeetInputs.value, ``MeetInputs.ready,
    ``toNatTerm, ``natMeetSame, ``natPartsTerm, ``natMeetTerm, ``NatStep.term,
    ``NameRoute.child, ``NameRoute.term,
    ``annotationPreserves, ``ScanTrace.blockReads, ``DirectAnn.child,
    ``Frame.namedLet, ``NamedLets.translate, ``Descent.namedBlock, ``boolAt, ``logicTerm, ``Descent.logic, ``Descent.intervalTerm,
    ``Descent.notTerm, ``Descent.binaryLogic, ``lexicalRead, ``intRun, ``bitRun,
    ``bitsLayout, ``negativeRun, ``negativeLayout, ``Trace.bitLayout, ``integerTerm,
    ``suffixTerm, ``bvArgument, ``Descent.negativeTerm, ``layoutMore, ``tupleRun,
    ``tupleLayout, ``layoutCons, ``Descent.items, ``Descent.tupleTerm, ``flattenedLeft,
    ``scalarRhs, ``pairRun, ``Trace.scalarEq, ``scalarLayout, ``siteLayout, ``scalarRun,
    ``scalarRead, ``numericScalar, ``Descent.scalarChild, ``Descent.scalarPair,
    ``scalarBinary, ``Descent.scalarTerm, ``Trace.scalarExpected, ``arithmeticValues,
    ``arithmeticRun, ``arithmeticBinary, ``Descent.arithmeticSpine,
    ``TypedOp.recover, ``TypedOp.values, ``TypedOp.operandLayout, ``joinedState, ``typedBinary,
    ``Descent.typedFull, ``Descent.typedSibling, ``Descent.typedFirst, ``Descent.typedNext,
    ``Descent.typedSpine, ``Descent.typedTerm, ``memberRun, ``Descent.memberTerm,
    ``Descent.arithmeticTerm, ``componentRun, ``indexRun, ``compatibleLayout,
    ``Trace.expectedLayout, ``projectionLayout, ``fieldAt, ``Domain.layout, ``readyOfValue,
    ``BVLiteral.argument, ``Descent.ready, ``componentValue, ``Descent.componentTerm,
    ``indexValue, ``Descent.indexTerm, ``Trace.otherSite, ``ArithSpine.otherSite,
    ``VisitPath.skippedArithmetic, ``flatAt, ``siblingLayout, ``joinLayout,
    ``inferredLayout, ``mapRun, ``mapLayout, ``collectionRead, ``Descent.argument,
    ``ScanTrace.budgetAt, ``Cases.budget, ``Cases.stable,
    ``VisitPath.noOpaque, ``VisitPath.baseSpace, ``VisitPath.entrySpace, ``VisitPath.subsetSpace, ``VisitPath.matchScope, ``Frame.temporary,
    ``Descent.entries, ``Descent.mapTerm, ``seedIndexRun, ``sameRun, ``seqRun, ``setRun,
    ``seqLayout, ``setLayout, ``Descent.steps, ``listAtOfIndices, ``Descent.elements,
    ``seqChecksRun, ``seqValueDomainRun,
    ``Schedule.element, ``seqLiteralDomainRun, ``SeqPrefix.literal,
    ``seqConsRun, ``ScanTrace.seqHeads, ``ScanTrace.firstSequence,
    ``ScanTrace.setBinders, ``ScanTrace.keyBinders, ``ScanTrace.mapBinders,
    ``seqBodyRun, ``closedLength, ``foldTerm, ``SeqInputs.term, ``SeqInputs.translate,
    ``seqLeafRun, ``VisitPath.seqSpace, ``Descent.seqLeaf,
    ``Descent.seqTerm, ``setReady, ``Descent.setTerm, ``pairOrder, ``Finish.body,
    ``Finish.inner, ``Finish.layout, ``joinedLayout, ``equalityRun, ``Frame.selfPresent,
    ``ExprReached.useBody, ``finishRead, ``Descent.compared, ``Descent.comparisonPair,
    ``equalityBinary, ``Descent.equalityTerm, ``BodyUse.directRead, ``pathRun,
    ``retainsTypeOfTables, ``RetainsType.declaration, ``RetainsType.constructors,
    ``genericRun, ``ResolutionAt.read, ``DeclaredCtors.payload, ``nullaryAt, ``ctorTerm,
    ``atomTerm, ``VisitPath.noModelConst, ``variantAfter, ``innerSlot, ``siteNoClash, ``TypeAt.read, ``TypeAt.layout,
    ``savedAddress, ``SavedAddress.full, ``SavedAddress.inner,
    ``snapshotInner, ``Nested.bitProbe, ``InnerSite.bitProbe,
    ``InnerSite.retained,
    ``Nested.sibling, ``InnerSite.sibling, ``Nested.typedSibling,
    ``InnerSite.typedSibling,
    ``InnerNested.here, ``During.rangeContainer, ``VisitPath.location,
    ``VisitSite.exit, ``VisitSites.ofNested, ``VisitSites.history,
    ``MemberOrder.rangeRun, ``VisitSite.rangeSlot, ``VisitSite.rangeRead,
    ``VisitSites.ranges,
    ``During.bitProbe, ``During.sibling, ``During.typedSibling,
    ``VisitSite.lift, ``VisitSite.bitProbe, ``VisitSite.sibling,
    ``VisitSite.typedSibling,
    ``CallerBoundary.committed, ``CallerBoundary.scope, ``Enclosed.scope,
    ``Enclosed.letTail, ``InnerSite.scope, ``VisitSite.scope,
    ``letTailRun, ``Nested.letTail, ``nestedLetRange,
    ``ArithPrefix.same, ``ArithPrefix.cost, ``ArithPrefix.preserve,
    ``During.arithmetic, ``VisitPath.arithmeticParent, ``VisitSite.input,
    ``VisitSite.arithmetic, ``VisitSites.arithmetic, ``PrefixVacancy.untyped,
    ``flatOfWrites, ``doubleAddPrefix,
    ``syntheticFallback,
    ``omittedFallback,
    ``CoercionsTyped.inner, ``CoercionsTyped.expected, ``Trace.coercions,
    ``CoercionsTyped.absent, ``CoercionsTyped.literalProbe,
    ``Coercion.checkedExpr, ``Coercion.checkedInner, ``Coercion.Safe.scope,
    ``Coercion.Safe.inDeclaration, ``declarationTrace,
    ``Coercion.step, ``Coercion.Safe.expectedV, ``Coercion.joinedPlain,
    ``Coercion.joinedKeyed,
    ``Coercion.start, ``Coercion.checked, ``Coercion.Safe.declarations,
    ``Coercion.Safe.defineCallables, ``Coercion.Safe.lowerModel, ``Coercion.Safe.drainPending,
    ``formulaWeight, ``formulaDirectApart,
    ``directImpl, ``directSource, ``DirectSource.concrete,
    ``queuedSource,
    ``generatedMember, ``Registry.Origin.notDirect, ``Registry.Indexed.push,
    ``Registry.Indexed.pop, ``Registry.stamp, ``Registry.ensure,
    ``Registry.builtin, ``Registry.Log.drain, ``Registry.formulaOnly,
    ``Registry.step, ``Registry.Safe.job, ``Registry.Safe.ordinary,
    ``Registry.Safe.lowerModel, ``Registry.schedule,
    ``Registry.Install.callables,
    ``Registry.registered,
    ``headerApart, ``Registry.FormulaOverlap.headers,
    ``Registry.Formulas.write, ``Registry.Indexed.instanceWrite, ``Registry.firstDrain,
    ``Registry.FormulaOverlap.calls, ``Registry.FormulaOverlap.beforeModel,
    ``Registry.EntryInputs.assignment,
    ``Registry.entryInputs, ``Registry.FormulaOverlap.inputs, ``Registry.FormulaOverlap.registries,
    ``Registry.prefixExcludesFiles, ``Registry.prefixExcludesStart,
    ``ArithPrefix.boolean, ``During.boolean,
    ``VisitPath.booleanParent, ``VisitSite.boolean, ``VisitSites.boolean,
    ``PrefixVacancy.noMeet, ``booleanOfWrites,
    ``Registry.FormulaOverlap.signatureSupport, ``Registry.SignatureSupport.registries, ``Registry.SignatureSupport.method,
    ``Registry.SignatureSupport.pending, ``Registry.SignatureSupport.generated, ``Registry.FormulaOverlap.registeredBodySupport,
    ``Registry.RegisteredBodySupport.table, ``Registry.FormulaOverlap.directWritesApart, ``Registry.DirectWritesApart.body,
    ``Registry.FormulaOverlap.absent, ``skippedWritesOfFrame, ``booleanFallbackOfFrame,
    ``booleanFallbackOfTypeFrame,
    ``Registry.SignatureSupport.resolved,
    ``Registry.SignatureSupport.source, ``Registry.SignatureSupport.header, ``Registry.SignatureSupport.fnItems,
    ``Registry.SignatureSupport.direct,
    ``Registry.blockMode, ``Registry.DirectWritesApart.committed,
    ``Trace.keyedOrdinary, ``Trace.ordinarySuffix,
    ``ordinaryInner, ``ordinarySibling,
    ``intrinsicMode,
    ``OrdinarySite.other, ``OrdinarySite.ofBody, ``Trace.ordinaryPairEq,
    ``Ordinary.keep, ``Ordinary.finish, ``Ordinary.direct,
    ``keyedLiteralFrame,
    ``Registry.visitIndex, ``Registry.blockIndex, ``Ordinary.blockInputs,
    ``Ordinary.modelInputs, ``Ordinary.formulaTail, ``Ordinary.inUnit,
    ``Ordinary.formula,
    ``Ordinary.fairnessPath, ``Ordinary.temporalPath,
    ``Ordinary.overlapSources,
    ``Ordinary.pop, ``Ordinary.scheduled,
    ``Ordinary.visit,
    ``Ordinary.named, ``Ordinary.passive, ``Ordinary.shared,
    ``Ordinary.ownerReplay,
    ``Ordinary.specs, ``Ordinary.derived,
    ``Ordinary.jobInterval,
    ``Ordinary.registrationStart, ``Ordinary.setup,
    ``Ordinary.defineTypes,
    ``Ordinary.declaration, ``Ordinary.typeNamed, ``Ordinary.namedType,
    ``Ordinary.definitions,
    ``Ordinary.typeStep, ``Ordinary.typeWalk,
    ``Ordinary.endpoint, ``Ordinary.supportedDefinitions,
    ``Ordinary.instanceTypes, ``Ordinary.generic, ``Ordinary.genericDefinitions,
    ``Ordinary.pairValues, ``Ordinary.definitionBodies, ``Ordinary.setupActive,
    ``Ordinary.preliminaryTypes,
    ``Ordinary.preliminaryConsts,
    ``Ordinary.constType, ``Ordinary.declarationVisits,
    ``Ordinary.headerChecks,
    ``Ordinary.prepareHeaders,
    ``Ordinary.callableInterval,
    ``Ordinary.foundSpec, ``Ordinary.specValues, ``Ordinary.selectSpec,
    ``Ordinary.behaviorStep, ``Ordinary.modelValues,
    ``Ordinary.stateless, ``Ordinary.behaviorActions,
    ``Ordinary.nameRecord, ``Ordinary.modelCallable,
    ``Ordinary.monoHeader, ``Ordinary.stampMethods,
    ``Ordinary.matchMethodType,
    ``Ordinary.ensureMethods, ``Ordinary.registerInstance,
    ``Ordinary.pathCallable, ``Ordinary.modelActions,
    ``Ordinary.refinementStep,
    ``Ordinary.modelExpectation, ``Ordinary.modelLowering,
    ``Ordinary.formulaFunction, ``Ordinary.formulaAction, ``Ordinary.formulaNames,
    ``Ordinary.fairnessEntries, ``Ordinary.fairFormula,
    ``Ordinary.temporalCall, ``Ordinary.temporalFormula,
    ``Ordinary.Intrinsic.checked, ``Ordinary.Intrinsic.rules, ``Ordinary.fallbackWrites,
    ``Ordinary.intrinsicOfStep, ``Ordinary.Below.expression, ``Ordinary.Below.type,
    ``Ordinary.Below.genericAt, ``Ordinary.genericReference,
    ``Ordinary.fieldReference, ``Ordinary.componentReference, ``Ordinary.indexReference,
    ``Ordinary.unaryOperand, ``Ordinary.rangeOperands,
    ``Ordinary.tupleOperands, ``Ordinary.mapOperands,
    ``Ordinary.sameTypeOperands, ``Ordinary.setOperands, ``Ordinary.sequenceOperands,
    ``Ordinary.Below.constructorAt, ``Ordinary.pathReference,
    ``Ordinary.structOperands,
    ``Ordinary.Below.arguments, ``Ordinary.Below.ensure, ``Ordinary.Below.probe,
    ``Ordinary.callOperands,
    ``Ordinary.matchOperands, ``Ordinary.plainMatchOperands, ``Ordinary.guardedMatchOperands,
    ``Ordinary.Below.stamp, ``Ordinary.Below.pureMethod, ``Ordinary.Below.selfCall,
    ``Ordinary.methodOperands,
    ``Ordinary.Below.inner, ``Ordinary.Below.right, ``Ordinary.Below.pair,
    ``Ordinary.binaryResult, ``Ordinary.Below.defaultBinary,
    ``Ordinary.Below.typedChain, ``Ordinary.binaryOperands,
    ``Ordinary.conditionalOperands, ``Ordinary.intrinsic, ``Ordinary.absentFallback,
    ``Ordinary.flatRecordings,
    ``VisitPath.typedParent,
    ``ArithPrefix.typed, ``During.typed, ``VisitSites.typed,
    ``Ordinary.typedRecordings,
    ``encloseEither, ``During.single, ``Enclosed.anchored,
    ``Anchored.site, ``Anchored.descend, ``Anchored.single,
    ``Anchored.inner, ``Anchored.bitProbe, ``Anchored.sibling,
    ``Anchored.typedSibling,
    ``VisitSites.ofGaps, ``VisitGap.single, ``VisitGap.component,
    ``VisitGap.negated, ``VisitGap.minus,
    ``During.field, ``Anchored.field, ``During.indexed,
    ``Anchored.indexed, ``During.indexKey, ``Anchored.indexKey,
    ``During.endpoint, ``Anchored.endpoint, ``During.item,
    ``Anchored.item,
    ``VisitGap.noDirect,
    ``MemberOrder.rangeInput, ``Anchored.memberBound,
    ``MemberOrder.stages,
    ``During.memberProbe, ``Anchored.memberProbe,
    ``During.memberContainer, ``Anchored.memberContainer,
    ``StepPosition.freshAt, ``ListPosition.index, ``ListPosition.isolate,
    ``Steps.preserve, ``StepPosition.keep,
    ``ListPosition.keep,
    ``Anchored.elements, ``Anchored.seqElement, ``Anchored.setElement,
    ``Anchored.memberElement,
    ``RowPosition.cost, ``RowPosition.run, ``RowPosition.keep,
    ``Anchored.mapElement, ``DirectParent.guarded,
    ``During.viaValueRun, ``Anchored.scrutinee,
    ``armOrder.unique, ``Prefix.remaining, ``RowAt.suffix,
    ``ArmContext.sameCaller, ``Anchored.arm,
    ``Anchored.seqFilter, ``Anchored.seqValue,
    ``IfChain.shared, ``IfSeed.resume, ``IfChain.resume,
    ``IfChain.away, ``IfSeed.beforeGuard,
    ``afterGuardSlot,
    ``Anchored.ifGuard,
    ``IfPrefix.terminal, ``ElsePosition.guardInput,
    ``IfSeed.laterIndex,
    ``IfPrefix.finish,
    ``ElsePosition.keep,
    ``Anchored.terminalElse, ``DirectParent.fallback, ``DirectParent.ifElseTail,
    ``NameVisit.sameCaller, ``LetPosition.checked, ``LetPosition.cost,
    ``LetPosition.keep,
    ``LetPosition.blockCost, ``LetPosition.blockKeep, ``Anchored.blockChild,
    ``afterThenSlot,
    ``Anchored.ifThen,
    ``PairOrder.leftRuns, ``PairOrder.rightRun,
    ``UsesPair.body, ``Anchored.bodyRun, ``Anchored.pairChecks,
    ``Anchored.pairSibling,
    ``Anchored.pairLeft,
    ``Anchored.pairRight, ``Anchored.paired,
    ``Anchored.scope, ``DirectParent.operand, ``DirectParent.compared,
    ``DirectParent.subset, ``DirectParent.typedOrder,
    ``Anchored.foldRight, ``Spine.sameExit, ``Anchored.logicRight,
    ``ArithSpine.sameExit, ``Anchored.arithRight,
    ``FoldSite.enclosed, ``Anchored.foldLeft, ``Anchored.logicLeft,
    ``FoldSite.left, ``FoldSite.right, ``FoldSite.logicalPrefix,
    ``FoldSite.arithmeticPrefix,
    ``VisitPath.flatParent, ``VisitPath.typedAncestor, ``VisitPath.logicalSite,
    ``VisitPath.arithmeticSite,
    ``VisitGap.logicLeft, ``VisitGap.logicRight, ``VisitGap.arithLeft,
    ``VisitGap.arithRight,
    ``typedNext, ``FoldStep.full, ``FoldStep.typed,
    ``FoldSite.typedPrefix, ``VisitPath.typedSite,
    ``PairSite, ``Anchored.children, ``FoldSite.children,
    ``PairSite.left, ``PairSite.right, ``VisitPath.typedPair,
    ``typedChildren, ``spineSame, ``TypedOp.Spine.sameExit,
    ``TypedOp.Spine.progress, ``VisitGap.typedLeft, ``VisitGap.typedRight,
    ``FoldSite.sibling, ``PairSite.inferred, ``PairSite.firstRight,
    ``PairSite.ordered, ``VisitGap.typedOrder, ``VisitGap.typedSibling,
    ``StructSlot, ``VisitGap.argument, ``Slot.structDepth,
    ``VisitGap.remaining,
    ``recordFirstSlots, ``recordStartSlots, ``Anchored.recordChild,
    ``Anchored.spread,
    ``Initializers.keep, ``RowEnd.keep, ``Anchored.initializer,
    ``StructSlot.enclosed, ``visitSites, ``typeHistory,
    ``ScanTrace.CleanName, ``ScanTrace.pathClean,
    ``VisitPath.anchorOfGaps, ``VisitPath.anchored, ``ResolutionAt.ofWrite,
    ``PathForm.bodyWrites, ``VisitPath.pathWrite, ``Anchored.noShadow,
    ``VisitPath.resolution,
    ``boundarySuffix, ``Boundary.followed,
    ``ExitInterval.ofFull, ``ExitInterval.ofInner, ``ExitInterval.body,
    ``VisitPath.intervalOfGaps, ``IntervalGap.single, ``IntervalGap.field,
    ``IntervalGap.scrutinee, ``IntervalGap.indexed, ``IntervalGap.indexKey,
    ``ExitInterval.endpoint,
    ``MemberOrder.intervals, ``Followed.body, ``IntervalGap.probe,
    ``IntervalGap.container, ``IntervalGap.memberBound,
    ``Items.interval, ``Element.exitInterval, ``IntervalGap.item,
    ``Rows.interval, ``RowPosition.exitInterval, ``IntervalGap.mapElement,
    ``Steps.interval, ``StepPosition.exitInterval, ``ListPosition.exitInterval,
    ``IntervalGap.seqElement, ``ListPosition.setInterval, ``IntervalGap.setElement,
    ``IntervalGap.memberElement,
    ``LetPosition.exitInterval, ``NameVisit.blockInterval, ``IntervalGap.blockChild,
    ``IfPrefix.blockAfter, ``IntervalGap.ifGuard, ``IntervalGap.ifThen,
    ``ElsePosition.exitInterval, ``IntervalGap.terminalElse,
    ``IntervalGap.seqFilter, ``IntervalGap.seqValue, ``RowEnd.interval,
    ``IntervalGap.argument,
    ``ArmSteps.interval, ``IntervalGap.arm, ``PairOrder.exitInterval,
    ``IntervalGap.paired,
    ``VisitPath.logicalFlat, ``Spine.prefixInterval, ``ArithSpine.prefixInterval,
    ``VisitPath.logicalInterval, ``VisitPath.arithmeticInterval, ``IntervalGap.logicLeft,
    ``IntervalGap.logicRight, ``IntervalGap.arithLeft, ``IntervalGap.arithRight,
    ``TypedOp.Spine.prefixInterval, ``VisitPath.typedInterval, ``IntervalGap.typedLeft,
    ``IntervalGap.typedRight, ``IntervalGap.typedOrder, ``IntervalGap.typedSibling,
    ``IntervalGap.boundary, ``IntervalGap.impossible, ``VisitPath.afterExit,
    ``pathRecorded, ``ctorPayload,
    ``ScanTrace.fieldClean, ``fieldOwner,
    ``FieldsBuilt.published, ``BodyUse.rowWork,
    ``BodyUse.nameWrite, ``rowSuffix, ``BodyUse.shortWrite,
    ``BodyUse.entryRegistry, ``BodyUse.shortSources, ``BodyUse.orderedFields,
    ``statementLocals, ``Boundary.locals, ``NameVisit.locals,
    ``Element.lexicalEq, ``PairPosition.lexicalEq, ``MemberOrder.lexicalStates,
    ``Slot.lexicalEq, ``Spine.lexicalEq, ``ArithSpine.lexicalEq,
    ``TypedOp.Spine.lexicalEq, ``VisitPath.localsOrArm,
    ``RowAt.absentBefore, ``flatLocalLoss, ``FieldWrites.boundNames,
    ``FieldWrites.reflects,
    ``Exports.absent, ``FieldWrites.under, ``RowAt.siblingLocals,
    ``RowAt.flatLocals,
    ``ArmSchedule.selectedFlat, ``ArmSchedule.flatHistory,
    ``siblingAbsent, ``laterSibling,
    ``orderedLookup, ``RowAt.orderedLocals,
    ``ArmSchedule.selectedOrdered,
    ``QueueScan.orderedWithin,
    ``QueueScan.orderedFrom, ``QueueScan.routed, ``routeAlternative,
    ``QueueScan.checkedOrdered,
    ``ArmScan.checkedPlan,
    ``actionIndices, ``Boundary.indices, ``VisitPath.unitBound,
    ``matchIndices, ``inferredIndex, ``Prefix.indices,
    ``RowAt.indices,
    ``PairPosition.indices,
    ``MemberOrder.indices,
    ``Domain.indices,
    ``endpointIndices,
    ``Spine.indices,
    ``ArithSpine.indices,
    ``TypedOp.firstIndices,
    ``TypedOp.nextIndices,
    ``TypedOp.Spine.indices,
    ``TypedOp.Sibling.indices,
    ``TypedOp.rightIndices,
    ``tupleIndices,
    ``Element.indices,
    ``seqIndices,
    ``FilterRun.indices,
    ``enterIndices,
    ``NameVisit.indices,
    ``IfPrefix.indices,
    ``IfFirst.indices,
    ``ElsePosition.indices,
    ``setIndices,
    ``StepPosition.indices,
    ``ListPosition.indices,
    ``mapIndices,
    ``RowPosition.indices,
    ``recordIndices,
    ``Initializers.indices,
    ``spreadIndices,
    ``Slot.indices,
    ``VisitPath.indices,
    ``VisitPath.checkerRoom,
    ``statementRoom, ``VisitPath.entryRoom, ``BodyUse.checkedBranches,
    ``matchHistory,
    ``CoreRules.complete,
    ``Cases.ofCore,
    ``expressionsOfCore,
    ``predicateMatchOfCore,
    ``ScanTrace.pathValue,
    ``constantAtVisit,
    ``constantAtPath,
    ``BodyUse.committedAddress,
    ``ConstantCache.lookup,
    ``ConstantCache.populated,
    ``ConstantCache.agree,
    ``ConstantCache.step,
    ``Registry.visitInputs,
    ``Registry.blockInput,
    ``ConstantCache.atVisit,
    ``ConstantCache.atBlock,
    ``ConstantCache.binding,
    ``ConstantCache.statements,
    ``ConstantCache.boundary,
    ``VisitPrefix.through,
    ``ConstantCache.prefixRules,
    ``CallableScope.advance,
    ``CallableScope.steps,
    ``CallableScope.statement,
    ``VisitPath.callableScope,
    ``ConstantCache.atPath,
    ``ConstantCache.atAssignment,
    ``ConstantCache.afterValues,
    ``ConstantCache.throughResult,
    ``ConstantCache.atAlias,
    ``ConstantCache.atUse,
    ``ConstantRegion.assignment,
    ``ConstantPath.recorded,
    ``ConstantPath.alias,
    ``ConstantPath.recording,
    ``BodyUse.constantVisit,
    ``BodyUse.constantRecording,
    ``constantOfReady,
    ``immediateBits,
    ``immediateDestination,
    ``constantBool,
    ``Trace.scalarSource,
    ``constantDigits,
    ``constantSuffix,
    ``constantBody,
    ``constantMinusRead,
    ``suffixDigits,
    ``minusSuffixDigits,
    ``minusSuffixValue,
    ``ConstantSource.bitsPlain,
    ``constantMinusSuffix,
    ``ConstantPairs.single,
    ``ConstantRegion.body,
    ``ConstantRegion.split,
    ``ConstantRegion.skipped,
    ``ConstantRegion.single,
    ``ConstantRegion.logicalScan,
    ``ConstantPairs.split,
    ``ConstantRegion.element,
    ``ConstantPairs.element,
    ``SeedChecks.cons,
    ``Steps.seedChecks,
    ``Schedule.seedChecks,
    ``ConstantRegion.collectionItem,
    ``Rows.ordered,
    ``Rows.surrounding,
    ``ConstantRegion.mapRow,
    ``Items.order,
    ``Element.surrounding,
    ``Items.translateComponents,
    ``ConstantRegion.tupleList,
    ``ConstantPairs.plain,
    ``constantNotChild,
    ``ConstantRegion.read,
    ``ConstantBoolRun.expected,
    ``ConstantBoolRun.operands,
    ``ConstantBoolRun.logical,
    ``ConstantBoolRun.invert,
    ``ConstantBoolChain.regular,
    ``ConstantRegion.reverse,
    ``ConstantRegion.arithmeticSkip,
    ``ConstantRegion.resultLayout,
    ``ConstantRegion.boolean,
    ``ConstantBoolRun.equality,
    ``ConstantBoolChain.check,
    ``ConstantBoolRun.paired,
    ``booleanRhs,
    ``pairRhsScalar,
    ``TypedOp.scalarResult,
    ``NumericChecks.first,
    ``NumericChecks.spine,
    ``NumericChecks.typed,
    ``ConstantNumber.spine,
    ``CheckedPair.atExit,
    ``ConstantNumber.paired,
    ``TypedOp.Spine.interval,
    ``ConstantRegion.typedSkip,
    ``scalarRhsExit,
    ``ConstantRegion.typedNext,
    ``ConstantNumber.width,
    ``ConstantNumber.binary,
    ``arithmeticAt,
    ``ScalarOp.bitsRun,
    ``ConstantNumber.bitwise,
    ``ConstantNumber.typedSpine,
    ``ConstantNumber.typedOperands,
    ``ConstantNumber.scan,
    ``ConstantNumber.argument,
    ``constantArithmeticValue,
    ``scalarConversion,
    ``ConstantPairs.numericConversion,
    ``NumberReplay.typed,
    ``bitwiseAt,
    ``NumberReplay.bitwise,
    ``NumberReplay.binary,
    ``ConstantPairs.source,
    ``ConstantArithmeticChain.replay,
    ``constantMixedArithmetic,
    ``ScalarOperand.layout,
    ``ScalarOperand.number,
    ``ConstantArithmeticChain.checks,
    ``constantMaskChain,
    ``constantShiftChain,
    ``constantSubtractionChain,
    ``ConstantArithmeticChain.numeric,
    ``NumericComparison.body,
    ``PairOrder.scalarLeft,
    ``ConstantRegion.beforeBinary,
    ``ConstantBoolRun.comparison,
    ``NumericComparison.scan,
    ``typedScan,
    ``typedAt,
    ``ConstantNumber.regularLeft,
    ``comparisonWidth,
    ``NumericComparison.term,
    ``comparisonRegular,
    ``ConstantArithmeticChain.compare,
    ``constantBooleanEquality,
    ``constantComparisonChain,
    ``booleanEqualityScan,
    ``booleanEqualityTerm,
    ``ConstantBoolChain.ready,
    ``ConstantPath.dispatch,
    ``ConstantPath.destination,
    ``BodyUse.constantAssignment,
    ``ConstantPath.ready,
    ``ConstantSource.nominal,
    ``AtomTable.Indexed.push,
    ``AtomTable.Indexed.publish,
    ``AtomTable.Indexed.lookup,
    ``AtomTable.allocation,
    ``GetterOwner.sameItem,
    ``AtomTable.Row.apart,
    ``AtomTable.Row.later,
    ``AtomTable.Row.defined,
    ``AtomTable.finalRow,
    ``AtomTable.atHeaders,
    ``AtomTable.atVisit,
    ``AtomTable.throughTypes,
    ``AtomTable.throughValues,
    ``ConstantPath.atomRead,
    ``ConstantPath.atomReady,
    ``ConstantPath.ctorRead,
    ``ConstantPath.pathReady,
    ``ConstantPath.nullaryReady,
    ``ConstantPath.ctorReady,
    ``ConstantPath.genericRead,
    ``ConstantPath.noLeaf,
    ``ConstantPath.emptyProduct,
    ``ComponentReplay.expected,
    ``MapCell.expected,
    ``ConstantRegion.collectionList,
    ``ConstantSource.value,
    ``ComponentReplay.emptyCollection,
    ``constantLaterSeed,
    ``ComponentReplay.collection,
    ``ConstantRegion.mapEntries,
    ``constantGuardedMap,
    ``ComponentReplay.map,
    ``PairChildren.expected,
    ``PairStep.tree,
    ``ComponentReplay.range,
    ``ConstantRegion.unhinted,
    ``ComponentReplay.index,
    ``SingleChild.expected,
    ``SingleStep.tree,
    ``ComponentReplay.component,
    ``ComponentReplay.invert,
    ``ComponentReplay.minus,
    ``ComponentReplay.number,
    ``ConstantRegion.window,
    ``ConstantRegion.emptyBlock,
    ``ComponentReplay.emptyBlock,
    ``VisitScan.queue,
    ``VisitScan.flatRows,
    ``VisitScan.armsOfPlan,
    ``VisitScan.matchArms,
    ``VisitScan.trace,
    ``VisitScan.normalConvert,
    ``VisitScan.normalLayout,
    ``VisitScan.normalSite,
    ``VisitScan.normalPattern,
    ``VisitScan.normalEnum,
    ``VisitScan.normalSize,
    ``VisitScan.normalDomains,
    ``VisitScan.normalSequential,
    ``VisitScan.normalMatching,
    ``VisitScan.normalVisit,
    ``VisitScan.canonical,
    ``VisitScan.canonicalExpected,
    ``VisitScan.move,
    ``VisitScan.composite,
    ``VisitScan.regular,
    ``VisitScan.returned,
    ``VisitScan.statementGuard,
    ``VisitScan.root,
    ``VisitScan.checkedChild,
    ``VisitScan.indexed,
    ``VisitScan.indexKey,
    ``VisitScan.scrutinee,
    ``VisitScan.seqScans,
    ``VisitScan.seqFilter,
    ``VisitScan.seqValue,
    ``VisitScan.ifGuard,
    ``VisitScan.arm,
    ``VisitScan.item,
    ``VisitScan.Growth.patternFuel,
    ``VisitScan.Growth.rangeFuel,
    ``VisitScan.Growth.sizeFuel,
    ``VisitScan.Growth.domainFuel,
    ``VisitScan.Growth.Jobs.expected,
    ``VisitScan.Growth.orderedFuel,
    ``VisitScan.Growth.probeFuel,
    ``VisitScan.Growth.flatFuel,
    ``VisitScan.Growth.matchFuel,
    ``VisitScan.Growth.destFuel,
    ``VisitScan.Growth.pathFuel,
    ``VisitScan.Growth.recordFuel,
    ``VisitScan.Growth.invokeFuel,
    ``VisitScan.Growth.callFuel,
    ``VisitScan.Growth.picksFuel,
    ``VisitScan.Growth.binaryFuel,
    ``VisitScan.Growth.blockFuel,
    ``VisitScan.Growth.actionFuel,
    ``VisitScan.Growth.expressionFuel,
    ``VisitScan.Growth.jobs,
    ``VisitScan.Growth.expectedMore,
    ``VisitScan.argument,
    ``VisitScan.unhinted,
    ``VisitScan.component,
    ``VisitScan.stored,
    ``VisitScan.operands,
    ``VisitScan.intChild,
    ``VisitScan.endpoint,
    ``VisitScan.negated,
    ``VisitScan.minus,
    ``VisitScan.names,
    ``VisitScan.blockChild,
    ``VisitScan.ifThen,
    ``VisitScan.ifElseTail,
    ``VisitScan.expectedSlot,
    ``VisitScan.noShortcut,
    ``VisitScan.withRoom,
    ``VisitScan.both,
    ``VisitScan.pairInputs,
    ``VisitScan.widthPlan,
    ``VisitScan.pairVisits,
    ``VisitScan.sourceWidth,
    ``VisitScan.firstFree,
    ``VisitScan.operand,
    ``VisitScan.compared,
    ``VisitScan.typedOrder,
    ``VisitScan.firstHint,
    ``VisitScan.arith,
    ``VisitScan.logic,
    ``VisitScan.typedChain,
    ``VisitScan.memberInputs,
    ``VisitScan.memberBound,
    ``VisitScan.container,
    ``VisitScan.positive,
    ``VisitScan.probe,
    ``replayEntry,
    ``VisitScan.ofDispatch,
    ``VisitScan.actionCaller,
    ``VisitScan.returnBlock,
    ``VisitScan.ReturnBlock.interval,
    ``VisitScan.ReturnBlock.regular,
    ``VisitScan.skippedReturn,
    ``VisitScan.Unwritten.prefix,
    ``VisitScan.ReturnBlock.silent,
    ``VisitScan.returnDispatch,
    ``VisitScan.scans,
    ``ComponentReplay.tuple,
    ``componentDigits,
    ``constantRangeList,
    ``constantNestedIndex,
    ``constantNestedProjection,
    ``constantNotIndex,
    ``constantMinusProjection,
    ``constantBlockSet,
    ``ConstantTree.replay,
    ``constantNestedTuple,
    ``ConstantPath.assignmentInput,
    ``ConstantPath.ValueSite.origin,
    ``ConstantPath.ValueSite.context,
    ``ConstantPath.Smaller.single,
    ``ConstantPath.ValueSite.interval,
    ``ConstantPath.ValueSite.alias,
    ``ConstantPath.Smaller.alias,
    ``OrderedHints.pair,
    ``PairPlan.interval,
    ``PairEdge.source,
    ``PairEdge.interval,
    ``ConstantPath.Smaller.children,
    ``ConstantPath.comparisonVisit,
    ``ConstantPath.Smaller.pair,
    ``ConstantPath.ValueSite.fuel,
    ``BinaryResult.interval,
    ``PairRuns.inputs,
    ``PairInput.expected,
    ``PairInput.scalarOperand,
    ``PairInput.argument,
    ``PairInput.compare,
    ``ComponentReplay.scalar,
    ``ConstantPath.Smaller.comparison,
    ``PairInput.equality,
    ``siblingExpected,
    ``subsetDomain,
    ``ConstantPath.Smaller.nonScalar,
    ``PairInput.setCompared,
    ``PairInput.subset,
    ``ConstantPath.atDepth,
    ``ConstantPath.ValueSite.childScope,
    ``ConstantPath.siblingLayouts,
    ``ConstantPath.intrinsicUnhinted,
    ``ConstantPath.ignoresHint,
    ``ConstantPath.constHint,
    ``ConstantPath.siblingPath,
    ``ConstantPath.optionCtorRun,
    ``ConstantPath.optionPathRun,
    ``ConstantPath.collectionExit,
    ``ConstantPath.siblingCollection,
    ``ConstantPath.checkedExit,
    ``ConstantPath.checkedItems,
    ``ConstantPath.checkedBlockExit,
    ``ConstantPath.pendingSibling,
    ``ConstantPath.collectExit,
    ``ConstantPath.mapProjection,
    ``ConstantPath.mapOfExit,
    ``ConstantPath.numericHint,
    ``ConstantPath.matchExit,
    ``ConstantPath.guardedRefused,
    ``ConstantPath.binaryHint,
    ``ConstantPath.binaryPending,
    ``ConstantPath.siblingFixed,
    ``ConstantPath.widenExit,
    ``ConstantPath.setStep,
    ``ConstantPath.checkedSet,
    ``ConstantPath.setSpine,
    ``ConstantPath.binaryExit,
    ``ConstantPath.replayBind,
    ``ConstantPath.optionStructRun,
    ``ConstantPath.nominalExit,
    ``ConstantPath.ctorTarget,
    ``ConstantPath.structExit,
    ``ConstantPath.callHint,
    ``ConstantPath.callPending,
    ``ConstantPath.optionLookup,
    ``ConstantPath.optionCallRun,
    ``ConstantPath.callShadow,
    ``ConstantPath.optionRehint,
    ``ConstantPath.lookupChange,
    ``ConstantPath.RangeAt.origin,
    ``ConstantPath.compatibleIndices,
    ``ConstantPath.newRangeAt,
    ``ConstantPath.afterLookup,
    ``ConstantPath.lookupIndex,
    ``ConstantPath.lookupAgain,
    ``ConstantPath.qualifyAfter,
    ``ConstantPath.callAfter,
    ``ConstantPath.someSuffix,
    ``ConstantPath.someIndex,
    ``ConstantPath.oneArgument,
    ``ConstantRegion.atBody,
    ``ConstantPath.SomePayload.region,
    ``ConstantPath.SomePayload,
    ``ConstantPath.callNameCost,
    ``ConstantPath.SomePayload.recorded,
    ``ConstantPath.callScan,
    ``ConstantPath.bareLookup,
    ``ConstantPath.installedCall,
    ``ConstantPath.shadowReplay,
    ``ConstantPath.replay,
    ``BodyUse.constantTerm,
    ``BodyUse.constantRead,
    ``BodyUse.bracePayload,
    ``BodyUse.braceRead,
    ``BodyUse.braceTerm,
    ``BodyUse.braceConstruction,
    ``writtenIndices,
    ``Anchored.written,
    ``writtenPrefix,
    ``VisitPrefix.Step.written,
    ``BodyUse.writtenChild,
    ``BodyUse.writtenValues,
    ``BodyUse.writtenLayout,
    ``BodyUse.writtenStruct,
    ``BodyUse.allRows,
    ``ArmSchedule.exit,
    ``ScopedDescent.plannedBranches,
    ``VisitPath.locals,
    ``BodyUse.checkedRecord,
    ``VisitScan.nestedScan,
    ``BodyUse.nestedTerm,
    ``VisitScan.bindingHead,
    ``Enclosed.bindingRead,
    ``Enclosed.tailRead,
    ``Frame.nestedPattern,
    ``NameChildren.terminal,
    ``VisitScan.initializerReads,
    ``VisitScan.initializerSite,
    ``NameReads.route,
    ``NameChildren.initializer,
    ``NameReads.replay,
    ``VisitPath.enterScope,
    ``CallableScope.afterLet,
    ``NameReads.scopedReplay,
    ``valueMoveScope,
    ``NameVisit.scope,
    ``VisitPath.tupleTargets,
    ``NameChildren.afterLet,
    ``NameReads.afterLet,
    ``NameChildren.afterPattern,
    ``NameVisit.position,
    ``LetPosition.progress,
    ``Anchored.letPosition,
    ``Anchored.letSites,
    ``LetSites.afterLet,
    ``LetSites.initializer,
    ``valueCaches,
    ``LetPosition.caches,
    ``LetPosition.blockCaches,
    ``ExitHistory.refl,
    ``ExitHistory.trans,
    ``ExitHistory.checked,
    ``ExitHistory.value,
    ``ExitHistory.scrutinee,
    ``ExitHistory.fields,
    ``ExitHistory.initializers,
    ``ExitHistory.close,
    ``ExitHistory.expr,
    ``ExitHistory.values,
    ``VisitPath.exitHistory,
    ``BodyUse.letCaches,
    ``BodyUse.enterLets,
    ``LetContext.afterLet,
    ``LetContext.initializer,
    ``initializerUnique,
    ``VisitScan.patternSuffix,
    ``nestedName,
    ``nestedDestructure,
    ``LetContext.suffix,
    ``BodyUse.nestedInputs,
    ``BodyUse.checkedBlock,
    ``VisitScan.scannedBlock,
    ``Anchored.thenPosition,
    ``BodyUse.thenLets,
    ``BodyUse.thenTerm,
    ``BodyUse.checkedIf,
    ``IfFirst.nextRow,
    ``blockInferred,
    ``IfSeed.prepared,
    ``IfChain.prepared,
    ``SeedSlots.filled,
    ``SeedSlots.skipped,
    ``BranchCheck.checked,
    ``SeedSlots.laterBranches,
    ``laterRows,
    ``FinalCheck.layout,
    ``IfChain.replay,
    ``IfFirst.flattened,
    ``BranchCheck.transport,
    ``LaterBranches.transport,
    ``BranchCheck.framed,
    ``FinalCheck.framed,
    ``RowTail.chain,
    ``LaterBranches.snoc,
    ``IfChain.translate,
    ``keepTypeConflict,
    ``SavedAddress.joinRetained,
    ``captureJoin,
    ``IfChain.stampCost,
    ``IfChain.stampChildren,
    ``LaterBranches.keepSlot,
    ``IfChain.joinDuring,
    ``IfChain.nodeAt,
    ``VisitPath.joinReads,
    ``SavedAddress.inactiveWant,
    ``SavedAddress.plainOfActive,
    ``joinWant,
    ``wantCalls,
    ``IfSeed.recording,
    ``LaterBranches.recording,
    ``FinalCheck.recording,
    ``joinCarries,
    ``IfChain.joinInterval,
    ``IfChain.joinBody,
    ``IfChain.walkJoin,
    ``innerWantWalk,
    ``IfChain.walkJoinInner,
    ``blockWantVacant,
    ``IfRows.assemble,
    ``IfRows.translate,
    ``JoinSuffix.before,
    ``JoinSuffix.vacant,
    ``IfChain.operand,
    ``JoinOperand.initializer,
    ``IfChain.letVacant,
    ``JoinOperand.finalValue,
    ``IfChain.tailVacant,
    ``JoinOperand.guard,
    ``Boundary.joinVacant,
    ``BodyUse.boundaryRows,
    ``JoinFrame.disjoint,
    ``JoinFrame.value,
    ``JoinFrame.inner,
    ``JoinOperand.walk,
    ``JoinOperand.enclose,
    ``JoinOperand.single,
    ``JoinOperand.component,
    ``JoinOperand.unary,
    ``JoinOperand.returned,
    ``Boundary.coverJoins,
    ``JoinCoverage.scope,
    ``JoinCoverage.descend,
    ``JoinCoverage.vacant,
    ``projectedJoinVacant,
    ``JoinOperand.pair,
    ``JoinOperand.index,
    ``JoinOperand.range,
    ``JoinOperand.field,
    ``JoinFrame.siblings,
    ``JoinOperand.paired,
    ``JoinOperand.compare,
    ``JoinOperand.member,
    ``memberBoundJoinVacant,
    ``JoinOperand.stop,
    ``JoinSpine.extend,
    ``JoinSpine.actual,
    ``JoinSpine.chain,
    ``typedChainLeaf,
    ``JoinSpine.typed,
    ``typedLeafJoinVacant,
    ``BodyUse.checkedMatch,
    ``BodyUse.entryBranches,
    ``getterKey, ``VisitPath.getter,
    ``ScanTrace.fieldValue, ``VisitPath.fieldBase, ``ScanTrace.resolvedField,
    ``GetterSite.checks,
    ``VisitPath.pureCaller,
    ``GetterSite.routes,
    ``GetterInline.room,
    ``GetterInline.bindEmpty,
    ``GetterInline.runOnce,
    ``GetterInline.finishTerm,
    ``GetterInline.Inactive.clear,
    ``GetterInline.ordinary,
    ``GetterSite.inlineTerm,
    ``GetterInline.retryScan,
    ``GetterSite.retry,
    ``BodyUse.replayGetter,
    ``GetterInline.unpackReceiver,
    ``GetterInline.retryError,
    ``GetterInline.variableBinding,
    ``GetterInline.bindingType.variable,
    ``GetterInline.bindingType.exact,
    ``GetterInline.Tail.selfValue,
    ``widenedGetterSelf,
    ``GetterInline.Tail.ordinary,
    ``GetterInline.Tail.retry,
    ``GetterInline.Tail.boolean,
    ``GetterInline.tailRoom,
    ``GetterInline.bindingType.read,
    ``GetterInline.bindingType.selfValue,
    ``GetterInline.bindingType.localPath,
    ``GetterInline.bindingType.mismatch,
    ``GetterInline.bindingType.field,
    ``widenedGetterFields,
    ``BindingOperand.fromExpected,
    ``storedBindingOperand,
    ``pairBindingOperand,
    ``GetterInline.bindingType.conditional,
    ``conditionalBindingOperand,
    ``replaySite,
    ``Enclosed.bindingPlain,
    ``singletonComponent,
    ``singletonSource,
    ``tupleBindingOperand,
    ``pairComponentOperand,
    ``BindingOperand.precise,
    ``nestedBindingOperand,
    ``BodyUse.getterBinding,
    ``GetterInline.Leaf.tail,
    ``unpackedGetterSelf,
    ``GetterInline.LeafBody.ordinary,
    ``GetterInline.LeafBody.retry,
    ``GetterInline.installedCall,
    ``GetterInline.retry,
    ``GetterOwner.header,
    ``GetterOwner.headerKey,
    ``GetterOwner.soleOwner,
    ``GetterOwner.genericVacant,
    ``GetterOwner.concrete,
    ``GetterOwner.registered,
    ``GetterSite.owner,
    ``Ordinary.registrationCalls,
    ``Ordinary.nominalOwner,
    ``Ordinary.namedReceiver,
    ``Ordinary.registeredReceiver,
    ``GetterOwner.parameter,
    ``GetterSite.parameterLayout,
    ``ReplayHint.exactType,
    ``ReplayHint.result,
    ``ReplayHint.recorded,
    ``ProjectionReplay.atExpected,
    ``ProjectionReplay.guard,
    ``ReplayOperand.regular,
    ``Enclosed.scalarPlain,
    ``ReplayOperand.booleanProjection,
    ``ReplayOperand.suffixProjection,
    ``ReplayOperand.intSource,
    ``ReplayOperand.negSource,
    ``ReplayOperand.notScan,
    ``ReplayOperand.notProjection,
    ``ReplayOperand.integerProjection,
    ``replayBlockScan,
    ``Element.retryIndex,
    ``replayTupleScan,
    ``Items.replayTuple,
    ``ReplayOperand.tupleProjection,
    ``ReplayOperand.blockProjection,
    ``ReplayOperand.componentScan,
    ``ReplayOperand.storedScan,
    ``IfPrefix.progress,
    ``replayIfScan,
    ``IfFirst.replayGuard,
    ``IfFirst.replayThen,
    ``IfFirst.selfHints,
    ``ElsePosition.afterCheck,
    ``ElsePosition.progress,
    ``ProjectionReplay.terminal,
    ``ElsePosition.replayHints,
    ``ElsePosition.replayElse,
    ``ReplayOperand.conditionalProjection,
    ``ReplayOperand.ready,
    ``BodyUse.replayComputed,
    ``Enclosed.replayRead,
    ``Enclosed.replayValue,
    ``Enclosed.replayName,
    ``ReplayOperand.directProjection,
    ``ReplayOperand.componentProjection,
    ``Enclosed.storedReplay,
    ``ReplayOperand.storedProjection,
    ``Enclosed.nominalPlain,
    ``ScanTrace.literalAt,
    ``Enclosed.immediateLayout,
    ``BVLiteral.scanned,
    ``VisitPath.armDigits,
    ``ScanTrace.composite,
    ``ScanTrace.seqLeafScan,
    ``ScanTrace.indexScan,
    ``VisitPath.indexDigits,
    ``VisitPath.seqDigits,
    ``Slot.progress,
    ``Slot.enclosed,
    ``SlotPath.immediateLayout,
    ``collectionExpected,
    ``RowPosition.expected,
    ``ListPosition.zipped,
    ``membershipExpected,
    ``initializerExpected,
    ``Slot.nonliteral,
    ``Slot.scanBudget,
    ``SlotPath.expected,
    ``SlotPath.digits,
    ``ListPosition.fixedHint,
    ``literalWidth,
    ``VisitPath.memberDigits,
    ``directLiteralBounds,
    ``GetterSite.declaration, ``BodyUse.getterTerm,
    ``cleanReceiverPath, ``VisitPath.receiverName,
    ``getterSelfScan, ``BodyUse.directGetter, ``BodyUse.getterArguments, ``BodyUse.markedFields,
    ``SavedAddress.noCrossedType, ``SavedAddress.conversion, ``VisitPath.receiverPlain,
    ``BodyUse.conversion, ``BodyUse.meetInputs,
    ``BodyUse.markedScan, ``BodyUse.markedLiteral,
    ``BodyUse.markedSelf, ``BodyUse.markedBool,
    ``PathForm.paid, ``PathForm.marked, ``BodyUse.markedLocal,
    ``ctorAtPath, ``BodyUse.markedCtor, ``BodyUse.markedPaths,
    ``BodyUse.pendingGetter,
    ``BodyUse.markedSuffix,
    ``Nested.here, ``Nested.component, ``Nested.field, ``Nested.unary, ``Nested.indexed,
    ``Nested.indexKey, ``Nested.endpoint, ``Nested.item,
    ``unaryEnd, ``committedPredicate, ``committedLet,
    ``committedMatching, ``RootSite.boundary, ``Boundary.checked,
    ``Boundary.committed, ``Boundary.enclosed, ``Enclosed.component,
    ``Enclosed.field, ``Enclosed.unary, ``Enclosed.indexed,
    ``Enclosed.indexKey, ``Enclosed.endpoint, ``Enclosed.item,
    ``Enclosed.exit,
    ``RootSite.covered, ``VisitPath.depth,
    ``returnedValue, ``committedGuard, ``committedReturn, ``ActionSlot.rootGuard,
    ``ActionSlot.rootReturn, ``ActionSlot.committed, ``ActionSlot.exit,
    ``RootSite.suffixSlot, ``valueLetHistory, ``actionLetHistory,
    ``SuffixSlot.predicate, ``SuffixSlot.guardLet, ``SuffixSlot.exit, ``ExitSlot.typeAt, ``TypeHistory.ofSlots,
    ``TypeAt.exactType, ``TypeHistory.unhinted, ``TypeHistory.layouts, ``TypeHistory.bases,
    ``FieldsBuilt.concrete, ``FieldsBuilt.specialized, ``FieldsBuilt.unique, ``FieldsBuilt.lookup, ``FieldsBuilt.reads,
    ``bitLayoutNoNat, ``LayoutRecording.argument,
    ``recordStartProgress, ``recordEndProgress,
    ``Initializers.progress, ``Initializers.declaration,
    ``Initializers.cut, ``Initializers.before, ``BodyUse.initializers,
    ``requestedCaller, ``ArmContext.caller, ``NameVisit.caller,
    ``VisitFacts.statement, ``VisitFacts.atStatement, ``NameVisit.progress,
    ``GlobalCtors.later, ``GlobalCtors.entry, ``RootSite.facts, ``VisitFacts.body,
    ``VisitPath.owner, ``VisitPath.bodyRecording,
    ``VisitPath.innerRecording, ``VisitFacts.entry, ``VisitFacts.recording, ``VisitFacts.advance,
    ``VisitPath.facts, ``GlobalCtors.retains, ``Descent.storedTerm,
    ``VisitPath.checkedModel, ``ctorSource, ``CtorSource.bound, ``CtorSource.declared, ``BraceCtor.exclude,
    ``ordinaryRun, ``spreadRun, ``recordInitializers, ``recordPreserves, ``BodyUse.spreadTerm,
    ``ScanTrace.atTypeRoom, ``FieldValues.terms, ``RowValues.children,
    ``ScanTrace.recordRoom, ``recordTuple, ``BodyUse.recordTerm,
    ``fieldRun, ``storedLayout, ``parsedMagnitude, ``PathBudget.digits, ``coerceLayout,
    ``eraseLayout, ``joinedLeftLayout, ``lessRun, ``subsetBinary, ``lessBinary,
    ``Descent.subsetLeft, ``Descent.lessTerm, ``contextIndexRun, ``armOrder.perm, ``plainArmAt, ``guardedMatchRun, ``matchRun,
    ``ArmSteps.rowIndices, ``sourceRows, ``sourceRows_indices, ``ArmSchedule.atIndex,
    ``ArmPlan.translate, ``Descent.matchTerm, ``BoolArms.ordered, ``ArmWork.plan,
    ``ArmSchedule.atArm, ``Stops.always, ``boundLets, ``QueueScan.ordered, ``narrowPattern,
    ``fieldLayouts, ``Payloads.aligned, ``matchPayloads, ``FlatScan.chain, ``ArmScan.plan,
    ``msProtected, ``Frame.entered, ``Frame.matchScope, ``Exports.frame, ``Alternative.root,
    ``Prefix.restore, ``RowAt.mode, ``pickedArm, ``flatLeaf,
    ``ArmHistory.replay, ``ArmHistory.flat, ``PatternFacts.history,
    ``ArmHistory.prepare, ``ChainEnv.keep, ``Frame.held, ``FieldWrites.install,
    ``ScopedDescent.matchBranches]
  for thm in proofs do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
  IO.println s!"Verified {proofs.length} expression axiom reports"

namespace ReceiverFixture
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records

private def ident (x : String) (i : Nat) : Ident := ⟨x,i,i+x.length⟩
private def path (x : String) (i : Nat) : Path := ⟨[ident x i],(ident x i).span⟩
private def ty (x : String) (i : Nat) := TypeExpr.mk (.path (path x i) []) (ident x i).span

private def graph (pred : Expr) (extra : List Item := []) (settings : List ModelEntry := [])
    (derivedTest := false) : Graph :=
  let method (x : String) (i : Nat) :=
    let p : Path := ⟨[ident "State" i,ident x (i+7)],⟨i,i+7+x.length⟩⟩
    Expr.mk (.path p) p.span
  let init : FnItem := ⟨false,.action,ident "init" 80,none,[],ty "State" 90,
    .mk [] (.mk (.struct (path "State" 101) [] [(ident "x" 110,some (.mk (.int 1) ⟨115,116⟩))]
      none) ⟨101,120⟩) ⟨99,122⟩,⟨75,122⟩,[]⟩
  let next : FnItem := ⟨false,.action,ident "next" 185,some ⟨.move,190,194⟩,[],ty "State" 199,
    .mk [] (.mk .selfValue ⟨210,214⟩) ⟨208,216⟩,⟨178,216⟩,[]⟩
  let test : FnItem := ⟨false,.fn,ident "test" 350,some ⟨.move,355,359⟩,[],ty "Bool" 373,
    .mk [] pred ⟨378,409⟩,⟨347,409⟩,[]⟩
  let items : List Item := [
    .struct ⟨ident "State" 33,[],[⟨ident "x" 41,ty "Int" 45,⟨41,48⟩⟩],
      if derivedTest then [test] else [],⟨26,62⟩⟩,
    .impl { ty := ident "State" 68, typeParams := [], traitPath := none, traitArgs := [],
            tyArgs := [], span := ⟨63,410⟩, items := if derivedTest then [init,next] else [init,next,test] },
    .model ⟨ident "demo" 425,none,settings ++ [.set (ident "init" 432) (method "init" 440) ⟨432,452⟩,
      .set (ident "next" 460) (method "next" 468) ⟨460,480⟩,
      .set (ident "invariants" 500) (.mk (.seq [method "test" 515]) ⟨514,527⟩) ⟨500,528⟩],
      ⟨419,530⟩⟩]
  ⟨"nested.spock",".",["demo"],[("demo",none)],[⟨"nested.spock",some "nested",⟨items ++ extra⟩⟩]⟩

-- State::test(self) { { let y = 1; y in 1..=2 } }
#eval show IO Unit from do
  let bind := Stmt.let_ (.mk (.path (path "y" 387)) ⟨387,388⟩) none
    (.mk (.int 1) ⟨391,392⟩) ⟨383,393⟩
  let bounds := Expr.mk (.range (.mk (.int 1) ⟨400,401⟩) (.mk (.int 2) ⟨404,405⟩) true) ⟨400,405⟩
  let member := Expr.mk (.binary .in_ (.mk (.path (path "y" 395)) ⟨395,396⟩) bounds) ⟨395,405⟩
  let nested := Expr.mk (.block (.mk [bind] member ⟨381,407⟩)) ⟨381,407⟩
  let g := graph nested
  let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
  let .ok rs := BodyLimits.roots st | throw <| IO.userError "nested range lost root selection"
  let .ok () := BodyLimits.scan st | throw <| IO.userError "nested range failed the selected scan"
  let [⟨r,_⟩] := rs.tests | throw <| IO.userError "missing receiver predicate"
  let outer := (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn
  let child := outer.bind "y"
  unless outer.self.isSome && outer.locals.isEmpty && child.locals.lookup "y" == some (outer.name "y") &&
      child.tyAtRec child.unit bounds.sp == some (.set .int) && (bvAt child bounds.sp).isNone do
    throw <| IO.userError "nested let lost receiver context or range recording"
  let term ← IO.ofExcept (tr 998 .empty (fun _ => none) outer nested)
  unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e == .ok (.bool true) do
    throw <| IO.userError "nested range membership did not evaluate to true"
  IO.println "Checked a receiver predicate with range membership after a nested let"

example (b : Check.St) (c : Cx) (s p q : Span) :
    ReplayOperand b c (.mk (.block (.mk [] (.mk .selfValue s) p)) q) := by
  exact .block rfl (.direct .self)

example (b : Check.St) (c : Cx) (s t p q i : Span) :
    ReplayOperand b c (.mk (.component
      (.mk (.tuple [.mk .selfValue s,.mk .selfValue t]) p) 1 i) q) := by
  apply ReplayOperand.component
  apply ReplayOperand.tuple
  intro d u e m n pos
  cases pos with
  | here => exact .direct .self
  | later _ tail =>
    cases tail with
    | here => exact .direct .self
    | later _ last => cases last

example (b : Check.St) (c : Cx) (r s t p : Span) :
    ReplayOperand b c (.mk (.tuple
      [.mk (.bool true) r,.mk (.bitVec "1u8") s,.mk .selfValue t]) p) := by
  apply ReplayOperand.tuple
  intro d u e m n pos
  cases pos with
  | here => exact .boolean
  | later _ tail =>
    cases tail with
    | here => exact .suffix
    | later _ rest =>
      cases rest with
      | here => exact .direct .self
      | later _ last => cases last

private theorem beforeSelf {b : Check.St} {c : Cx} {x : Expr} {s t : Span}
    (first : ReplayOperand b c x) :
    ReplayOperand b c (.mk (.tuple [x,.mk .selfValue s]) t) := by
  apply ReplayOperand.tuple
  intro d u e m n pos
  cases pos with
  | here => exact first
  | later _ tail =>
    cases tail with
    | here => exact .direct .self
    | later _ last => cases last

example (b : Check.St) (c : Cx) (r s t : Span) :
    ReplayOperand b c (.mk (.tuple [.mk (.int 1) r,.mk .selfValue s]) t) :=
  beforeSelf .integer

example (b : Check.St) (c : Cx) (p r s t : Span) :
    ReplayOperand b c (.mk (.tuple [.mk (.unary .neg (.mk (.int 1) p)) r,.mk .selfValue s]) t) :=
  beforeSelf .negative

example (b : Check.St) (c : Cx) (p r s t : Span) :
    ReplayOperand b c (.mk (.tuple [.mk (.unary .not (.mk (.bool true) p)) r,.mk .selfValue s]) t) :=
  beforeSelf (.negated .boolean)

example (b : Check.St) (c : Cx) (i : Nat) (g t p e s : Span)
    (owner : b.body.selfTy = .def_ i) :
    ReplayOperand b c (.mk (.if_ (.mk (.bool false) g)
      (.mk [] (.mk .selfValue t) p) (some (.mk .selfValue e))) s) := by
  exact .conditional (by intro _ _ _ eq; cases eq) (fun diff => (diff rfl).elim)
    (fun hint first => first.selfHints hint owner)
    (fun _ => .boolean) (fun _ _ => .direct .self) (fun _ _ => .direct .self)

example (b : Check.St) (c : Cx) (i : Nat) (g n t p e q s : Span)
    (owner : b.body.selfTy = .def_ i) (plain : c.wantAtRec c.unit q = none) :
    ReplayOperand b c (.mk (.if_ (.mk (.unary .not (.mk (.bool false) g)) n)
      (.mk [] (.mk .selfValue t) p) (some (.mk (.block (.mk [] (.mk .selfValue e) q)) q))) s) := by
  exact .conditional (by intro _ _ _ eq; cases eq) (fun _ => plain)
    (fun hint first => first.selfHints hint owner)
    (fun _ => .negated .boolean) (fun _ _ => .direct .self) (fun _ _ => .direct .self)

-- The active getter installs its own signature before replaying the receiver.
private def recursiveReceiver (receiver : Expr) (fuel : Nat) : IO Unit := do
  let field := ident "test" 401
  let pred := Expr.mk (.field receiver field) ⟨380,405⟩
  let st ← IO.ofExcept ((Check.checkModel (graph pred (derivedTest := true)) "demo" true).mapError (·.msg))
  let .ok rs := BodyLimits.roots st | throw <| IO.userError "recursive getter lost selection"
  let .ok () := BodyLimits.scan st | throw <| IO.userError "recursive getter scan failed"
  let [⟨r,_⟩] := rs.tests | throw <| IO.userError "missing recursive predicate"
  let cx := (Cx.forCall st r.unit r.key r.fn.name.text).bindState r.fn
  unless cx.resAtRec r.unit field.span == some (.fn r.key) && cx.active.contains r.key do
    throw <| IO.userError "expected getter dispatch back to the active predicate"
  let (_,layout) ← IO.ofExcept (stateOf st)
  let env := TypedTLA.FnTyEnv.empty.extend r.key layout .bool
  let vars := Pipeline.Model.selfTy layout
  let .error "translator: out of fuel" := tr (fuel-1) env vars cx receiver
    | throw <| IO.userError "receiver skipped a fuel charge"
  let value ← IO.ofExcept (tr fuel env vars cx receiver)
  unless value.ty == layout do throw <| IO.userError "replayed receiver lost the state layout"
  let _ ← IO.ofExcept (statePredFn st layout (fun _ => none) (r.fn,r.unit,r.key))
  pure ()

#eval show IO Unit from do
  let block := Expr.mk (.block (.mk [] (.mk .selfValue ⟨384,388⟩) ⟨382,390⟩)) ⟨382,390⟩
  recursiveReceiver block 3
  IO.println "Checked empty-block receiver replay at the recursive getter fuel boundary"
  let pair := Expr.mk (.tuple [.mk .selfValue ⟨383,387⟩,.mk .selfValue ⟨389,393⟩]) ⟨382,394⟩
  recursiveReceiver (.mk (.component pair 1 ⟨395,396⟩) ⟨382,396⟩) 6
  IO.println "Checked recursive receiver replay through a tuple literal and its second projection"
  let mixed := Expr.mk (.tuple [.mk (.bool true) ⟨381,385⟩,.mk (.bitVec "1u8") ⟨386,389⟩,
    .mk .selfValue ⟨390,394⟩]) ⟨380,395⟩
  recursiveReceiver (.mk (.component mixed 2 ⟨396,397⟩) ⟨380,397⟩) 7
  IO.println "Checked recursive receiver replay past Boolean and fixed-width tuple elements"
  let ints := Expr.mk (.tuple [.mk (.int 1) ⟨383,384⟩,.mk .selfValue ⟨386,390⟩]) ⟨382,391⟩
  recursiveReceiver (.mk (.component ints 1 ⟨392,393⟩) ⟨382,393⟩) 6
  IO.println "Checked recursive receiver replay past an unsuffixed integer"
  let neg := Expr.mk (.unary .neg (.mk (.int 1) ⟨384,385⟩)) ⟨383,385⟩
  let signed := Expr.mk (.tuple [neg,.mk .selfValue ⟨387,391⟩]) ⟨382,392⟩
  recursiveReceiver (.mk (.component signed 1 ⟨393,394⟩) ⟨382,394⟩) 6
  IO.println "Checked recursive receiver replay past a negative integer"
  let inv := Expr.mk (.unary .not (.mk (.bool true) ⟨384,388⟩)) ⟨383,388⟩
  let flags := Expr.mk (.tuple [inv,.mk .selfValue ⟨390,394⟩]) ⟨382,395⟩
  recursiveReceiver (.mk (.component flags 1 ⟨396,397⟩) ⟨382,397⟩) 7
  IO.println "Checked recursive receiver replay past Boolean negation"
  let test := Expr.mk (.unary .not (.mk (.bool false) ⟨382,387⟩)) ⟨381,387⟩
  let yes := Block.mk [] (.mk .selfValue ⟨388,392⟩) ⟨387,393⟩
  let other := Expr.mk (.block (.mk [] (.mk .selfValue ⟨394,398⟩) ⟨393,399⟩)) ⟨393,399⟩
  recursiveReceiver (.mk (.if_ test yes (some other)) ⟨380,399⟩) 5
  IO.println "Checked recursive receiver replay through a Bool guard with a negated test"
  let direct := Expr.mk (.if_ (.mk (.bool false) ⟨381,386⟩) yes
    (some (.mk .selfValue ⟨394,398⟩))) ⟨380,399⟩
  recursiveReceiver direct 4
  IO.println "Checked recursive receiver replay with a direct terminal else"

-- A type parameter can resolve before the reserved formula spelling.
-- The registered watch property resolves State::test. The queued
-- method resolves to an ordinary Int or Bool function in every case.
private def checkQueued (seed answer : ExprKind) (expected : Check.Ty)
    (result : Expr) (skipped : List Expr) : IO Unit := do
  for (name,form) in [("T",none),("Temporal",some false),("Fairness",some true)] do
    let recv := Expr.mk (.seq [.mk seed ⟨384,385⟩]) ⟨383,386⟩
    let call := Expr.mk (.method recv (ident "total" 387) []) ⟨383,394⟩
    let pred := Expr.mk (.binary .eq call (.mk answer ⟨398,399⟩)) ⟨383,399⟩
    let total : FnItem := ⟨false,.fn,ident "total" 570,some ⟨.move,577,581⟩,[],ty name 586,
      .mk [] result ⟨598,611⟩,⟨567,611⟩,[]⟩
    let generic : ImplItem := {
      ty := ident "Seq" 550, typeParams := [ident name 540],
      traitPath := none, traitArgs := [], tyArgs := [ty name 554],
      span := ⟨535,613⟩, items := [total] }
    let ref := Expr.mk (.path (path "watch" 690)) ⟨690,695⟩
    let body := Expr.mk (.path ⟨[ident "State" 660,ident "test" 667],⟨660,671⟩⟩) ⟨660,671⟩
    let watch : FnItem := ⟨false,.fn,ident "watch" 630,none,[],ty "Temporal" 640,
      .mk [] body ⟨658,673⟩,⟨626,673⟩,[]⟩
    let g := graph pred [.impl generic,.fn watch]
      [.set (ident "properties" 675) (.mk (.seq [ref]) ⟨689,696⟩) ⟨675,697⟩]
    let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
    let .ok _ := BodyLimits.roots st | throw <| IO.userError "queued method lost root selection"
    let .ok () := BodyLimits.scan st | throw <| IO.userError "queued method failed the selected scan"
    let [key] := st.callableOrder | throw <| IO.userError "missing queued method"
    let (direct,_) ← IO.ofExcept (Check.fnItems.run st |>.mapError (·.msg))
    let .some (.fn _ out) := st.callables.get? key |
      throw <| IO.userError "queued method did not resolve to an ordinary function"
    let .some (.formula item false 0) := st.callables.get? (st.units[0]!.pre ++ "watch") |
      throw <| IO.userError "missing registered temporal property"
    unless item.name.text == "watch" && direct.any (fun h => h.2.2.name.text == "watch") &&
        !(direct.any fun h => h.2.2.name.text == "total") &&
        BodyHistory.Pass.formulaClass total == form &&
        out == expected && st.monoTy.get? (key,0,result.sp.lo,result.sp.hi) == some expected do
      throw <| IO.userError s!"wrong queued signature or enclosing recording for {name}"
    for x in skipped do
      unless BodyExpr.observations key 0 x.sp st == (none,none,none,none) do
        throw <| IO.userError s!"queued {name} recorded a skipped prefix at {x.sp.lo}..{x.sp.hi}"

#eval show IO Unit from do
  let first := Expr.mk (.binary .add (.mk (.int 1) ⟨600,601⟩) (.mk (.int 2) ⟨604,605⟩)) ⟨600,605⟩
  let sum := Expr.mk (.binary .add first (.mk (.int 3) ⟨608,609⟩)) ⟨600,609⟩
  checkQueued (.int 0) (.int 6) .int sum [first]
  IO.println "Checked skipped additions with ordinary and formula-shaped type parameters"
  for op in [BinaryOp.and,.or] do
    let pair := Expr.mk (.binary op (.mk (.bool true) ⟨600,601⟩) (.mk (.bool false) ⟨603,604⟩)) ⟨600,604⟩
    let triple := Expr.mk (.binary op pair (.mk (.bool true) ⟨606,607⟩)) ⟨600,607⟩
    let chain := Expr.mk (.binary op triple (.mk (.bool false) ⟨609,610⟩)) ⟨600,610⟩
    checkQueued (.bool true) (.bool (op == .or)) .bool chain [pair,triple]
  IO.println "Checked two skipped Boolean prefixes in queued methods alongside a temporal property"

end ReceiverFixture

namespace ScalarPairs
open Surface Pipeline.Surface.Tr

private def start : Check.St := { units := #[default], model := default, record := true }

-- A sibling hint bypasses inferred Some. Rechecking bare would silently
-- drop a real function resolution, even though equality accepts both types.
#eval show IO Unit from do
  for qualified in [false,true] do
    let ids : List Ident := if qualified then [⟨"Option",⟨12,18⟩⟩,⟨"Some",⟨20,24⟩⟩]
      else [⟨"Some",⟨20,24⟩⟩]
    let p : _root_.Surface.Path := ⟨ids,⟨if qualified then 12 else 20,24⟩⟩
    let key := Check.pathText p
    let b := { start with callables := start.callables.insert key (.fn [.int] (.option .nat)) }
    let l := Expr.mk (.call (.mk (.path ⟨[⟨"Some",⟨1,5⟩⟩],⟨1,5⟩⟩) ⟨1,5⟩)
      [.mk none (.mk (.int 0) ⟨6,7⟩)]) ⟨1,8⟩
    let r := Expr.mk (.call (.mk (.path p) p.span)
      [.mk none (.mk (.int 1) ⟨25,26⟩)]) ⟨p.span.lo,27⟩
    let e := Expr.mk (.binary .eq l r) ⟨1,27⟩
    let (v,st) ← IO.ofExcept (((Check.expr e none).run b).mapError (·.msg))
    let (bare,unhinted) ← IO.ofExcept (((Check.expr r none).run b).mapError (·.msg))
    let (own,replayed) ← IO.ofExcept (((Check.expr r (some (.option .nat))).run b).mapError (·.msg))
    let cx : Cx := { st, unit := 0, fn := "shadow" }
    unless v.ty == .bool && cx.tyAtRec 0 r.sp == some (.option .nat) &&
        cx.resAtRec 0 p.span == some (.fn key) && (cx.wantAtRec 0 r.sp).isNone &&
        bare.ty == .option .int && ({ cx with st := unhinted }.resAtRec 0 p.span).isNone &&
        own.ty == .option .nat && { cx with st := replayed }.resAtRec 0 p.span == some (.fn key) do
      throw <| IO.userError s!"lost option-hinted function dispatch for {key}"

-- The qualified constructor may get its option from an alias. Exercise
-- both the first lookup and the cached one against a different sibling.
#eval show IO Unit from do
  let nat := TypeExpr.mk (.path ⟨[⟨"Nat",⟨40,43⟩⟩],⟨40,43⟩⟩ []) ⟨40,43⟩
  let target := TypeExpr.mk (.path ⟨[⟨"Option",⟨33,39⟩⟩],⟨33,39⟩⟩ [nat]) ⟨33,44⟩
  let p : _root_.Surface.Path := ⟨[⟨"Option",⟨12,18⟩⟩,⟨"Some",⟨20,24⟩⟩],⟨12,24⟩⟩
  let l := Expr.mk (.call (.mk (.path ⟨[⟨"Some",⟨1,5⟩⟩],⟨1,5⟩⟩) ⟨1,5⟩)
    [.mk none (.mk (.int 0) ⟨6,7⟩)]) ⟨1,8⟩
  let arg := Expr.mk (.int 1) ⟨25,26⟩
  let r := Expr.mk (.call (.mk (.path p) p.span) [.mk none arg]) ⟨12,27⟩
  let e := Expr.mk (.binary .eq l r) ⟨1,27⟩
  let cold := { start with names := start.names.insert "Option" (.alias target 0) }
  for b in [cold, { cold with aliasTys := cold.aliasTys.insert "Option" (.option .nat) }] do
    let (v,st) ← IO.ofExcept (((Check.expr e none).run b).mapError (·.msg))
    let (own,replayed) ← IO.ofExcept (((Check.expr r (some (.option .nat))).run b).mapError (·.msg))
    unless v.ty == .bool && own.ty == .option .nat do
      throw <| IO.userError "wrong result checking equality with a qualified option constructor"
    for state in [st,replayed] do
      let cx : Cx := { st := state, unit := 0, fn := "alias" }
      unless state.aliasTys.get? "Option" == some (.option .nat) &&
          cx.resAtRec 0 p.span == some (.ctor (.option .nat) 1) &&
          cx.tyAtRec 0 arg.sp == some .nat && cx.tyAtRec 0 r.sp == some (.option .nat) &&
          (cx.wantAtRec 0 r.sp).isNone do
        throw <| IO.userError "option alias replay changed the constructor, payload or conversion"
    let term ← IO.ofExcept (tr 12 .empty (fun _ => none) { st, unit := 0, fn := "alias" } e)
    unless term.ty == .bool do throw <| IO.userError "option alias equality lost its Boolean layout"

private def pair (op : BinaryOp) (left right : ExprKind) : Expr :=
  .mk (.binary op (.mk left ⟨1,4⟩) (.mk right ⟨7,10⟩)) ⟨1,10⟩

private def checkPair (op : BinaryOp) (left right : ExprKind) (operand output : Check.Ty)
    (target : TypedTLA.Ty) : IO Unit := do
  let e := pair op left right
  let (v,st) ← IO.ofExcept (((Check.expr e none).run start).mapError (·.msg))
  unless v.ty == output && st.tyAt.get? (0,1,4) == some operand &&
      st.tyAt.get? (0,7,10) == some operand do
    throw <| IO.userError s!"wrong recorded operand or result type for {repr op}"
  let cx : Cx := { st, unit := 0, fn := "pair" }
  let result ← IO.ofExcept (tr 4 .empty (fun _ => none) cx e)
  unless result.ty == target do throw <| IO.userError s!"wrong translated type for {repr op}"

#eval show IO Unit from do
  let byte := Check.Ty.bv false 8
  for op in [BinaryOp.lt, .gt, .ge] do
    checkPair op (.int 0) (.int 1) .int .bool .bool
    checkPair op (.int 0) (.bitVec "1u8") byte .bool .bool
    checkPair op (.bitVec "1u8") (.int 0) byte .bool .bool
  for op in [BinaryOp.xor, .shl, .shr] do
    checkPair op (.int 0) (.bitVec "1u8") byte byte (.bv .unsigned .w8)
    checkPair op (.bitVec "1u8") (.int 0) byte byte (.bv .unsigned .w8)
  for other in ["1i8", "1u16"] do
    let e := pair .xor (.bitVec "0u8") (.bitVec other)
    if let .ok _ := (Check.expr e none).run start then
      throw <| IO.userError s!"checker accepted 0u8 xor {other}"
  IO.println "Checked scalar comparisons, shifts and xor in both operand orders"

private def checkChain (op : BinaryOp) (first : ExprKind) (operand : Check.Ty)
    (target : TypedTLA.Ty) : IO Unit := do
  let left := pair op first (.int 2)
  let mid := Expr.mk (.binary op left (.mk (.int 3) ⟨13,14⟩)) ⟨1,14⟩
  let e := Expr.mk (.binary op mid (.mk (.int 2) ⟨17,18⟩)) ⟨1,18⟩
  let (v,st) ← IO.ofExcept (((Check.expr e none).run start).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "chain" }
  for site in [left.sp, mid.sp] do
    unless (cx.tyAtRec 0 site).isNone && (cx.wantAtRec 0 site).isNone do
      throw <| IO.userError s!"unexpected recording on a flattened {repr op} intermediate"
  unless v.ty == operand && st.tyAt.get? (0,1,18) == some operand do
    throw <| IO.userError s!"wrong accumulator type for {repr op}"
  for span in [(1,4),(7,10),(13,14),(17,18)] do
    unless st.tyAt.get? (0,span.1,span.2) == some operand do
      throw <| IO.userError s!"wrong {repr op} operand at {repr span}"
  let result ← IO.ofExcept (tr 10 .empty (fun _ => none) cx e)
  unless result.ty == target do throw <| IO.userError s!"wrong translated type for {repr op}"
  let .error msg := tr 9 .empty (fun _ => none) cx e
    | throw <| IO.userError s!"translated {repr op} without fuel for the first operand"
  unless msg == exhausted do throw <| IO.userError s!"unexpected {repr op} failure {msg}"

#eval show IO Unit from do
  for op in [BinaryOp.add, .mul, .div, .rem] do
    checkPair op (.int 6) (.int 2) .int .int .int
    checkPair op (.int 6) (.bitVec "2u8") (.bv false 8) (.bv false 8) (.bv .unsigned .w8)
    checkPair op (.bitVec "6u8") (.int 2) (.bv false 8) (.bv false 8) (.bv .unsigned .w8)
    checkChain op (.int 16) .int .int
    checkChain op (.bitVec "16i16") (.bv true 16) (.bv .signed .w16)
  IO.println "Checked arithmetic pairs and flattened chains at the fuel boundary"

/-- No binary operator can appeal to the remaining-case premise. -/
example (c : Cx) (t : Check.Ty) (l r : Expr) (op : BinaryOp) :
    ¬ Pending c t (.binary op l r) := by
  simp [Pending]

example (c : Cx) (t : Check.Ty) (e : Expr) (p : Span) :
    ¬ Pending c t (.block (.mk [] e p)) := fun h => h .nil

example (c : Cx) (t : Check.Ty) (e : Expr) (p : Span) (x : Ident) :
    ¬ Pending c t (.block (.mk [.let_ (.mk (.path ⟨[x],p⟩) p) none e p] e p)) :=
  fun h => h (.cons (.direct (by intro _ _ bad; contradiction)) .nil)

example (c : Cx) (t : Check.Ty) (e : Expr) (p : Span) (x : Ident) (ann : TypeExpr)
    (hit : Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.PlainReplay c ann e .bool) :
    ¬ Pending c t (.block (.mk [.let_ (.mk (.path ⟨[x],p⟩) p) (some ann) e p] e p)) := by
  intro pending
  apply pending
  refine .cons (.direct ?_) .nil
  intro te ty someEq replay
  cases someEq
  unfold Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.PlainReplay at hit replay
  rw [hit] at replay
  cases replay
  rfl

example (c : Cx) (t : Check.Ty) (e : Expr) (p : Span) (x : Ident) (ann : TypeExpr)
    (hit : Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.PlainReplay c ann e .nat)
    (record : RecordedLayout c e.sp .int) :
    ¬ Pending c t (.block (.mk [.let_ (.mk (.path ⟨[x],p⟩) p) (some ann) e p] e p)) :=
  fun h => h (.cons (.destination hit rfl rfl record) .nil)

example (c : Cx) (t : Check.Ty) (e : Expr) (p : Span) (x : Ident) (ann : TypeExpr)
    (hit : Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.PlainReplay c ann e (.seq .nat))
    (record : c.tyAtRec c.unit e.sp = some (.seq .nat)) :
    ¬ Pending c t (.block (.mk [.let_ (.mk (.path ⟨[x],p⟩) p) (some ann) e p] e p)) := by
  intro h
  apply h
  refine .cons (.destination (σ := .seq .int) hit rfl rfl ?_) .nil
  rw [RecordedLayout,record]
  rfl

-- Different source and destination types no longer require a recorded meet.
example (c : Cx) (t : Check.Ty) (e : Expr) (p : Span) (x : Ident) (ann : TypeExpr)
    (hit : Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.PlainReplay c ann e (.set .nat))
    (record : c.tyAtRec c.unit e.sp = some (.set .int)) :
    ¬ Pending c t (.block (.mk [.let_ (.mk (.path ⟨[x],p⟩) p) (some ann) e p] e p)) := by
  intro h
  apply h
  refine .cons (.destination (σ := .set .int) hit rfl rfl ?_) .nil
  rw [RecordedLayout,record]
  rfl

-- A read at another layout cannot justify this destination.
example (c : Cx) (t : Check.Ty) (e : Expr) (p : Span) (x : Ident) (ann : TypeExpr)
    (hit : Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.PlainReplay c ann e .nat)
    (record : RecordedLayout c e.sp .bool) :
    Pending c t (.block (.mk [.let_ (.mk (.path ⟨[x],p⟩) p) (some ann) e p] e p)) := by
  intro names
  cases names with
  | cons route _ =>
    cases route with
    | direct plain => exact Bool.noConfusion (plain _ _ rfl hit)
    | destination replay _ layout read =>
      have eq := Option.some.inj (Eq.trans (Eq.symm hit) replay)
      cases eq
      cases Option.some.inj (Eq.trans (Eq.symm record) read)
      change some TypedTLA.Ty.int = some TypedTLA.Ty.bool at layout
      contradiction

example (c : Cx) (t : Check.Ty) (x : Expr) (filter : Option Expr) :
    ¬ Pending c t (.setOf x [] filter) := fun pending => pending rfl

example (c : Cx) (t : Check.Ty) (key x : Expr) :
    ¬ Pending c t (.mapOf key x []) := fun pending => pending.1 rfl

example (c : Cx) (t : Check.Ty) (key x : Expr) (bs : List Binder)
    (bad : Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.keyMatches key bs = false) :
    ¬ Pending c t (.mapOf key x bs) := by
  intro pending
  exact Bool.noConfusion (bad.symm.trans pending.2)

example (c : Cx) (t : Check.Ty) (x : Expr) (filter : Option Expr) :
    ¬ Pending c t (.seqOf x [] filter) := fun pending => pending

example (c : Cx) (t : Check.Ty) (x : Expr) (filter : Option Expr) (bs : List Binder)
    (dom : Domain) (sp : Span) (ps : List Pattern) :
    ¬ Pending c t (.seqOf x (.mk (.mk (.tuple ps) sp) dom sp :: bs) filter) := by
  rintro ⟨_,_,_,_,_,_,_,eq,_⟩
  cases eq

example (c : Cx) (t : Check.Ty) (x : Expr) (filter : Option Expr) (bs : List Binder)
    (dom : Domain) (path sp binder : Span) (id : Ident) (miss : c.patTyRec c.unit sp = none) :
    ¬ Pending c t (.seqOf x (.mk (.mk (.path ⟨[id],path⟩) sp) dom binder :: bs) filter) := by
  rintro ⟨_,_,_,_,_,_,_,eq,hit,_⟩
  cases eq
  rw [miss] at hit
  contradiction

example (c : Cx) (t : Check.Ty) (x : Expr) (filter : Option Expr) (bs : List Binder)
    (dom : Domain) (path sp binder : Span) (id : Ident) (u : Check.Ty) (σ : TypedTLA.Ty)
    (hit : c.patTyRec c.unit sp = some u) (lay : c.lay u = .ok σ) :
    Pending c t (.seqOf x (.mk (.mk (.path ⟨[id],path⟩) sp) dom binder :: bs) filter) :=
  ⟨id,path,sp,dom,binder,u,σ,rfl,hit,lay⟩

private def checkContainers (op : BinaryOp) (empty singleton : ExprKind)
    (ty : Check.Ty) (target : TypedTLA.Ty) : IO Unit := do
  let left := pair op empty singleton
  let e := Expr.mk (.binary op left (.mk empty ⟨13,15⟩)) ⟨1,15⟩
  for want in [none, some ty] do
    let (v,st) ← IO.ofExcept (((Check.expr e want).run start).mapError (·.msg))
    let cx : Cx := { st, unit := 0, fn := "containers" }
    unless v.ty == ty && (cx.tyAtRec 0 left.sp).isNone && (cx.wantAtRec 0 left.sp).isNone do
      throw <| IO.userError s!"wrong accumulator or recorded prefix for {repr op}"
    for span in [(1,4),(7,10),(13,15),(1,15)] do
      unless st.tyAt.get? (0,span.1,span.2) == some ty do
        throw <| IO.userError s!"lost {repr op} container at {repr span}"
    let result ← IO.ofExcept (tr 16 .empty (fun _ => none) cx e)
    unless result.ty == target do throw <| IO.userError s!"wrong layout for {repr op}"
  let bad := pair op empty empty
  if let .ok _ := (Check.expr bad none).run start then
    throw <| IO.userError s!"accepted two empty operands of {repr op} without an expectation"

#eval show IO Unit from do
  let flag := Expr.mk (.bool true) ⟨8,9⟩
  checkContainers .concat (.seq []) (.seq [flag]) (.seq .bool) (.seq .bool)
  checkPair .sub (.int 9) (.int 1) .int .int .int
  for op in [BinaryOp.sub, .union, .intersect] do
    checkContainers op (.set []) (.set [flag]) (.set .bool) (.set .bool)
    checkPair op (.int 3) (.bitVec "2u8") (.bv false 8) (.bv false 8) (.bv .unsigned .w8)
    checkChain op (.bitVec "9u8") (.bv false 8) (.bv .unsigned .w8)
  IO.println "Checked typed chains with inferred and expected containers and skipped bit-vector prefixes"

private def checkProjection (e : Expr) (base : Span) (source result : Check.Ty)
    (target : TypedTLA.Ty) : IO Unit := do
  let (v,st) ← IO.ofExcept (((Check.expr e none).run start).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "project" }
  unless v.ty == result && cx.tyAtRec 0 base == some source do
    throw <| IO.userError "unexpected checked projection or recorded base type"
  let term ← IO.ofExcept (tr 20 .empty (fun _ => none) cx e)
  unless term.ty == target do throw <| IO.userError "unexpected projected layout"

#eval show IO Unit from do
  let flag := Expr.mk (.bool true) ⟨2,6⟩
  let count := Expr.mk (.int 7) ⟨7,8⟩
  let byte := Expr.mk (.bitVec "3u8") ⟨9,12⟩
  let base := Expr.mk (.tuple [flag,count,byte]) ⟨1,13⟩
  let atIndex := fun i => Expr.mk (.component base i ⟨14,15⟩) ⟨1,15⟩
  let tupleTy := Check.Ty.tuple [.bool,.int,.bv false 8]
  checkProjection (atIndex 1) base.sp tupleTy .int .int
  checkProjection (atIndex 2) base.sp tupleTy (.bv false 8) (.bv .unsigned .w8)
  if let .ok _ := (Check.expr (atIndex 3) none).run start then
    throw <| IO.userError "component past the last tuple slot was accepted"
  let seq := Expr.mk (.seq [flag]) ⟨1,7⟩
  let index := fun x k => Expr.mk (.index x k) ⟨1,24⟩
  let offset := Expr.mk (.int 0) ⟨18,19⟩
  checkProjection (index seq offset) seq.sp (.seq .bool) .bool .bool
  let table := Expr.mk (.map [(byte,flag)]) ⟨1,14⟩
  checkProjection (index table offset) table.sp (.map (.bv false 8) .bool) .bool .bool
  let set := Expr.mk (.set [byte]) ⟨8,13⟩
  let groups := Expr.mk (.map [(set,flag)]) ⟨1,14⟩
  let probe := Expr.mk (.set [offset]) ⟨17,20⟩
  checkProjection (index groups probe) groups.sp (.map (.set (.bv false 8)) .bool) .bool .bool
  for x in [seq,table] do
    let bad := index x (.mk (.bool false) ⟨18,23⟩)
    if let .ok _ := (Check.expr bad none).run start then
      throw <| IO.userError "Boolean key accepted for a numeric domain"
  IO.println "Checked tuple projections, sequence offsets and typed map keys"

private def checkSkipped (mono synthetic : Bool) : IO Unit := do
  let left := pair .add (.bitVec "9u8") (.int 1)
  let e := Expr.mk (.binary .add left (.mk (.int 2) ⟨13,14⟩)) ⟨1,14⟩
  let owner := "test"
  let initial := { start with within := some owner, inMono := mono, synthetic }
  for op in [BinaryOp.and, .or, .implies] do
    let prefixExpr := pair op (.bool true) (.bool false)
    let chain := Expr.mk (.binary op prefixExpr (.mk (.bool true) ⟨13,14⟩)) ⟨1,14⟩
    let (_,recorded) ← IO.ofExcept (((Check.expr chain none).run initial).mapError (·.msg))
    let context : Cx := { st := recorded, unit := 0, fn := owner, key := owner }
    let expected := if op == .implies then some Check.Ty.bool else none
    unless context.tyAtRec 0 prefixExpr.sp == expected &&
        (context.wantAtRec 0 prefixExpr.sp).isNone && context.tyAtRec 0 chain.sp == some .bool do
      throw <| IO.userError s!"wrong Boolean prefix recording for {repr op}"
    let term ← IO.ofExcept (tr 7 .empty (fun _ => none) context chain)
    unless term.ty == .bool do throw <| IO.userError "Boolean chain lost its layout"
  let (_,st) ← IO.ofExcept (((Check.expr e none).run initial).mapError (·.msg))
  unless observations owner 0 left.sp st == (none,none,none,none) do
    throw <| IO.userError "a skipped add had a type or coercion write"
  let cx : Cx := { st, unit := 0, fn := owner, key := owner }
  unless cx.tyAtRec 0 e.sp == some (.bv false 8) do
    throw <| IO.userError "missing instance recording on the outer add"
  let result ← IO.ofExcept (tr 7 .empty (fun _ => none) cx e)
  unless result.ty == .bv .unsigned .w8 do
    throw <| IO.userError "instance width lost across skipped add"
  let four := Expr.mk (.binary .add e (.mk (.int 3) ⟨17,18⟩)) ⟨1,18⟩
  let (_,finalState) ← IO.ofExcept (((Check.expr four none).run initial).mapError (·.msg))
  for skipped in [left,e] do
    unless observations owner 0 skipped.sp finalState == (none,none,none,none) do
      throw <| IO.userError "a four-operand chain recorded a skipped prefix"
  let finalCx := { cx with st := finalState }
  unless finalCx.tyAtRec 0 four.sp == some (.bv false 8) do
    throw <| IO.userError "four-operand add lost the enclosing width"

#eval show IO Unit from do
  checkSkipped false false
  checkSkipped true false
  checkSkipped false true
  IO.println "Checked arithmetic and Boolean prefixes in ordinary, instance and synthetic recordings"

open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits in
#eval show IO Unit from do
  let byte := Check.Ty.bv true 8
  let target := TypedTLA.Ty.bv .signed .w8
  let pos := Expr.mk (.int 127) ⟨5,8⟩
  let neg := Expr.mk (.unary .neg (.mk (.int 128) ⟨6,9⟩)) ⟨5,9⟩
  for e in [pos,neg] do
    let (_,st) ← IO.ofExcept (((Check.expr e (some byte)).run start).mapError (·.msg))
    let cx : Cx := { st, unit := 0, fn := "constant", consts := ["limit"] }
    let sc : ScanCx := ⟨cx,Thunk.mk fun _ => some st⟩
    unless cx.tyAtRec 0 e.sp == some byte && Failure.immediate cx e do
      throw <| IO.userError "expected an immediate i8 recording"
    let .ok () := Failure.destination 0 sc 2 byte e
      | throw <| IO.userError "immediate destination needed a recursive scan"
    let .error _ := Failure.destination 0 sc 1 byte e
      | throw <| IO.userError "immediate destination skipped its expected-type step"
    let _ ← IO.ofExcept (trDest 2 .empty (fun _ => none) cx byte target e)
    let .error msg := trDest 1 .empty (fun _ => none) cx byte target e
      | throw <| IO.userError "translated an immediate destination below its fuel boundary"
    unless msg == exhausted do throw <| IO.userError msg
  IO.println "Checked immediate i8 destinations at both signed limits with two fuel steps"

private def checkFuelBoundary (e : Expr) (want : Option Check.Ty) (source : Check.Ty)
    (target : TypedTLA.Ty) (fuel : Nat) (expected : Option Bool := none) : IO Unit := do
  let (v,st) ← IO.ofExcept (((Check.expr e want).run start).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "literal" }
  unless v.ty == source && cx.tyAtRec 0 e.sp == some source do
    throw <| IO.userError "wrong result or recording at the fuel boundary"
  let term ← IO.ofExcept (tr fuel .empty (fun _ => none) cx e)
  unless term.ty == target do throw <| IO.userError "wrong layout at the fuel boundary"
  if let some answer := expected then
    unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e ==
        .ok (.bool answer) do
      throw <| IO.userError s!"wrong result at fuel {fuel}, expected {answer}"
  let .error msg := tr (fuel-1) .empty (fun _ => none) cx e
    | throw <| IO.userError "translated below the expected fuel boundary"
  unless msg == exhausted do throw <| IO.userError s!"unexpected failure below the fuel boundary {msg}"

#eval show IO Unit from do
  let yes := Block.mk [] (.mk (.bool true) ⟨9,13⟩) ⟨8,14⟩
  let other := Expr.mk (.bool false) ⟨20,25⟩
  let cond (flag : Bool) (tail : Option Expr) :=
    Expr.mk (.if_ (.mk (.bool flag) ⟨3,7⟩) yes tail) ⟨1,25⟩
  for flag in [true,false] do
    checkFuelBoundary (cond flag (some other)) none .bool .bool 4 (some flag)
  let .error err := (Check.expr (cond true none) none).run start
    | throw <| IO.userError "accepted a value conditional without an else"
  unless err.msg == "an `if` that has a value needs an `else`" do
    throw <| IO.userError s!"wrong missing else error {err.msg}"
  IO.println "Checked both conditional outcomes, the block fuel boundary and a missing else"
  let wrapped := Expr.mk (.block (.mk [] other ⟨19,26⟩)) ⟨19,26⟩
  let e := Expr.mk (.if_ (.mk (.bool false) ⟨3,8⟩) yes (some wrapped)) ⟨1,26⟩
  checkFuelBoundary e none .bool .bool 5 (some false)
  let (_,st) ← IO.ofExcept (((Check.expr e none).run start).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "stripped" }
  unless cx.tyAtRec 0 other.sp == some .bool && (cx.tyAtRec 0 wrapped.sp).isNone &&
      (cx.wantAtRec 0 wrapped.sp).isNone do
    throw <| IO.userError "expected just the tail recording in an empty else block"
  IO.println "Checked a stripped else block, its tail recording and the extra translator fuel"

#eval show IO Unit from do
  let yes := Block.mk [] (.mk (.seq []) ⟨10,12⟩) ⟨9,13⟩
  let first := Expr.mk (.bool false) ⟨3,8⟩
  let seed := Expr.mk (.seq [.mk (.int 1) ⟨30,31⟩]) ⟨29,32⟩
  let nested := Expr.mk (.if_ (.mk (.bool true) ⟨23,27⟩) (.mk [] seed ⟨28,33⟩)
    (some (.mk (.seq []) ⟨39,41⟩))) ⟨20,41⟩
  for (other,fuel) in [(seed,6),(nested,9)] do
    let e := Expr.mk (.if_ first yes (some other)) ⟨1,other.sp.hi⟩
    checkFuelBoundary e none (.seq .int) (.seq .int) fuel
    let (_,st) ← IO.ofExcept (((Check.expr e none).run start).mapError (·.msg))
    let cx : Cx := { st, unit := 0, fn := "branch" }
    unless cx.tyAtRec 0 ⟨10,12⟩ == some (.seq .int) &&
        cx.tyAtRec 0 other.sp == some (.seq .int) do
      throw <| IO.userError "missing inferred sequence type at a conditional branch"
    let term ← IO.ofExcept (tr fuel .empty (fun _ => none) cx e)
    unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e ==
        .ok (.seq [.int 1]) do
      throw <| IO.userError "wrong branch after checking a later sibling first"
  IO.println "Checked conditional inference from a later block and from the final else"

open Pipeline.Surface.Tr.Fragment.Whole.Records in
#eval show IO Unit from do
  let path (x : String) (sp : Span) : Path := ⟨[⟨x,sp⟩],sp⟩
  let bind (x : String) (p : Span) ann e sp := Stmt.let_ (.mk (.path (path x p)) p) ann e sp
  let flag := bind "x" ⟨7,8⟩ none (.mk (.bool true) ⟨9,13⟩) ⟨6,14⟩
  let arm := Block.mk [] (.mk (.bool true) ⟨53,57⟩) ⟨52,58⟩
  let join : Span := ⟨47,69⟩
  let row := Expr.mk (.if_ (.mk (.path (path "x" ⟨50,51⟩)) ⟨50,51⟩) arm
    (some (.mk (.bool false) ⟨64,69⟩))) join
  let chain := Expr.mk (.if_ (.mk (.bool false) ⟨31,36⟩)
    (.mk [] (.mk (.bool false) ⟨38,43⟩) ⟨37,44⟩) (some row)) ⟨28,69⟩
  let init := bind "y" ⟨24,25⟩ none chain ⟨20,70⟩
  let result := Expr.mk (.path (path "y" ⟨71,72⟩)) ⟨71,72⟩
  let check := fun (ss : List Stmt) (tail : Expr) (marked : Bool) => do
    let block := Block.mk ss tail ⟨0,73⟩
    let (_,st) ← IO.ofExcept (((Check.block block (some .bool)).run start).mapError (·.msg))
    let cx : Cx := { st, unit := 0, fn := "joined" }
    let q : BodyLimits.ScanCx := ⟨cx,Thunk.mk fun _ => some st⟩
    unless cx.tyAtRec 0 join == some .bool &&
        cx.wantAtRec 0 join == (if marked then some .nat else none) &&
        BodyLayout.valueBudget q 8 join == (if marked then 6 else 7) do
      throw <| IO.userError s!"wrong nested join recording or budget, marked={marked}, budget={BodyLayout.valueBudget q 8 join}"
  check [flag,init] result false
  check [flag] chain false
  -- Deliberately violate span injectivity. The earlier Nat conversion
  -- survives the Boolean type stamp and costs an extra translation step.
  let nat := TypeExpr.mk (.path (path "Nat" ⟨18,21⟩) []) ⟨18,21⟩
  let one := bind "a" ⟨2,3⟩ none (.mk (.int 1) ⟨4,5⟩) ⟨1,6⟩
  let clash := bind "z" ⟨16,17⟩ (some nat) (.mk (.path (path "a" ⟨23,24⟩)) join) ⟨15,27⟩
  check [one,flag,clash] chain true
  IO.println "Checked nested join vacancy in a let and tail and the extra charge at a reused span"

#eval show IO Unit from do
  let name := Pattern.mk (.path ⟨[⟨"x",⟨8,9⟩⟩],⟨8,9⟩⟩) ⟨8,9⟩
  let ref := Expr.mk (.path ⟨[⟨"x",⟨2,3⟩⟩],⟨2,3⟩⟩) ⟨2,3⟩
  let two := Expr.mk (.int 2) ⟨14,15⟩
  let one := Expr.mk (.int 1) ⟨17,18⟩
  let literal := ExprKind.seq [two,one,.mk (.int 2) ⟨20,21⟩]
  let closed := ExprKind.set [one,two]
  let empty := ExprKind.range two one true
  let untyped := Binder.mk name (.in_ (.mk (.seq []) ⟨13,22⟩)) ⟨8,22⟩
  let .error err := (Check.expr (.mk (.seqOf ref [untyped] none) ⟨1,23⟩) none).run start
    | throw <| IO.userError "accepted an empty sequence domain without a type"
  unless err.msg == "an empty sequence needs a type here, such as a field's" do
    throw <| IO.userError s!"wrong empty sequence domain error {err.msg}"
  for (kind,fuel,values) in [(literal,6,[2,1,2]),(closed,8,[1,2]),(empty,6,[])] do
    let binder := Binder.mk name (.in_ (.mk kind ⟨13,22⟩)) ⟨8,22⟩
    let e := Expr.mk (.seqOf ref [binder] none) ⟨1,23⟩
    checkFuelBoundary e none (.seq .int) (.seq .int) fuel
    let (_,st) ← IO.ofExcept (((Check.expr e none).run start).mapError (·.msg))
    let cx : Cx := { st, unit := 0, fn := "fold" }
    let term ← IO.ofExcept (tr fuel .empty (fun _ => none) cx e)
    let result := TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e
    unless result == .ok (.seq (values.map TypedTLA.Val.int)) do
      throw <| IO.userError s!"wrong comprehension result at fuel {fuel}, expected {values}"
  IO.println "Checked sequence fold order, repeated elements, closed sets and empty ranges"

#eval show IO Unit from do
  let leaf (x : Expr) (f : Option Expr) := Expr.mk (.seqOf x [] f) ⟨1,16⟩
  let one := Expr.mk (.int 1) ⟨2,3⟩
  let cond (b : Bool) := Expr.mk (.bool b) ⟨9,14⟩
  for include? in [none,some true,some false] do
    let e := leaf one (include?.map cond)
    checkFuelBoundary e none (.seq .int) (.seq .int) 4
    let (_,st) ← IO.ofExcept (((Check.expr e none).run start).mapError (·.msg))
    let cx : Cx := { st, unit := 0, fn := "comprehension" }
    let term ← IO.ofExcept (tr 4 .empty (fun _ => none) cx e)
    let result := TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e
    let expected := if include? == some false then [] else [TypedTLA.Val.int 1]
    unless result == .ok (.seq expected) do
      throw <| IO.userError "wrong sequence for a binder-free comprehension"
  let byte := Check.Ty.bv false 8
  checkFuelBoundary (leaf one none) (some (.seq byte)) (.seq byte) (.seq (.bv .unsigned .w8)) 3
  checkFuelBoundary (leaf one (some (cond true))) (some (.seq byte))
    (.seq byte) (.seq (.bv .unsigned .w8)) 4
  let bad := leaf one (some (.mk (.int 0) ⟨9,10⟩))
  if let .ok _ := (Check.expr bad none).run start then
    throw <| IO.userError "accepted an integer comprehension filter"
  IO.println "Checked binder-free sequence comprehensions, filters and literal fuel"

#eval show IO Unit from do
  let inner := Expr.mk (.block (.mk [] (.mk (.bool true) ⟨3,4⟩) ⟨2,5⟩)) ⟨2,5⟩
  let outer := Expr.mk (.block (.mk [] inner ⟨1,6⟩)) ⟨1,6⟩
  checkFuelBoundary inner none .bool .bool 3 (some true)
  checkFuelBoundary outer (some .bool) .bool .bool 5 (some true)
  let empty := Expr.mk (.seq []) ⟨3,5⟩
  let seqBlock := Expr.mk (.block (.mk [] empty ⟨2,6⟩)) ⟨2,6⟩
  checkFuelBoundary seqBlock (some (.seq .bool)) (.seq .bool) (.seq .bool) 4
  IO.println "Checked nested block tails and inherited expectations at the fuel boundary"

#eval show IO Unit from do
  let path (sp : Span) : Path := ⟨[⟨"x",sp⟩],sp⟩
  let bindName (sp : Span) (e : Expr) (s : Span) :=
    Stmt.let_ (.mk (.path (path sp)) sp) none e s
  let ref (sp : Span) := Expr.mk (.path (path sp)) sp
  let first := bindName ⟨5,6⟩ (.mk (.bool false) ⟨9,14⟩) ⟨1,15⟩
  let second := bindName ⟨20,21⟩ (.mk (.unary .not (ref ⟨25,26⟩)) ⟨24,26⟩) ⟨16,27⟩
  let e := Expr.mk (.block (.mk [first,second] (ref ⟨28,29⟩) ⟨0,30⟩)) ⟨0,30⟩
  checkFuelBoundary e (some .bool) .bool .bool 8 (some true)
  IO.println "Checked nested let shadowing and RHS scope at the fuel boundary"

#eval show IO Unit from do
  let path (x : String) (sp : Span) : Path := ⟨[⟨x,sp⟩],sp⟩
  let ref (sp : Span) := Expr.mk (.path (path "x" sp)) sp
  let named (sp : Span) (ty : String) (pos : Span) (e : Expr) (s : Span) :=
    Stmt.let_ (.mk (.path (path "x" sp)) sp)
      (some (.mk (.path (path ty pos) []) pos)) e s
  let init := named ⟨15,16⟩ "Bool" ⟨18,22⟩ (.mk (.bool false) ⟨25,30⟩) ⟨11,31⟩
  let inner := named ⟨36,37⟩ "Bool" ⟨39,43⟩ (.mk (.unary .not (ref ⟨47,48⟩)) ⟨46,48⟩) ⟨32,49⟩
  let branch := Block.mk [init,inner] (ref ⟨50,51⟩) ⟨9,53⟩
  let cond := Expr.mk (.if_ (.mk (.bool true) ⟨3,7⟩) branch (some (.mk (.bool false) ⟨59,64⟩))) ⟨0,64⟩
  checkFuelBoundary cond (some .bool) .bool .bool 9 (some true)
  IO.println "Checked an annotated shadowing then block at the conditional fuel boundary"
  let first := named ⟨5,6⟩ "Bool" ⟨8,12⟩ (.mk (.bool false) ⟨15,20⟩) ⟨1,21⟩
  let second := named ⟨26,27⟩ "Bool" ⟨29,33⟩ (.mk (.unary .not (ref ⟨37,38⟩)) ⟨36,38⟩) ⟨22,39⟩
  let e := Expr.mk (.block (.mk [first,second] (ref ⟨40,41⟩) ⟨0,42⟩)) ⟨0,42⟩
  checkFuelBoundary e (some .bool) .bool .bool 8 (some true)
  let literal := Expr.mk (.int 2) ⟨13,14⟩
  let block (ty : String) := Expr.mk (.block (.mk
    [named ⟨5,6⟩ ty ⟨8,10⟩ literal ⟨1,15⟩] (ref ⟨16,17⟩) ⟨0,18⟩)) ⟨0,18⟩
  checkFuelBoundary (block "u8") none (.bv false 8) (.bv .unsigned .w8) 5
  if let .ok _ := (Check.expr (block "Bool") none).run start then
    throw <| IO.userError "accepted an integer under a Bool let annotation"
  IO.println "Checked nested annotations with shadowing and literal narrowing"

#eval show IO Unit from do
  let path (x : String) (sp : Span) : Path := ⟨[⟨x,sp⟩],sp⟩
  let ref (x : String) (sp : Span) := Expr.mk (.path (path x sp)) sp
  let nat := TypeExpr.mk (.path (path "Nat" ⟨21,24⟩) []) ⟨21,24⟩
  let seq := TypeExpr.mk (.path (path "Seq" ⟨17,20⟩) [nat]) ⟨17,25⟩
  let block (earlier : List Stmt) (ty : TypeExpr) (rhs : Expr) :=
    let bind := Stmt.let_ (.mk (.path (path "y" ⟨14,15⟩)) ⟨14,15⟩) (some ty) rhs ⟨10,32⟩
    Expr.mk (.block (.mk (earlier ++ [bind]) (ref "y" ⟨33,34⟩) ⟨0,35⟩)) ⟨0,35⟩
  let lit := Expr.mk (.int 1) ⟨29,30⟩
  checkFuelBoundary (block [] nat lit) none .nat .int 6
  let .block yes := (block [] nat lit).k
    | throw <| IO.userError "expected the annotated Nat block"
  let cond := Expr.mk (.if_ (.mk (.bool true) ⟨2,6⟩) yes (some (.mk (.int 2) ⟨42,43⟩))) ⟨0,43⟩
  checkFuelBoundary cond none .int .int 7
  let (_,st) ← IO.ofExcept (((Check.expr cond none).run start).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "join" }
  unless cx.tyAtRec 0 ⟨33,34⟩ == some .nat && cx.tyAtRec 0 ⟨42,43⟩ == some .int do
    throw <| IO.userError "lost the distinct branch types at the integer join"
  let term ← IO.ofExcept (tr 7 .empty (fun _ => none) cx cond)
  unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e == .ok (.int 1) do
    throw <| IO.userError "widening the result changed the selected Nat value"
  IO.println "Checked a Nat then block joined with an Int else at the fuel boundary"
  let otherwise (e : Expr) := Expr.mk (.if_ (.mk (.bool false) ⟨2,7⟩) yes (some e)) ⟨0,43⟩
  let direct := otherwise (.mk (.int 2) ⟨42,43⟩)
  let (_,st) ← IO.ofExcept (((Check.expr direct none).run start).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "direct" }
  let term ← IO.ofExcept (tr 7 .empty (fun _ => none) cx direct)
  unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e == .ok (.int 2) do
    throw <| IO.userError "expected the direct else after the annotated then block"
  if let .ok _ := (Check.expr (otherwise (ref "y" ⟨42,43⟩)) none).run start then
    throw <| IO.userError "then-local y leaked to the direct else"
  IO.println "Checked a direct else after leaving the then scope and rejected a leaked local"
  checkFuelBoundary (block [] seq (.mk (.seq [lit]) ⟨28,31⟩)) none (.seq .nat) (.seq .int) 9
  for negative in [false,true] do
    let one := Expr.mk (.int 1) ⟨7,8⟩
    let rhs := if negative then Expr.mk (.unary .neg one) ⟨6,8⟩ else one
    let first := Stmt.let_ (.mk (.path (path "x" ⟨3,4⟩)) ⟨3,4⟩) none rhs ⟨1,9⟩
    let x := ref "x" ⟨28,29⟩
    let e := block [first] nat x
    checkFuelBoundary e none .nat .int 9
    let (_,st) ← IO.ofExcept (((Check.expr e none).run start).mapError (·.msg))
    let cx : Cx := { st, unit := 0, fn := "natLet" }
    unless cx.tyAtRec 0 x.sp == some .int && cx.wantAtRec 0 x.sp == some .nat do
      throw <| IO.userError "missing the Int to Nat coercion on the nested let RHS"
    let term ← IO.ofExcept (tr 9 .empty (fun _ => none) cx e)
    let result := TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e
    unless result == (if negative then .err else .ok (.int 1)) do
      throw <| IO.userError "wrong Nat conversion of a bound integer"
  IO.println "Checked scalar Nat, recorded conversions and nested Nat identity at the fuel boundary"

open Pipeline.Surface.Tr.Fragment.Whole.Records in
#eval show IO Unit from do
  let cx : Cx := { st := start, unit := 0, fn := "natParts" }
  let shape (t : Check.Ty) := Check.Ty.tuple [.option t,.set t,.map .int t]
  let src := shape .int
  let dst := shape .nat
  let sp : Span := ⟨1,21⟩
  let .ok () := BodyLimits.conversion cx sp 3 src dst
    | throw <| IO.userError "conversion scan rejected a three-level Nat check"
  let .error problem := BodyLimits.conversion cx sp 2 src dst
    | throw <| IO.userError "conversion scan missed the innermost Nat check"
  unless problem.kind == .limit .natDepth do
    throw <| IO.userError "wrong limit on a short Nat conversion"
  for (a,b,c) in [(1,2,3),(-1,2,3),(1,-2,3),(1,2,-3)] do
    let opt := Tm.inr .bool (Tm.intLit a)
    let set := Tm.setInsert (Tm.intLit b) (Tm.setEmpty .int)
    let table := Tm.mapUpdate (Tm.mapEmpty .int .int) (Tm.intLit (-4)) (Tm.intLit c)
    let input : STm .empty (fun _ => none) := ⟨_,Tm.pair opt (Tm.pair set table)⟩
    let some _ ← IO.ofExcept (natParts cx 3 _ src dst input)
      | throw <| IO.userError "lost the nested Nat predicates"
    let .error msg := natParts cx 2 _ src dst input
      | throw <| IO.userError "translated the tuple without fuel for the Nat leaves"
    unless msg == exhausted do throw <| IO.userError msg
    let term ← IO.ofExcept (natMeet cx src dst input)
    let result := TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e
    let expected := if a < 0 || b < 0 || c < 0 then TypedTLA.EvalRes.err else
      .ok (.pair (.inr (.int a)) (.pair (.set [.int b]) (.map [(.int (-4),.int c)])))
    unless result == expected do
      throw <| IO.userError s!"incorrect nested Nat conversion at {a}, {b}, {c}"
  IO.println "Checked Nat depth and negative option payloads, set elements and map values in tuples"

#eval show IO Unit from do
  let member := fun x r => Expr.mk (.binary .in_ x r) ⟨1,17⟩
  let x := Expr.mk (.int 2) ⟨1,2⟩
  let bytes := Expr.mk (.bitVec "2i8") ⟨1,4⟩
  let lo := Expr.mk (.int 1) ⟨9,10⟩
  let hi := Expr.mk (.int 2) ⟨13,14⟩
  let set := fun xs => Expr.mk (.set xs) ⟨7,16⟩
  -- An untyped literal set probes with Int. Only the bit-vector
  -- element skips expectedV, and its literals translate directly.
  checkFuelBoundary (member x (set [lo,hi])) none .bool .bool 7 (some true)
  let neg := Expr.mk (.unary .neg lo) ⟨8,10⟩
  checkFuelBoundary (member bytes (set [neg,hi])) none .bool .bool 6 (some true)
  -- Empty braces need the element first. A typed set supplies the
  -- element type in the opposite direction.
  checkFuelBoundary (member x (set [])) none .bool .bool 4 (some false)
  let typed := set [.mk (.bitVec "2i8") ⟨9,12⟩]
  checkFuelBoundary (member x typed) none .bool .bool 6 (some true)
  for incl in [false,true] do
    let bounds := Expr.mk (.range lo hi incl) ⟨9,14⟩
    checkFuelBoundary (member x bounds) none .bool .bool 4 (some incl)
  if let .ok _ := (Check.expr (member (.mk (.bool true) ⟨1,5⟩) typed) none).run start then
    throw <| IO.userError "membership accepted a Boolean element in a bit-vector set"
  IO.println "Checked membership probes, typed sets and both range endpoints at the fuel boundary"

#eval show IO Unit from do
  let first := (Expr.mk (.bitVec "1u8") ⟨1,4⟩, Expr.mk (.bitVec "3i16") ⟨6,10⟩)
  let k := Expr.mk (.int 4) ⟨12,13⟩
  let v := Expr.mk (.unary .neg (.mk (.int 1) ⟨16,17⟩)) ⟨15,17⟩
  let table := fun xs => Expr.mk (.map xs) ⟨0,18⟩
  let source := Check.Ty.map (.bv false 8) (.bv true 16)
  let target := TypedTLA.Ty.map (.bv .unsigned .w8) (.bv .signed .w16)
  checkFuelBoundary (table [first,(k,v)]) none source target 4
  checkFuelBoundary (table []) (some source) source target 2
  let flag := Expr.mk (.bool true) ⟨12,14⟩
  for xs in [[],[first,(flag,v)],[first,(k,.mk (.bool false) ⟨15,17⟩)]] do
    if let .ok _ := (Check.expr (table xs) none).run start then
      throw <| IO.userError "accepted an untyped empty map or a mismatched row"
  IO.println "Checked typed empty maps and independent key and value expectations"

-- #493. Both evaluators get the same rows. Give each occurrence its own span.
private def mapRows {α : Type} (int : Int → Span → α) (second : Int) : List (α × α) :=
  [(int 1 ⟨1,2⟩,int 10 ⟨6,8⟩),(int second ⟨10,11⟩,int 20 ⟨15,17⟩)]

private def irMap (second : Int) : SpockIR.Expr :=
  .mk (.map (mapRows (fun i _ => SpockIR.Expr.mk (.int i) 0) second)) 1

example (c : SpockIR.Ctx) :
    SpockIR.eval c SpockIR.maxDepth #[] (irMap 1) =
      .error (.undefined "a map literal with a key twice") := by
  rw [SpockIR.eval,show SpockIR.budget = (SpockIR.budget-2)+2 by decide]
  simp only [irMap,mapRows,SpockIR.evalF,List.forIn_cons,List.forIn_nil]
  rfl

example (c : SpockIR.Ctx) :
    SpockIR.eval c SpockIR.maxDepth #[] (irMap 2) =
      .ok (.map [(.int 1,.int 10),(.int 2,.int 20)]) := by
  rw [SpockIR.eval,show SpockIR.budget = (SpockIR.budget-2)+2 by decide]
  simp only [irMap,mapRows,SpockIR.evalF,List.forIn_cons,List.forIn_nil]
  rfl

private def translatedMap (second : Int) : IO TypedTLA.EvalRes := do
  let rows := mapRows (fun i sp => Expr.mk (.int i) sp) second
  let e := Expr.mk (.map rows) ⟨0,18⟩
  let (v,st) ← IO.ofExcept (((Check.expr e none).run start).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "mapLiteral" }
  unless v.ty == .map .int .int && cx.tyAtRec 0 e.sp == some v.ty do
    throw <| IO.userError "unexpected map result or recording"
  let term ← IO.ofExcept (tr 5 .empty (fun _ => none) cx e)
  unless term.ty == .map .int .int do throw <| IO.userError "wrong map layout"
  return TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e

-- The guarded translation rejects the duplicate at evaluation time.
#eval show IO Unit from do
  unless (← translatedMap 2) == .ok (.map [(.int 1,.int 10),(.int 2,.int 20)]) do
    throw <| IO.userError "distinct map keys did not preserve both entries"
  unless (← translatedMap 1) == .err do
    throw <| IO.userError "duplicate map key unexpectedly evaluated"
  IO.println "Checked #493 duplicate map key rejection in TypedTLA and SpockIR"

#eval show IO Unit from do
  let empty := Expr.mk (.seq []) ⟨1,3⟩
  let nonempty := Expr.mk (.seq [.mk (.int 1) ⟨6,7⟩]) ⟨5,8⟩
  let nested := Expr.mk (.seq [empty,nonempty]) ⟨0,9⟩
  checkFuelBoundary nested none (.seq (.seq .int)) (.seq (.seq .int)) 8
  checkFuelBoundary empty (some (.seq .bool)) (.seq .bool) (.seq .bool) 2
  let braces := Expr.mk (.set []) ⟨1,3⟩
  checkFuelBoundary braces (some (.set .int)) (.set .int) (.set .int) 2
  checkFuelBoundary braces (some (.map .int .bool)) (.map .int .bool) (.map .int .bool) 1
  let byte := Expr.mk (.bitVec "3u8") ⟨1,4⟩
  let lit := Expr.mk (.int 1) ⟨6,7⟩
  let bits := Expr.mk (.set [byte,lit]) ⟨0,8⟩
  let target := TypedTLA.Ty.set (.bv .unsigned .w8)
  checkFuelBoundary bits none (.set (.bv false 8)) target 4
  let (_,st) ← IO.ofExcept (((Check.expr bits none).run start).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "bits" }
  let _ ← IO.ofExcept (trAt 4 .empty (fun _ => none) cx target bits)
  let .error msg := trAt 3 .empty (fun _ => none) cx target bits
    | throw <| IO.userError "typed bit-vector set translated below its fuel boundary"
  unless msg == exhausted do throw <| IO.userError s!"unexpected set failure {msg}"
  let flag := Expr.mk (.bool true) ⟨6,10⟩
  -- The checker gives an empty list the chosen sibling type. The
  -- EmptyLiteralType scan must exclude the Boolean layout here.
  let wrong := Expr.mk (.seq [empty,flag]) ⟨0,11⟩
  let (_,st) ← IO.ofExcept (((Check.expr wrong none).run start).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "wrong" }
  unless cx.tyAtRec 0 empty.sp == some .bool do
    throw <| IO.userError "empty list did not inherit the later sibling type"
  let .error msg := tr 8 .empty (fun _ => none) cx wrong
    | throw <| IO.userError "translated an empty sequence as a Boolean"
  unless msg == "translator: a sequence literal not of a sequence type" do
    throw <| IO.userError s!"unexpected empty sequence failure {msg}"
  for e in [empty,braces,Expr.mk (.seq [byte,flag]) ⟨0,11⟩,
      Expr.mk (.set [byte,flag]) ⟨0,11⟩] do
    if let .ok _ := (Check.expr e none).run start then
      throw <| IO.userError "accepted missing context or incompatible siblings"
  IO.println "Checked sibling inference, empty collections and fixed-width sets"

-- The right path has type Option Nat and the sibling context is
-- Option Int. Replaying expectedV here would introduce a coercion.
private def checkOptionPair (op : BinaryOp) : IO Unit := do
  let initial := { start with body :=
    { ctx := .fn, scopes := [[("a",.option .int,.none),("b",.option .nat,.none)]] } }
  let lhs := Expr.mk (.path ⟨[⟨"a",⟨1,2⟩⟩],⟨1,2⟩⟩) ⟨1,2⟩
  let rhs := Expr.mk (.path ⟨[⟨"b",⟨6,7⟩⟩],⟨6,7⟩⟩) ⟨6,7⟩
  let (_,single) ← IO.ofExcept (((Check.expr rhs (some (.option .int))).run initial).mapError (·.msg))
  unless single.wantAt.get? (0,6,7) == some (.option .int) do
    throw <| IO.userError "missing coercion on the standalone option"
  let e := Expr.mk (.binary op lhs rhs) ⟨1,7⟩
  let (v,st) ← IO.ofExcept (((Check.expr e none).run initial).mapError (·.msg))
  let cx := ((Cx.forCall st 0 "options" "options").bind "a").bind "b"
  unless v.ty == .bool && cx.tyAtRec 0 rhs.sp == some (.option .nat) &&
      (cx.wantAtRec 0 rhs.sp).isNone do
    throw <| IO.userError s!"unexpected sibling recording for {repr op}"
  let layout ← IO.ofExcept (cx.lay (.option .int))
  let env : TypedTLA.TyEnv := fun _ => none
  let env := (env.extend (cx.name "a") layout).extend (cx.name "b") layout
  let term ← IO.ofExcept (tr 5 .empty env cx e)
  unless term.ty == .bool do throw <| IO.userError "option comparison lost its Boolean result"

#eval show IO Unit from do
  let byte := Check.Ty.bv false 8
  let empty := fun sp => Expr.mk (.seq []) sp
  let values := fun sp item => Expr.mk (.seq [.mk (.int 1) item]) sp
  let sum := Expr.mk (.binary .add (.mk (.int 1) ⟨6,7⟩) (.mk (.int 2) ⟨10,11⟩)) ⟨6,11⟩
  for op in [BinaryOp.eq, .ne] do
    checkOptionPair op
    checkPair op (.int 0) (.bitVec "1u8") byte .bool .bool
    checkPair op (.bitVec "1u8") (.int 0) byte .bool .bool
    -- Check the right side first without obtaining a fixed width.
    checkFuelBoundary (.mk (.binary op (.mk (.int 0) ⟨1,2⟩) sum) ⟨1,11⟩) none .bool .bool 7
    -- The nonempty sequence needs four units of value fuel. Only the
    -- right side pays for trAt when neither operand is a bit vector.
    checkFuelBoundary (.mk (.binary op (values ⟨1,4⟩ ⟨2,3⟩) (empty ⟨8,10⟩)) ⟨1,10⟩) none .bool .bool 6
    checkFuelBoundary (.mk (.binary op (empty ⟨1,3⟩) (values ⟨7,10⟩ ⟨8,9⟩)) ⟨1,10⟩) none .bool .bool 7
    for bad in [pair op (.bool true) (.int 1), pair op (.bitVec "1i8") (.bitVec "1u8")] do
      if let .ok _ := (Check.expr bad none).run start then
        throw <| IO.userError s!"accepted incompatible operands for {repr op}"
  IO.println "Checked equality and inequality across operand orders and fuel boundaries"

-- #440 round 13. A one-field State has its field's layout. The
-- component sees the extra trAt only for the fixed-width layout.
private def checkRecordEquality (op : BinaryOp) (field : Check.Ty)
    (layout : TypedTLA.Ty) (fuel : Nat) : IO Unit := do
  let initial := { start with
    types := #[⟨"State",.struct [⟨"x",field⟩]⟩], typeUnits := #[0]
    body := { ctx := .fn, hasSelf := true, selfTy := .def_ 0 } }
  let xs := Expr.mk (.tuple [.mk .selfValue ⟨1,5⟩,.mk (.bool true) ⟨7,11⟩]) ⟨0,12⟩
  let lhs := Expr.mk (.component xs 0 ⟨13,14⟩) ⟨0,14⟩
  let rhs := Expr.mk .selfValue ⟨18,22⟩
  let e := Expr.mk (.binary op lhs rhs) ⟨0,22⟩
  let (v,st) ← IO.ofExcept (((Check.expr e none).run initial).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "test", self := some "s" }
  let env : TypedTLA.TyEnv := fun x => if x == "s" then some layout else none
  unless v.ty == .bool && cx.tyAtRec 0 lhs.sp == some (.def_ 0) &&
      cx.tyAtRec 0 rhs.sp == some (.def_ 0) && equalityFuel cx lhs rhs fuel true == 6 do
    throw <| IO.userError s!"wrong operand type or fuel for {repr op} on a single-field record"
  let term ← IO.ofExcept (tr fuel .empty env cx e)
  unless term.ty == .bool do throw <| IO.userError "wrong record comparison result"
  let .error msg := tr (fuel-1) .empty env cx e
    | throw <| IO.userError s!"record comparison {repr op} succeeded below its fuel boundary"
  unless msg == exhausted do throw <| IO.userError s!"unexpected record comparison failure {msg}"

#eval show IO Unit from do
  for op in [BinaryOp.eq, .ne] do
    checkRecordEquality op (.bv false 8) (.bv .unsigned .w8) 9
    checkRecordEquality op .bool .bool 8
  IO.println "Checked single-field record comparisons at the bit-vector and Boolean fuel boundaries"

#eval show IO Unit from do
  let item := Expr.mk (.int 1) ⟨1,2⟩
  let xs := Expr.mk (.seq [item]) ⟨0,3⟩
  checkFuelBoundary xs (some (.seq .nat)) (.seq .nat) (.seq .int) 4
  let (_,st) ← IO.ofExcept (((Check.expr xs (some (.seq .nat))).run start).mapError (·.msg))
  unless st.tyAt.get? (0,1,2) == some .nat do
    throw <| IO.userError "expected the element's Int recording to narrow to Nat"
  let initial := { start with body := { ctx := .fn, scopes := [[("m",.map .nat .nat,.none)]] } }
  let base := Expr.mk (.path ⟨[⟨"m",⟨0,1⟩⟩],⟨0,1⟩⟩) ⟨0,1⟩
  let key := Expr.mk (.int 1) ⟨2,3⟩
  let e := Expr.mk (.index base key) ⟨0,4⟩
  let (v,st) ← IO.ofExcept (((Check.expr e none).run initial).mapError (·.msg))
  let cx := (Cx.forCall st 0 "index" "index").bind "m"
  unless v.ty == .nat && cx.tyAtRec 0 key.sp == some .nat do
    throw <| IO.userError "expected a Nat key and result"
  let env : TypedTLA.TyEnv := fun _ => none
  let term ← IO.ofExcept (tr 3 .empty (env.extend (cx.name "m") (.map .int .int)) cx e)
  unless term.ty == .int do throw <| IO.userError "Nat map indexing lost its Int layout"
  IO.println "Checked Nat recordings with Int layouts in sequences and map indexing"

-- The resolution belongs to the inner name even when the enclosing
-- expression is larger. Exercise both write policies on repeated visits.
private def checkLocalPath (mono synthetic : Bool) : IO Unit := do
  let p : Path := ⟨[⟨"f",⟨1,2⟩⟩],⟨1,2⟩⟩
  let e := Expr.mk (.path p) ⟨0,3⟩
  let base := { start with
    within := some "read", inMono := mono, synthetic
    callables := start.callables.insert "f" (.fn [] .int) }
  let .error err := (Check.expr e none).run base
    | throw <| IO.userError "accepted a bare function as a value"
  unless err.msg.contains "is a function" do throw <| IO.userError err.msg
  let initial := { base with body := { ctx := .fn, scopes := [[("f",.bool,.none)],[("f",.int,.none)]] } }
  -- An ordinary entry can coexist with a different instance resolution.
  let initial ← if mono || synthetic then do
    let ordinary := { initial with inMono := false, synthetic := false }
    let (_,prior) ← IO.ofExcept (((Check.noteRes p.span (.fn "f")).run ordinary).mapError (·.msg))
    pure { prior with inMono := mono, synthetic }
  else pure initial
  let (_,once) ← IO.ofExcept (((Check.expr e none).run initial).mapError (·.msg))
  let (v,st) ← IO.ofExcept (((Check.expr e none).run once).mapError (·.msg))
  let cx := (Cx.forCall st 0 "read" "read").bind "f"
  let owner := if mono || synthetic then some "read" else none
  let other := Cx.forCall st 0 "other" "other"
  let fallback := if mono || synthetic then Check.Res.fn "f" else .local_ "f"
  unless other.resAtRec 0 p.span == some fallback do
    throw <| IO.userError "instance recording changed another owner's fallback"
  unless v.ty == .bool && cx.resAtRec 0 p.span == some (.local_ "f") &&
      (cx.resAtRec 0 e.sp).isNone && cx.tyAtRec 0 e.sp == some .bool &&
      !st.resClash.contains (owner,0,1,2) do
    throw <| IO.userError "lost the inner binding or recorded a spurious conflict"
  let env : TypedTLA.TyEnv := fun _ => none
  let t ← IO.ofExcept (tr 2 .empty (env.extend (cx.name "f") .bool) cx e)
  unless t.ty == .bool do throw <| IO.userError "wrong shadowing path layout"
  let (_,prior) ← IO.ofExcept (((Check.noteRes p.span (.fn "f")).run initial).mapError (·.msg))
  let (_,clash) ← IO.ofExcept (((Check.expr e none).run prior).mapError (·.msg))
  let crossed := Cx.forCall clash 0 "read" "read"
  let kept := if mono || synthetic then Check.Res.fn "f" else .local_ "f"
  unless crossed.resAtRec 0 p.span == some kept && clash.resClash.contains (owner,0,1,2) do
    throw <| IO.userError "conflicting write did not retain the expected resolution and flag"
  let .error problem := Fragment.Whole.Records.BodyLimits.resolution crossed p.span
    | throw <| IO.userError "a conflicting path passed the resolution scan"
  unless problem.kind == .limit .siteConflict do throw <| IO.userError "wrong path refusal"

private def checkNullary (initial : Check.St) (e : Expr) (want : Option Check.Ty)
    (site : Span) (ty : Check.Ty) (index : Nat) (layout : TypedTLA.Ty) : IO Check.St := do
  let (v,st) ← IO.ofExcept (((Check.expr e want).run initial).mapError (·.msg))
  let cx := Cx.forCall st 0 "read" "read"
  unless v.ty == ty && cx.resAtRec 0 site == some (.ctor ty index) do
    throw <| IO.userError "unexpected nullary constructor type or slot"
  let t ← IO.ofExcept (tr 2 .empty (fun _ => none) cx e)
  unless t.ty == layout do throw <| IO.userError "wrong nullary constructor layout"
  let .error msg := tr 1 .empty (fun _ => none) cx e
    | throw <| IO.userError "translated a path without its extra fuel step"
  unless msg == exhausted do throw <| IO.userError msg
  return st

#eval show IO Unit from do
  checkLocalPath false false
  checkLocalPath true false
  checkLocalPath false true
  let path (x : String) (lo : Nat) : Path := ⟨[⟨x,lo,lo+x.length⟩],lo,lo+x.length⟩
  let ty (x : String) (lo : Nat) := TypeExpr.mk (.path (path x lo) []) ⟨lo,lo+x.length⟩
  let item : TypeItem := ⟨⟨"Choice",0,6⟩,[⟨"T",7,8⟩],.variant [
    ⟨⟨"Value",12,17⟩,.positional [ty "T" 18],⟨12,20⟩⟩,
    ⟨⟨"Empty",23,28⟩,.none,⟨23,28⟩⟩],⟨0,28⟩⟩
  let initial := { start with
    within := some "read", inMono := true
    genericTypes := start.genericTypes.insert "Choice" (item,0) }
  let p := path "Choice" 30
  let member (name : String) := Expr.mk
    (.genericPath p [ty "Int" 39] (some ⟨name,45,50⟩)) ⟨30,50⟩
  let st ← checkNullary initial (member "Empty") none p.span (.def_ 0) 1 (.sum .int .bool)
  let empty := path "Empty" 54
  let _ ← checkNullary st (.mk (.path empty) empty.span) (some (.def_ 0)) empty.span
    (.def_ 0) 1 (.sum .int .bool)
  let explicit : Check.St := { start with
    types := #[⟨"ResultType",.variant [⟨"Value",[⟨"0",.int⟩]⟩,⟨"Empty",[]⟩]⟩]
    typeUnits := #[0], names := start.names.insert "ResultType" (.def_ 0)
    ctors := start.ctors.insert "Empty" [(0,1)] }
  let qualified : Path := ⟨[⟨"ResultType",65,75⟩,⟨"Empty",77,82⟩],⟨65,82⟩⟩
  for name in [empty,qualified] do
    let _ ← checkNullary explicit (.mk (.path name) name.span) none name.span
      (.def_ 0) 1 (.sum .int .bool)
  IO.println "Checked global and qualified nullary paths at the second slot"
  let opt := path "None" 60
  let _ ← checkNullary st (.mk (.path opt) opt.span) (some (.option .int)) opt.span
    (.option .int) 0 (.sum .bool .int)
  let .error err := (Check.expr (member "Value") none).run initial
    | throw <| IO.userError "accepted a constructor missing its payload"
  unless err.msg.contains "takes fields" do throw <| IO.userError err.msg
  let atoms := { start with
    types := #[⟨"Color",.atoms ["red","blue"]⟩]
    atoms := start.atoms.insert "blue" [(0,1)]
    atomBases := [(["red","blue"],5)] }
  let blue := path "blue" 70
  let e := Expr.mk (.path blue) blue.span
  let .error forbidden := (Check.expr e none).run atoms
    | throw <| IO.userError "accepted a model atom inside a function"
  unless forbidden.msg.contains "is an atom" do throw <| IO.userError forbidden.msg
  let model := { atoms with body := { ctx := .const true } }
  let (v,st) ← IO.ofExcept (((Check.expr e none).run model).mapError (·.msg))
  let cx := Cx.forCall st 0 "read" "read"
  unless v.ty == .def_ 0 && cx.resAtRec 0 blue.span == some (.atom 0 1) do
    throw <| IO.userError "wrong atom owner or index"
  let t ← IO.ofExcept (tr 2 .empty (fun _ => none) cx e)
  unless t.ty == .atom && t.tm.e == .atomLit 6 do
    throw <| IO.userError "lost the atom base or index"
  let color : Ident := ⟨"Color",80,85⟩
  let shade : Ident := ⟨"Shade",90,95⟩
  let file : _root_.Surface.File := ⟨[
    .type ⟨color,[],.atoms,color.span⟩,
    .struct ⟨⟨"Box",100,103⟩,[],[⟨⟨"tag",104,107⟩,ty "Int" 108,⟨104,111⟩⟩],[],⟨100,112⟩⟩,
    .type ⟨shade,[],.atoms,shade.span⟩,
    .type ⟨⟨"Token",115,120⟩,[],.variant [⟨⟨"Done",121,125⟩,.none,⟨121,125⟩⟩],⟨115,126⟩⟩]⟩
  let input := { start with
    units := #[{ (default : Check.SrcUnit) with file }]
    model := { start.model with entries := [
      .atoms color [⟨"blue",130,134⟩] ⟨128,135⟩,
      .atoms shade [⟨"red",140,143⟩,⟨"blue",145,149⟩] ⟨138,150⟩] }
    atomBases := [(["blue"],2),(["red","blue"],7)]
    body := { ctx := .const true } }
  let (_,declared) ← IO.ofExcept ((Check.declareTypes.run input).mapError (·.msg))
  let (_,defined) ← IO.ofExcept ((Check.defineTypes.run declared).mapError (·.msg))
  let .error _ := (Check.expr e none).run defined
    | throw <| IO.userError "ambiguous atom accepted without an expected type"
  for (owner,index,literal) in [(0,0,2),(2,1,8)] do
    let (v,out) ← IO.ofExcept (((Check.expr e (some (.def_ owner))).run defined).mapError (·.msg))
    let cx := Cx.forCall out 0 "read" "read"
    unless v.ty == .def_ owner && cx.resAtRec 0 blue.span == some (.atom owner index) do
      throw <| IO.userError "shared label picked a different atom declaration"
    let t ← IO.ofExcept (tr 2 .empty (fun _ => none) cx e)
    unless t.ty == .atom && t.tm.e == .atomLit literal do
      throw <| IO.userError "type definitions changed the selected atom layout"
  IO.println "Checked lexical shadowing, resolution conflicts and nullary paths with mixed payloads"

open Pipeline.Surface.Tr.Fragment.Whole.Records

private def checkIntrinsic (mono synthetic : Bool) : IO Unit := do
  let key := "intrinsic"
  let initial := { start with within := some key, inMono := mono, synthetic }
  let cx := fun st => Cx.forCall st 0 key key
  let lit := Expr.mk (.int 7) ⟨1,2⟩
  let (v,inner) ← IO.ofExcept (((Check.exprInner lit (some .nat)).run initial).mapError (·.msg))
  let (_,final) ← IO.ofExcept (((Check.expectedV lit v (some .nat)).run inner).mapError (·.msg))
  unless v.ty == .int && (cx inner).tyAtRec 0 lit.sp == some .int &&
      (cx final).tyAtRec 0 lit.sp == some .nat do
    throw <| IO.userError "expected an intrinsic Int followed by in-place Nat narrowing"
  let sum := Expr.mk (.binary .add (.mk (.int 1) ⟨16,17⟩) (.mk (.int 2) ⟨18,19⟩)) ⟨16,19⟩
  let (_,met) ← IO.ofExcept (((Check.expr sum (some .nat)).run final).mapError (·.msg))
  if mono || synthetic then
    -- Same unit and span, with an occupied ordinary fallback. Observe
    -- all four tables since an effective read can hide a stale write.
    let plain := { initial with inMono := false, synthetic := false }
    let (_,prior) ← IO.ofExcept (((Check.expr sum (some .nat)).run plain).mapError (·.msg))
    let same := Expr.mk (.int 7) sum.sp
    let (_,narrow) ← IO.ofExcept (((Check.expr same (some .nat)).run
      { prior with inMono := mono, synthetic }).mapError (·.msg))
    unless observations key 0 sum.sp narrow == (some .int,some .nat,some .nat,none) do
      throw <| IO.userError "keyed narrowing changed the ordinary type or destination"
    let flag := Expr.mk (.bool true) sum.sp
    let (_,seed) ← IO.ofExcept (((Check.expr flag none).run plain).mapError (·.msg))
    let (_,coerced) ← IO.ofExcept (((Check.expr sum (some .nat)).run
      { seed with inMono := mono, synthetic }).mapError (·.msg))
    unless observations key 0 sum.sp coerced == (some .bool,some .int,none,some .nat) do
      throw <| IO.userError "keyed coercion changed the ordinary Bool recording"
  let expected : Option Check.Ty × Option Check.Ty × Option Check.Ty × Option Check.Ty :=
    if mono || synthetic then (none,some .int,none,some .nat)
    else (some .int,none,some .nat,none)
  unless observations key 0 sum.sp met == expected do
    throw <| IO.userError "the Nat coercion and its Int source must use the same recording table"
  let flag := Expr.mk (.bool true) ⟨5,9⟩
  let tuple := Expr.mk (.tuple [flag]) ⟨4,11⟩
  let (_,one) ← IO.ofExcept (((Check.expr tuple none).run final).mapError (·.msg))
  unless (cx one).tyAtRec 0 tuple.sp == some (.tuple [.bool]) do
    throw <| IO.userError "lost the singleton tuple type at its unhinted base"
  let byte := Expr.mk (.bitVec "1u8") flag.sp
  let .ok () := BodyLimits.site (cx one) flag.sp
    | throw <| IO.userError "rejected the original Bool site"
  let clash := (Check.exprInner byte none).run one
  if mono || synthetic then
    let (raw,other) ← IO.ofExcept (clash.mapError (·.msg))
    unless raw.ty == .bv false 8 && (cx other).tyAtRec 0 flag.sp == some .bool &&
        other.monoClash.contains (key,0,flag.sp.lo,flag.sp.hi) do
      throw <| IO.userError "a conflicting instance write must retain the original Bool"
    let .error {kind := .limit .siteConflict, key := owner, span, ..} := BodyLimits.site (cx other) flag.sp
      | throw <| IO.userError "the scanner accepted a stale Bool for a bit-vector operand"
    unless owner == key && span == flag.sp do throw <| IO.userError "wrong instance conflict site"
  else
    let .error diag := clash | throw <| IO.userError "the checker accepted an ordinary type conflict"
    unless diag.span == flag.sp && diag.msg.contains "different types" do
      throw <| IO.userError diag.msg

#eval show IO Unit from do
  checkIntrinsic false false
  checkIntrinsic true false
  checkIntrinsic false true
  IO.println "Checked intrinsic types, literal narrowing and same-span conflicts in all recording modes"

-- A stored hit wins even if a derived key is present. A miss
-- records that key on the field identifier alone.
private def readX := Expr.mk (.field (.mk .selfValue ⟨1,5⟩) ⟨"x",6,7⟩) ⟨1,7⟩

private def fieldStart (fs : List Check.Field) : Check.St := { start with
  types := #[⟨"State",.struct fs⟩], typeUnits := #[0], derived := [(0,"x","getX",.int)]
  body := { ctx := .fn, hasSelf := true, selfTy := .def_ 0 } }

private def checkStored (fs : List Check.Field) (ts : List TypedTLA.Ty) : IO Unit := do
  let (v,st) ← IO.ofExcept (((Check.expr readX none).run (fieldStart fs)).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "test", self := some "s" }
  unless v.ty == .bool && cx.tyAtRec 0 ⟨1,5⟩ == some (.def_ 0) &&
      (cx.resAtRec 0 ⟨6,7⟩).isNone do
    throw <| IO.userError "stored field lost priority to a derived key"
  let env : TypedTLA.TyEnv := fun x => if x == "s" then some (Pipeline.Surface.Front.tupTy ts) else none
  let term ← IO.ofExcept (tr 3 .empty env cx readX)
  unless term.ty == .bool do throw <| IO.userError "wrong layout for stored field"
  let .error msg := tr 2 .empty env cx readX
    | throw <| IO.userError "stored field succeeded below its fuel boundary"
  unless msg == exhausted do throw <| IO.userError s!"unexpected field failure {msg}"

#eval show IO Unit from do
  let x : Check.Field := ⟨"x",.bool⟩
  let y : Check.Field := ⟨"y",.int⟩
  let z : Check.Field := ⟨"z",.bv false 8⟩
  checkStored [x] [.bool]
  checkStored [x,y] [.bool,.int]
  checkStored [y,x,z] [.int,.bool,.bv .unsigned .w8]
  checkStored [z,y,x] [.bv .unsigned .w8,.int,.bool]
  let initial := fieldStart [y]
  let (v,st) ← IO.ofExcept (((Check.expr readX none).run initial).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "test", self := some "s" }
  unless v.ty == .int && cx.resAtRec 0 ⟨6,7⟩ == some (.fn "getX") &&
      (cx.resAtRec 0 readX.sp).isNone do
    throw <| IO.userError "missing derived resolution at the field name"
  if let .ok _ := (Check.expr readX none).run { initial with derived := [] } then
    throw <| IO.userError "accepted a field without a stored or derived declaration"
  IO.println "Checked stored field priority, projection layouts, fuel and derived resolution"

#eval show IO Unit from do
  let p : Path := ⟨[⟨"Self",0,4⟩],⟨0,4⟩⟩
  let field : Ident := ⟨"x",7,8⟩
  let input := Expr.mk (.int 3) ⟨10,11⟩
  for singleton in [false,true] do
    let fs : List Check.Field := if singleton then [⟨"x",.int⟩] else []
    let gs := if singleton then [(field,some input)] else []
    let initial : Check.St := { start with
      types := #[⟨"UnitOrInt",.struct fs⟩], typeUnits := #[0]
      body := { ctx := .fn, owner := some (.def_ 0) } }
    let e := Expr.mk (.struct p [] gs none) ⟨0,13⟩
    let (v,st) ← IO.ofExcept (((Check.expr e none).run initial).mapError (·.msg))
    let cx : Cx := { st, unit := 0, fn := "construct" }
    unless v.ty == .def_ 0 && cx.tyAtRec 0 e.sp == some (.def_ 0) do
      throw <| IO.userError "missing record owner at the literal site"
    let fuel := if singleton then 5 else 2
    let term ← IO.ofExcept (tr fuel .empty (fun _ => none) cx e)
    unless term.ty == (if singleton then .int else .bool) do
      throw <| IO.userError "unexpected record layout"
    let .error msg := tr (fuel-1) .empty (fun _ => none) cx e
      | throw <| IO.userError "record translated below its field fuel boundary"
    unless msg == exhausted do throw <| IO.userError s!"unexpected record failure {msg}"
  IO.println "Checked an empty record and a singleton record at their field fuel boundaries"
  let fs : List Check.Field := [⟨"x",.nat⟩,⟨"y",.bool⟩]
  let initial : Check.St := { start with
    types := #[⟨"Record",.struct fs⟩], typeUnits := #[0]
    body := { ctx := .fn, owner := some (.def_ 0) } }
  let gs : List (Ident × Option Expr) :=
    [(⟨"y",7,8⟩,some (.mk (.bool true) ⟨10,14⟩)),(⟨"x",16,17⟩,some (.mk (.int 3) ⟨19,20⟩))]
  let literal := Expr.mk (.struct p [] gs none) ⟨0,22⟩
  let (_,st) ← IO.ofExcept (((Check.expr literal none).run initial).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "reordered" }
  let term ← IO.ofExcept (tr 5 .empty (fun _ => none) cx literal)
  unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e ==
      .ok (.pair (.int 3) (.bool true)) do
    throw <| IO.userError "record initializer order displaced a declared field"
  let duplicate := gs ++ [(⟨"y",22,23⟩,some (.mk (.bool false) ⟨25,30⟩))]
  let .error diag := (Check.expr (.mk (.struct p [] duplicate none) ⟨0,32⟩) none).run initial
    | throw <| IO.userError "accepted duplicate field initializers"
  unless diag.msg == "field y is given twice" do throw <| IO.userError diag.msg
  IO.println "Checked declaration order and Nat conversion for reversed record fields"
  let (row,_) ← IO.ofExcept (((recordStart (checkDepth-4) p [] gs none literal.sp).run
    initial).mapError (·.msg))
  let some (decls,_) := row | throw <| IO.userError "struct entered constructor fallback"
  unless decls.map (·.name) == ["x","y"] do
    throw <| IO.userError "ordinary struct lost declaration order"
  let missing := Expr.mk (.struct p [] (gs.take 1) none) literal.sp
  let .error diag := (Check.expr missing none).run initial
    | throw <| IO.userError "accepted an incomplete struct without a spread"
  unless diag.msg.startsWith "Self needs field x," && diag.span == literal.sp do
    throw <| IO.userError diag.msg
  let ctor : Path := ⟨[⟨"Make",0,4⟩],⟨0,4⟩⟩
  let variant : Check.St := { start with
    types := #[⟨"Choice",.variant [⟨"Make",fs⟩]⟩], typeUnits := #[0]
    ctors := start.ctors.insert "Make" [(0,0)] }
  let (row,before) ← IO.ofExcept (((recordStart (checkDepth-4) ctor [] gs none literal.sp).run
    variant).mapError (·.msg))
  let (resolved,_) ← IO.ofExcept (((Check.resolveCtorAt (checkDepth-4) ctor none).run before).mapError (·.msg))
  let (v,_) ← IO.ofExcept (((Check.expr (.mk (.struct ctor [] gs none) literal.sp) none).run
    variant).mapError (·.msg))
  unless row.isNone && resolved == some (.def_ 0,0) && v.ty == .def_ 0 do
    throw <| IO.userError "named constructor took the ordinary field path"
  IO.println "Checked explicit field coverage and named constructor fallback"
  let shared := { variant with
    types := variant.types.push ⟨"Other",.variant [⟨"Skip",[]⟩,⟨"Make",fs⟩]⟩
    typeUnits := #[0,0], names := start.names.insert "Other" (.def_ 1)
    ctors := start.ctors.insert "Make" [(0,0),(1,1)] }
  let qualified : Path := ⟨[⟨"Other",0,5⟩,⟨"Make",7,11⟩],⟨0,11⟩⟩
  let .error diag := (Check.resolveCtorAt 32 ctor none).run shared
    | throw <| IO.userError "ambiguous constructor picked a global entry"
  unless diag.msg == "Make is a constructor of several types" do throw <| IO.userError diag.msg
  for (path,want) in [(ctor,some (Check.Ty.def_ 1)),(qualified,none)] do
    let (choice,_) ← IO.ofExcept (((Check.resolveCtorAt 32 path want).run shared).mapError (·.msg))
    unless choice == some (.def_ 1,1) do
      throw <| IO.userError "qualified or expected constructor lost its second slot"
  IO.println "Checked ambiguous global and indexed constructor resolution"
  let spreadPath : Path := ⟨[⟨"Self",34,38⟩],⟨34,38⟩⟩
  let inheritAll (e : Expr) := Expr.mk (.struct spreadPath [] [] (some e)) ⟨34,65⟩
  let inner : Path := ⟨[⟨"Self",43,47⟩],⟨43,47⟩⟩
  let computed := inheritAll (.mk (.struct inner []
    [(⟨"x",50,51⟩,some (.mk (.int 3) ⟨53,54⟩)),
     (⟨"y",56,57⟩,some (.mk (.bool true) ⟨59,63⟩))] none) ⟨43,64⟩)
  let (_,st) ← IO.ofExcept (((Check.expr computed none).run initial).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "computed" }
  let term ← IO.ofExcept (tr 7 .empty (fun _ => none) cx computed)
  unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e ==
      .ok (.pair (.int 3) (.bool true)) do
    throw <| IO.userError "computed spread changed an inherited value"
  let withSelf := { initial with body := { initial.body with hasSelf := true, selfTy := .def_ 0 } }
  let variableBase := inheritAll (.mk .selfValue ⟨43,47⟩)
  let (_,st) ← IO.ofExcept (((Check.expr variableBase none).run withSelf).mapError (·.msg))
  let cx : Cx := { st, unit := 0, fn := "variable", self := some "s" }
  let env : TypedTLA.TyEnv := fun x => if x == "s" then some (.pair .int .bool) else none
  let term ← IO.ofExcept (tr 3 .empty env cx variableBase)
  let source := TypedTLA.Val.pair (.int 8) (.bool false)
  let inputs := fun (x : String) => if x == "s" then some source else none
  unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty inputs term.tm.e == .ok source do
    throw <| IO.userError "variable spread lost an inherited value"
  let flag := Expr.mk (.bool true) ⟨42,46⟩
  let fields : List (Ident × Option Expr) := [(⟨"y",39,40⟩,some flag)]
  let receiver := Expr.mk .selfValue ⟨49,53⟩
  let update := Expr.mk (.struct spreadPath [] fields (some receiver)) ⟨34,55⟩
  let (_,mid) ← IO.ofExcept (((recordStart (checkDepth-4) spreadPath [] fields none update.sp).run
    withSelf).mapError (·.msg))
  let boundary : Cx := { cx with st := mid }
  unless boundary.tyAtRec 0 flag.sp == some .bool && (boundary.tyAtRec 0 receiver.sp).isNone do
    throw <| IO.userError "spread started outside the initializer boundary"
  let (_,st) ← IO.ofExcept (((Check.expr update none).run withSelf).mapError (·.msg))
  let done := { cx with st }
  unless done.tyAtRec 0 receiver.sp == some (.def_ 0) do
    throw <| IO.userError "receiver check left no spread recording"
  let mixed ← IO.ofExcept (tr 5 .empty env done update)
  unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty inputs mixed.tm.e ==
      .ok (.pair (.int 8) (.bool true)) do
    throw <| IO.userError "spread displaced the explicit field"
  IO.println "Checked inherited fields from variable and computed spreads"
  let number := Expr.mk (.int 7) ⟨51,52⟩
  let both := fields ++ [(⟨"x",48,49⟩,some number)]
  let finalBase := Expr.mk .selfValue ⟨55,59⟩
  let reordered := Expr.mk (.struct spreadPath [] both (some finalBase)) ⟨34,60⟩
  let (some (decls,first),last) ← IO.ofExcept (((recordStart (checkDepth-4) spreadPath [] both none
    reordered.sp).run withSelf).mapError (·.msg))
    | throw <| IO.userError "reordered spread entered constructor fallback"
  let before := { cx with st := first }
  let after := { cx with st := last }
  unless decls.map (·.name) == ["x","y"] && (before.tyAtRec 0 flag.sp).isNone &&
      (before.tyAtRec 0 number.sp).isNone && after.tyAtRec 0 flag.sp == some .bool &&
      (after.tyAtRec 0 number.sp).isSome && (after.tyAtRec 0 finalBase.sp).isNone do
    throw <| IO.userError "incorrect field declaration order or initializer recordings"
  let (_,st) ← IO.ofExcept (((Check.expr reordered none).run withSelf).mapError (·.msg))
  let pair ← IO.ofExcept (tr 5 .empty env { cx with st } reordered)
  unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty inputs pair.tm.e ==
      .ok (.pair (.int 7) (.bool true)) do
    throw <| IO.userError "a reversed initializer was lost at the spread"
  IO.println "Checked source-order overrides before a receiver spread"
  let outer : Path := ⟨[⟨"Self",0,4⟩],⟨0,4⟩⟩
  let readFlag := Expr.mk (.field (.mk .selfValue ⟨10,14⟩) ⟨"y",15,16⟩) ⟨10,16⟩
  let held := Expr.mk (.struct outer [] [(⟨"y",7,8⟩,some readFlag)] (some computed)) ⟨0,66⟩
  let (_,st) ← IO.ofExcept (((Check.expr held none).run withSelf).mapError (·.msg))
  let closure ← IO.ofExcept (tr 9 .empty env { cx with st } held)
  unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty inputs closure.tm.e ==
      .ok (.pair (.int 3) (.bool false)) do
    throw <| IO.userError "computed spread captured the receiver in an initializer"
  IO.println "Checked receiver lookup inside a computed spread override"
  let nested := Expr.mk (.tuple [.mk (.int 7) ⟨43,44⟩]) ⟨42,46⟩
  let byte := Expr.mk (.int 9) ⟨51,52⟩
  let mixedFields : List (Ident × Option Expr) := [(⟨"y",48,49⟩,some byte)]
  let overload := Expr.mk (.struct spreadPath []
    ((⟨"x",39,40⟩,some nested)::mixedFields) (some finalBase)) ⟨34,60⟩
  let declared : List Check.Field := [⟨"x",.tuple [.nat]⟩,⟨"y",.bv false 8⟩]
  let startPair := { withSelf with types := #[⟨"Record",.struct declared⟩] }
  let (_,st) ← IO.ofExcept (((Check.expr overload none).run startPair).mapError (·.msg))
  let checked := { cx with st }
  let ty := TypedTLA.Ty.pair .int (.bv .unsigned .w8)
  let vars := fun (x : String) => if x == "s" then some ty else none
  let bytes ← IO.ofExcept (tr 8 .empty vars checked overload)
  let original := TypedTLA.Val.pair (.int 1) (.bv .unsigned .w8 0)
  let src := fun (x : String) => if x == "s" then some original else none
  unless checked.tyAtRec 0 nested.sp == some (.tuple [.nat]) &&
      checked.tyAtRec 0 byte.sp == some (.bv false 8) &&
      TypedTLA.evalM Pipeline.Surface.elabCfg .empty src bytes.tm.e ==
        .ok (.pair (.int 7) (.bv .unsigned .w8 9)) do
    throw <| IO.userError "expected a scalar Nat layout beside the byte literal"
  IO.println "Checked singleton Nat tuple and bit-vector literal overrides"
  let ordinary := Expr.mk (.struct spreadPath []
    ((⟨"x",39,40⟩,some nested)::mixedFields) none) ⟨34,54⟩
  let (_,st) ← IO.ofExcept (((Check.expr ordinary none).run startPair).mapError (·.msg))
  let noBase : Cx := { st, unit := 0, fn := "ordinary" }
  let bytes ← IO.ofExcept (tr 8 .empty (fun _ => none) noBase ordinary)
  unless noBase.tyAtRec 0 nested.sp == some (.tuple [.nat]) &&
      noBase.tyAtRec 0 byte.sp == some (.bv false 8) &&
      TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) bytes.tm.e ==
        .ok (.pair (.int 7) (.bv .unsigned .w8 9)) do
    throw <| IO.userError "ordinary fields lost the nested Nat or the direct byte literal"
  IO.println "Checked singleton Nat tuple and bit-vector literal without a spread"

#eval show IO Unit from do
  let field (x t : String) (lo : Nat) : FieldDecl :=
    let s : Span := ⟨lo+3,lo+3+t.length⟩
    ⟨⟨x,lo,lo+1⟩,.mk (.path ⟨[⟨t,s.lo,s.hi⟩],s⟩ []) s,⟨lo,s.hi⟩⟩
  let first := field "y" "Bool" 0
  let second := field "x" "Nat" 9
  let repeated := field "y" "Int" 17
  for build in [Check.fields,fun ds => buildFields 32 ds []] do
    let (fs,_) ← IO.ofExcept (((build [first,second]).run start).mapError (·.msg))
    unless fs.map (·.name) == ["y","x"] &&
        (fs.find? (·.name == "x")).map (·.ty) == some .nat do
      throw <| IO.userError "declaration loop lost the later field"
    let .error diag := (build [first,second,repeated]).run start
      | throw <| IO.userError "accepted a conflicting declaration for y"
    unless diag.msg == "field y is declared twice" && diag.span == repeated.name.span do
      throw <| IO.userError diag.msg
  IO.println "Checked declaration lookup order and duplicate name rejection"
  let payload := field "value" "T" 19
  let box : StructItem := ⟨⟨"Box",0,3⟩,[⟨"T",4,5⟩],[first,payload],[],⟨0,26⟩⟩
  let registry (item : StructItem) : Check.St :=
    { start with genericStructs := .ofList [("Box",(item,0))] }
  let specialize (t : Check.Ty) := Check.instTysAt 32 "Box" [t] box.name.span
  let (left,one) ← IO.ofExcept (((specialize .int).run (registry box)).mapError (·.msg))
  let (right,two) ← IO.ofExcept (((specialize .nat).run one).mapError (·.msg))
  unless left == .def_ 0 && right == .def_ 1 do
    throw <| IO.userError "distinct type arguments shared a specialization"
  for (i,t) in [(0,Check.Ty.int),(1,.nat)] do
    let some (Check.TypeDef.mk _ (.struct fields)) := two.types[i]?
      | throw <| IO.userError "missing specialized row"
    unless fields.map (·.name) == ["y","value"] && fields.map (·.ty) == [.bool,t] do
      throw <| IO.userError "specialized field used the wrong substitution"
  let bad := { box with fields := [first,payload,repeated] }
  let .error diag := (specialize .int).run (registry bad)
    | throw <| IO.userError "accepted a duplicate generic field"
  unless diag.msg == "field y is declared twice" && diag.span == repeated.name.span do
    throw <| IO.userError diag.msg
  IO.println "Checked distinct generic field substitutions and duplicate rejection"
  let item : StructItem := ⟨⟨"G",3,4⟩,[⟨"T",5,6⟩],[],[],⟨3,10⟩⟩
  let owner : List Check.Field := [⟨"x",.int⟩,⟨"y",.bool⟩]
  let initial : Check.St := { start with
    genericStructs := .ofList [("G",(item,0))]
    types := #[⟨"R",.struct owner⟩], typeUnits := #[0]
    body := { ctx := .fn, owner := some (.def_ 0), hasSelf := true, selfTy := .def_ 0 } }
  let marker (l : Nat) : Expr :=
    let t := TypeExpr.mk (.path ⟨[⟨"Int",l+4,l+7⟩],⟨l+4,l+7⟩⟩ []) ⟨l+4,l+7⟩
    .mk (.struct ⟨[⟨"G",l,l+1⟩],⟨l,l+1⟩⟩ [t] [] none) ⟨l,l+11⟩
  let flag := Expr.mk (.binary .eq (marker 32) (marker 47)) ⟨32,58⟩
  let gs : List (Ident × Option Expr) := [(⟨"y",29,30⟩,some flag)]
  let p : Path := ⟨[⟨"Self",22,26⟩],⟨22,26⟩⟩
  let update := Expr.mk (.struct p [] gs (some (.mk .selfValue ⟨62,66⟩))) ⟨22,68⟩
  let (some (_,before),after) ← IO.ofExcept (((recordStart (checkDepth-4) p [] gs none update.sp).run
    initial).mapError (·.msg))
    | throw <| IO.userError "generic spread entered constructor fallback"
  let (_,st) ← IO.ofExcept (((Check.expr update none).run initial).mapError (·.msg))
  let some (Check.TypeDef.mk "R" (.struct fs)) := st.types[0]? | throw <| IO.userError "spread owner disappeared"
  unless before.types.size == 1 && after.types.size == 2 && st.types.size == 2 &&
      fs.map (·.name) == ["x","y"] && fs.map (·.ty) == [.int,.bool] do
    throw <| IO.userError "initializer did not append a specialization beside the owner"
  let cx : Cx := { st, unit := 0, fn := "generic", self := some "s" }
  let env : TypedTLA.TyEnv := fun x => if x == "s" then some (.pair .int .bool) else none
  let tm ← IO.ofExcept (tr 16 .empty env cx update)
  let source := TypedTLA.Val.pair (.int 4) (.bool false)
  let inputs := fun (x : String) => if x == "s" then some source else none
  unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty inputs tm.tm.e == .ok (.pair (.int 4) (.bool true)) do
    throw <| IO.userError "spread lost an inherited field across generic allocation"
  IO.println "Checked a spread across generic allocation in an override"

-- Suffix digits cannot supply a missing magnitude. The literal and
-- unary-minus paths both parse the prefix at one unit of fuel.
#eval show IO Unit from do
  unless (bvLitValue .unsigned .w8 "0u8").toOption == some 0 &&
      (bvLitValue .signed .w8 "-1_2i8").toOption == some (-12) do
    throw <| IO.userError "unexpected signed or unsigned magnitude"
  checkFuelBoundary (.mk (.bitVec "-1_2i8") ⟨1,7⟩) none (.bv true 8) (.bv .signed .w8) 1
  checkFuelBoundary (.mk (.unary .neg (.mk (.bitVec "1_2i8") ⟨2,7⟩)) ⟨1,7⟩) none
    (.bv true 8) (.bv .signed .w8) 1
  for (raw,reason) in [("u8","the literal"),("x1u8","the literal"),
      ("__u8","invalid digit separator in"),("-__i8","invalid digit separator in"),
      ("1__2u8","invalid digit separator in"),("_3_i8","invalid digit separator in")] do
    let e := Expr.mk (.bitVec raw) ⟨1,1+raw.length⟩
    let (_,st) ← IO.ofExcept (((Check.expr e none).run start).mapError (·.msg))
    let cx : Cx := { st, unit := 0, fn := "literal" }
    let .error msg := tr 1 .empty (fun _ => none) cx e
      | throw <| IO.userError s!"accepted invalid literal {raw}"
    unless msg == s!"translator: {reason} {raw}" do
      throw <| IO.userError s!"unexpected failure for {raw}: {msg}"
  IO.println "Checked separated and signed magnitudes, unary minus and missing digits"

-- Both sides of <= pay for trAt, including the left set under subsetS.
private def checkLe (l r : Expr) (fuel : Nat) (expected : Bool) : IO Unit := do
  let e := Expr.mk (.binary .le l r) ⟨l.sp.lo,r.sp.hi⟩
  checkFuelBoundary e none .bool .bool fuel (some expected)

#eval show IO Unit from do
  let one := Expr.mk (.int 1) ⟨1,2⟩
  let two := Expr.mk (.int 2) ⟨8,9⟩
  checkLe one two 4 true
  checkLe one (.mk (.bitVec "1u8") ⟨8,11⟩) 4 true
  checkLe (.mk (.bitVec "3u8") ⟨1,4⟩) two 4 false
  let xs := Expr.mk (.set [one]) ⟨0,3⟩
  let ys := Expr.mk (.set [two]) ⟨7,10⟩
  checkLe xs ys 7 false
  checkLe (.mk (.set []) ⟨0,2⟩) ys 7 true
  checkLe xs (.mk (.set []) ⟨7,9⟩) 7 false
  let inner := Expr.mk (.binary .le xs ys) ⟨0,10⟩
  checkLe (.mk (.set [inner]) ⟨0,11⟩) (.mk (.set [.mk (.bool false) ⟨16,21⟩]) ⟨15,22⟩) 13 true
  for bad in [pair .le (.bool false) (.bool true),pair .le (.bitVec "1u8") (.bitVec "1i8")] do
    if let .ok _ := (Check.expr bad none).run start then
      throw <| IO.userError "accepted incompatible <= operands"
  IO.println "Checked numeric <= and nested subsets in both operand orders at the fuel boundary"

-- The empty first arm gets its element type from the later wildcard.
-- The match must still select and report arms in source order.
private def matchSeq (flag : Bool) (later : Expr) : Expr :=
  .mk (.match_ (.mk (.bool flag) ⟨1,6⟩) [
    .mk (.mk (.bool true) ⟨8,12⟩) (.mk (.seq []) ⟨16,18⟩) ⟨8,18⟩,
    .mk (.mk .wild ⟨20,21⟩) later ⟨20,28⟩]) ⟨0,29⟩

#eval show IO Unit from do
  let values := Expr.mk (.seq [.mk (.int 7) ⟨26,27⟩]) ⟨25,28⟩
  for flag in [true,false] do
    let e := matchSeq flag values
    let (v,st) ← IO.ofExcept (((Check.expr e none).run start).mapError (·.msg))
    unless v.ty == .seq .int && st.tyAt.get? (0,16,18) == some (.seq .int) do
      throw <| IO.userError "later arm failed to type the empty first sequence"
    let cx : Cx := { st, unit := 0, fn := "matchSeq" }
    let term ← IO.ofExcept (tr 8 .empty (fun _ => none) cx e)
    unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty (fun _ => none) term.tm.e ==
        .ok (.seq (if flag then [] else [.int 7])) do
      throw <| IO.userError "match followed inference order instead of source order"
    let .error msg := tr 7 .empty (fun _ => none) cx e
      | throw <| IO.userError "translated both sequence arms below the fuel boundary"
    unless msg == exhausted do throw <| IO.userError s!"unexpected match failure {msg}"
  let seed := Expr.mk (.path ⟨[⟨"xs",⟨25,27⟩⟩],⟨25,27⟩⟩) ⟨25,27⟩
  let initial := { start with body :=
    { ctx := .fn, scopes := [[("xs",.seq .int,.iface "Later")]] } }
  let (later,_) ← IO.ofExcept (((Check.expr seed none).run initial).mapError (·.msg))
  let .iface "Later" := later.plain | throw <| IO.userError "missing interface on the seed"
  let (v,_) ← IO.ofExcept (((Check.expr (matchSeq true seed) none).run initial).mapError (·.msg))
  let .none := v.plain | throw <| IO.userError "match inherited the later arm's interface"
  let early := Arm.mk (.mk .wild ⟨8,9⟩) (.mk (.bool false) ⟨13,18⟩) ⟨8,18⟩
  let other := Arm.mk (.mk (.bool true) ⟨20,24⟩) (.mk (.bool true) ⟨28,32⟩) ⟨20,32⟩
  let test := fun arms => Expr.mk (.match_ (.mk (.bool true) ⟨1,5⟩) arms) ⟨0,33⟩
  checkFuelBoundary (test [early,other]) (some .bool) .bool .bool 4 (some false)
  let name := Pattern.mk (.path ⟨[⟨"x",⟨8,9⟩⟩],⟨8,9⟩⟩) ⟨8,9⟩
  let ref := Expr.mk (.path ⟨[⟨"x",⟨13,14⟩⟩],⟨13,14⟩⟩) ⟨13,14⟩
  checkFuelBoundary (test [.mk name ref ⟨8,14⟩]) none .bool .bool 5 (some true)
  let nested := Pattern.mk (.or [.mk (.bool false) ⟨15,20⟩,.mk (.bool true) ⟨21,25⟩]) ⟨14,26⟩
  let outer := Pattern.mk (.or [.mk (.bool false) ⟨8,13⟩,nested]) ⟨7,27⟩
  let multi := Arm.mk outer (.mk (.bool false) ⟨28,32⟩) ⟨7,32⟩
  checkFuelBoundary (test [multi]) none .bool .bool 8 (some false)
  let number := Arm.mk (.mk (.bool true) ⟨8,12⟩) (.mk (.int 1) ⟨16,17⟩) ⟨8,17⟩
  let flag := Arm.mk (.mk .wild ⟨20,21⟩) (.mk (.bool true) ⟨28,32⟩) ⟨20,32⟩
  for bad in [test [other],test [number,flag]] do
    if let .ok _ := (Check.expr bad none).run start then
      throw <| IO.userError "accepted nonexhaustive or incompatible match arms"
  IO.println "Checked match inference order, source priority, coverage and wildcard fuel"

-- Same spelling and body in both matches. With a Bool payload the
-- field shadows the outer local. With a leaf::V payload the lookup
-- tests constructor A and the body must still see the outer local.
private def payloadBoundary (nested : Bool) (fuel : Nat) : IO Unit := do
  let name := "leaf::A"
  let path (x : String) (lo : Nat) : Path := ⟨[⟨x,lo,lo+x.length⟩],lo,lo+x.length⟩
  let pat (x : String) (lo : Nat) := Pattern.mk (.path (path x lo)) (path x lo).span
  let t := Check.Ty.option (if nested then .def_ 0 else .bool)
  let initial := { start with
    types := #[⟨"leaf::V",.variant [⟨"A",[]⟩,⟨"B",[]⟩]⟩]
    ctors := start.ctors.insert name [(0,0)]
    body := { ctx := .fn, scopes := [[("opt",t,.none),(name,.bool,.none)]] } }
  let somePat := Pattern.mk (.positional (path "Some" 22) [pat name 27]) ⟨22,35⟩
  let arms := [Arm.mk (pat "None" 6) (.mk (.bool false) ⟨13,18⟩) ⟨6,18⟩,
    .mk somePat (.mk (.path (path name 39)) ⟨39,46⟩) ⟨22,46⟩,
    .mk (.mk .wild ⟨48,49⟩) (.mk (.bool false) ⟨53,58⟩) ⟨48,58⟩]
  let e := Expr.mk (.match_ (.mk (.path (path "opt" 1)) ⟨1,4⟩) arms) ⟨0,59⟩
  let (v,st) ← IO.ofExcept (((Check.expr e none).run initial).mapError (·.msg))
  let cx := ((Cx.forCall st 0 "payload" "payload").bind "opt").bind name
  let ty ← IO.ofExcept (cx.lay t)
  let env : TypedTLA.TyEnv := fun _ => none
  let env := (env.extend (cx.name "opt") ty).extend (cx.name name) .bool
  let term ← IO.ofExcept (tr fuel .empty env cx e)
  unless v.ty == .bool && term.ty == .bool && flatNames cx t arms do
    throw <| IO.userError "payload control did not enter flat matching"
  let .error msg := tr (fuel-1) .empty env cx e
    | throw <| IO.userError s!"payload translated below {fuel}"
  unless msg == exhausted do throw <| IO.userError s!"unexpected payload refusal {msg}"
  let inputs : List (TypedTLA.Val × Bool) := if nested then
      [(.inr (.inl (.bool false)),true),(.inr (.inr (.bool false)),false)]
    else [(.inr (.bool false),false),(.inr (.bool true),true)]
  for (arg,expected) in (.inl (.bool false),false)::inputs do
    let vals := TypedTLA.ValEnv.extend (fun _ => none) (cx.name name) (.bool true)
    let vals := TypedTLA.ValEnv.extend vals (cx.name "opt") arg
    unless TypedTLA.evalM Pipeline.Surface.elabCfg .empty vals term.tm.e == .ok (.bool expected) do
      throw <| IO.userError s!"wrong capture on {repr arg}, nested={nested}"

#eval show IO Unit from do
  payloadBoundary false 5
  payloadBoundary true 9
  IO.println "Checked flat shadowing and ordered retry after a successful constructor"

end ScalarPairs
