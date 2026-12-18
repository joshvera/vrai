import Pipeline.Surface.Tr.Whole.Records.BodyReplaySpine

/-! F0019, #440. Follow typed left folds and join the actual checker
intervals for any non-membership binary operand at a scanner frontier. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open Operand

variable {op : BinaryOp} {l r x y e : Expr} {s t : Span} {b a z h : St}
  {d i n j : Nat} {v : V} {w w' : Option Check.Ty} {c : ScanCx} {leaf : Child} {err : BodyLimits.Problem}

theorem Pieces.peel (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w)
    (run : (Check.typedChainAt (d+1) op (.mk (.binary op x y) t) r w s).run b = .ok (v,z)) :
    let left := Expr.mk (.binary op x y) t
    let whole := Expr.mk (.binary op left r) s
    Piece b z whole r ∧ ∃ a acc, (Check.typedChainAt (d+1) op x y w t).run b = .ok (acc,a) ∧
      Slice b z whole b a left := by
  obtain ⟨a,acc,u,pair,lhs,rhs,post⟩ := Operand.Chain.peel run
  have finish := Arguments.frame ((Pass.step d).binaryValuesAt _ _ _ _)
    (fun {_} => (Slots.step d).binaryValuesAt _ _ _ _) post
  have idx := (Index.step (d+1)).typedChainAt op x y w t good
  have ty : Index.Good (Index.extent a) acc.ty := (idx (Index.Extent.refl _) valid lhs).2.2
  have first : Interval b a (.mk (.binary op x y) t) := by
    refine ⟨((Pass.step (d+1)).typedChainAt _ _ _ _ _).progress lhs,
      fun h => (idx (Index.Extent.refl _) h lhs).2.1,?_⟩
    intro k safe state
    have kids : Good k x ∧ Good k y := safe.decompose.2
    exact ((Slots.step (d+1)).typedChainAt _ _ _ _ _ kids.1 kids.2 state lhs).1
  unfold Operand.Chain.operand at rhs
  split at rhs
  · obtain ⟨_,_,check,done⟩ := bindRun rhs
    cases done
    have dest := Index.Good.some (Index.Good.operand (op := op) ty)
    obtain ⟨left,right⟩ := Slice.sibling (.binary (op := op) (sp := s)) valid first (interval check dest)
    exact ⟨(Piece.full right check dest).before finish,_,_,lhs,left.before finish⟩
  · cases d with
    | zero => rw [Check.pairRhsAt] at rhs; contradiction
    | succ i =>
      rw [Check.pairRhsAt.eq_def] at rhs
      obtain ⟨_,_,inner,after⟩ := bindRun rhs
      have tail := (Arguments.frame (Pass.Safe.pairCheckedV _ _ _)
        (fun {_} => Slots.Safe.pairCheckedV _ _ _) after).trans finish
      have dest := Index.Good.some (Index.Good.siblingTy ty)
      obtain ⟨left,right⟩ := Slice.sibling (.binary (op := op) (sp := s)) valid first
        (intrinsicInterval inner dest)
      exact ⟨(Piece.inner right inner dest).before tail,_,_,lhs,left.before tail⟩

theorem Position.typed (pos : Position True op l r e) (kind : Operand.Chain.Typed op)
    (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w)
    (run : (Check.typedChainAt (d+1) op l r w s).run b = .ok (v,z)) :
    Piece b z (.mk (.binary op l r) s) e := by
  induction pos generalizing s v z with
  | first atomic =>
    rw [Operand.Chain.first kind (atomic trivial)] at run
    exact (Pieces.ordinary valid good run).1
  | @last l r =>
    by_cases nested : ∃ x y t, l = .mk (.binary op x y) t
    · obtain ⟨_,_,_,rfl⟩ := nested
      exact (Pieces.peel valid good run).1
    rw [Operand.Chain.first kind (fun x y t eq => nested ⟨x,y,t,eq⟩)] at run
    exact (Pieces.ordinary valid good run).2
  | prior _ _ ih =>
    obtain ⟨_,_,_,pre,part⟩ := Pieces.peel valid good run
    exact (ih pre).under part

/-- Keep the original endpoints. A right operand can finish at
exprInnerAt, so it need not have a post-coercion exprAt result. -/
def Replayed (c : ScanCx) (x : Expr) : Prop :=
  ∃ b u a z d i w w', ValueRun d b x w u ∧ ValueRun i a x w' z ∧
    Index.Good (Index.extent b) w ∧ Index.Good (Index.extent a) w' ∧ ReplayRegion c b u a z x

theorem TwiceAt.replayed (twice : TwiceAt c x w w') : Replayed c x := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,g,g',reg⟩ := twice
  obtain ⟨_,first⟩ := ValueRun.full one
  obtain ⟨_,second⟩ := ValueRun.full two
  exact ⟨_,_,_,_,_,_,_,_,first,second,g,g',reg⟩

theorem Replayed.atSite (twice : Replayed c x) :
    SiteLimit c x.sp 64 .siteConflict ∨ CheckedValue c x := by
  obtain ⟨_,_,a,z,_,j,_,_,first,second,_,_,reg⟩ := twice
  by_cases clash : Clash z x.sp
  · have mode : z.cur = a.cur ∧ PathVisit.owner z = PathVisit.owner a := by
      obtain ⟨_,run|run⟩ := second
      · exact ⟨(((Pass.step _).exprAt _ _).run (b := true) run).cur,PathVisit.exprOwner run⟩
      exact ⟨(((Pass.step _).exprInnerAt _ _).run (b := true) run).cur,
        PathVisit.inactiveOwner fun {_} off h =>
          ((Slots.step _).exprInnerAt _ _ (Or.inr (fun on => (off on).elim)) h run).1⟩
    exact .inl (.instanceClash (clash.later mode.1 mode.2 reg.home reg.owner reg.tables))
  obtain ⟨record,stable,_⟩ := reg.keep (.atValue first second clash)
  obtain ⟨_,_,body,_⟩ := second.body
  refine .inr ⟨⟨_,_,_,_,_,body⟩,?_⟩
  obtain ⟨_,run|run⟩ := second
  · have active := (((Pass.step _).exprAt _ _).run (b := true) run).record.symm.trans record
    obtain ⟨_,hit,_⟩ := BodyStmt.TypeWrite.agreement run active stable
    exact ⟨_,hit⟩
  obtain ⟨_,checked⟩ := BodyExpr.innerRun run
  exact ⟨_,stable.2.trans (BodyStmt.TypeWrite.inner checked run _ record stable.1)⟩

theorem Replayed.onPath {source} (twice : Replayed c x)
    (path : ChildPath i source (d+1) (.job c n (.value x))) :
    ChildLimit i source c x.sp .siteConflict ∨ CheckedValue c x := by
  exact twice.atSite.imp_left fun why => ⟨_,_,path,.value (.recorded why)⟩

/-- A frontier at the repeated node itself cannot have stopped at a
conflicting slot. Such a conflict already has a named failure. -/
theorem Replayed.atFrontier {g m} (twice : Replayed c x)
    (hc : Check.checkModel g m true = .ok c.st)
    (gap : Frontier err i (.job c n (.value x)))
    (bad : Child.run i (.job c n (.value x)) = .error err) : CheckedValue c x := by
  rcases twice.atSite with clash | checked
  · cases i with
    | zero => cases gap
    | succ i =>
      rcases valueFailure hc (d := i) (n := n) (e := x) bad with ⟨_,_,tag,_⟩ | good
      · rw [gap.missingRecord] at tag; contradiction
      exact False.elim (clash.rejects good.clean)
  exact checked

def CheckedPiece (e x : Expr) : Prop :=
  ∀ {d b v w z}, Index.State (Index.extent b) b → Index.Good (Index.extent b) w →
    (Check.exprBodyAt (d+1) e w).run b = .ok (v,z) → Piece b z e x

theorem CheckedPiece.value (check : CheckedPiece e x) (run : ValueRun d b e w z)
    (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w) :
    Piece b z e x := by
  obtain ⟨_,_,body,_⟩ := run.body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ =>
    obtain ⟨_,_,_,_,part,dest,hit⟩ := check valid good body
    exact ⟨_,_,_,_,part.finish run body,dest,hit⟩

theorem Replayed.child (twice : Replayed c e) (check : CheckedPiece e x) : Replayed c x := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,g,g',reg⟩ := twice
  obtain ⟨_,_,_,_,early,good,first⟩ := check.value one reg.priorValid g
  obtain ⟨_,_,_,_,later,good',second⟩ := check.value two reg.valid g'
  exact ⟨_,_,_,_,_,_,_,_,first,second,good,good',reg.slice early later⟩

theorem CheckedPiece.binary (other : op ≠ .in_)
    (path : ChildPath i (.job c n (.value (.mk (.binary op l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f x, k < i ∧ CheckedPiece (.mk (.binary op l r) s) x ∧
      ChildPath k (.job c f (.value x)) j leaf := by
  cases ValueRecording.Paired.binary (l := l) (r := r) other with
  | logic logic =>
    obtain ⟨_,_,_,lt,pos,tail⟩ := Position.descend (op ≠ .implies) other path gap
    refine ⟨_,_,_,lt,?_,tail⟩
    intro d b v w z valid _ body
    obtain ⟨_,_,_,tree⟩ := BodyExpr.logicRun logic body
    exact (Spine.logical tree).pieces valid (by omega) rfl pos
  | arithmetic kind same =>
    obtain ⟨_,_,_,lt,pos,tail⟩ := Position.descend True other path gap
    refine ⟨_,_,_,lt,?_,tail⟩
    intro d b v w z valid _ body
    obtain ⟨_,_,either⟩ := BodyExpr.arithmeticRun kind body
    rcases either with ⟨no,_⟩ | ⟨_,_,_,tree⟩
    · exact False.elim (no same)
    exact (Spine.arithmetic tree).pieces valid (by omega) rfl pos
  | chain kind =>
    obtain ⟨_,_,_,lt,pos,tail⟩ := Position.descend True other path gap
    refine ⟨_,_,_,lt,?_,tail⟩
    intro d b v w z valid good body
    obtain ⟨_,run⟩ := Operand.Chain.checked kind body
    exact pos.typed kind valid good run
  | direct ordinary =>
    obtain ⟨_,rfl,steps⟩ := binaryStep other path gap
    rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
    · refine ⟨_,_,_,Nat.lt_succ_self _,?_,tail⟩
      intro d b v w z valid good body
      obtain ⟨_,run⟩ := ordinary.defaultRun body
      exact (Pieces.ordinary valid good run).1
    · refine ⟨_,_,_,Nat.lt_succ_self _,?_,tail⟩
      intro d b v w z valid good body
      obtain ⟨_,run⟩ := ordinary.defaultRun body
      exact (Pieces.ordinary valid good run).2

theorem Replayed.binaryPath (twice : Replayed c (.mk (.binary op l r) s)) (other : op ≠ .in_)
    (path : ChildPath i (.job c n (.value (.mk (.binary op l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f x, k < i ∧ Replayed c x ∧ ChildPath k (.job c f (.value x)) j leaf := by
  obtain ⟨_,_,_,lt,check,tail⟩ := CheckedPiece.binary other path gap
  exact ⟨_,_,_,lt,twice.child check,tail⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
