import Pipeline.Surface.Tr.Whole.Records.BodyExprArmNames
import Pipeline.Surface.Tr.Whole.Records.BodyExprVisitScan
import Pipeline.Surface.Tr.Whole.Records.BodyStmtMatch

/-! F0019, #440. Allocation bounds at the checker states used by
expression matches. A type must already be allocated when it is
passed as a hint, even if a later operand extends the type table. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory
open BodyHistory.Index (extent Good Bound Extent)
open BodyStmt (RhsIndices StmtPath)
open BodyStmt.MatchRhs (ConstructorNames)
open BodyRecords (ReflectsLocals)

variable {st a b u z : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {d n k : Nat} {x e : SExpr} {w : Option Check.Ty} {g : Graph} {model : String}

/-- For an action, use the selected declaration's result at block
entry. A suffix can grow the table without invalidating that result. -/
theorem actionIndices {tail ss Γ}
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail true d b ss n Γ c) :
    Index.State (extent b) b ∧ Good (extent b) rs.state := by
  generalize act : true = step at path
  induction path with
  | root entry _ =>
    subst step
    obtain ⟨_,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,_,atQ,_,_,_,same,_,_,entered⟩ := BodyRecords.committedVisit checked selected entry hit
    obtain ⟨le,valid,_⟩ := Index.Safe.enter (Extent.refl _) (Index.stateAt atQ) entered
    refine ⟨valid,?_⟩
    have good := Bound.more le ((Index.signatureAt atQ).2)
    rw [same] at good
    rcases entry.requested with ⟨_,init,_⟩ | ⟨_,next,_⟩
    · rw [init] at hit; cases hit; exact good
    · rw [next] at hit; cases hit; exact good
  | suffix _ head _ ih =>
    subst step
    obtain ⟨valid,good⟩ := ih
    obtain ⟨le,after,_⟩ := (Index.step _).stepStmtAt _ (Extent.refl _) valid head
    exact ⟨after,Bound.more le good⟩

theorem Boundary.indices (root : Boundary rs c d b x w)
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) :
    RhsIndices b w ∧ c.unit < c.st.units.size := by
  obtain ⟨history⟩ := checkedHistory checked
  cases root with
  | predicate path =>
    exact ⟨⟨path.valid history selected,Good.some (by checker_index)⟩,(path.matchBounds history selected).1⟩
  | binding path | matching path =>
    exact ⟨⟨path.valid history selected,Good.none⟩,(path.matchBounds history selected).1⟩
  | action pos =>
    cases pos with
    | guard path =>
      exact ⟨⟨path.valid history selected,Good.some (by checker_index)⟩,(path.matchBounds history selected).1⟩
    | returned path _ probe =>
      obtain ⟨valid,ty⟩ := actionIndices checked selected path
      obtain ⟨le,after,_⟩ := (Index.step d).actionCallAt _ (Extent.refl _) valid probe
      exact ⟨⟨after,Good.some (Bound.more le ty)⟩,(path.matchBounds history selected).1⟩

/-- The lexical context may have changed under an arm or let.
Only caller agreement is needed for the final unit bound. -/
theorem VisitPath.unitBound (path : ValuePath rs c (d+2) b x w n)
    (selected : BodyLimits.roots st = .ok rs) : c.unit < c.st.units.size := by
  obtain ⟨_,_,_,_,_,_,⟨outer,same,root⟩,_⟩ := path.anchored
  obtain ⟨_,_,checked⟩ := path.checkedModel
  change (BodyStmt.caller c).unit < (BodyStmt.caller c).st.units.size
  rw [same]
  exact (root.indices checked selected).2

variable {input target : Check.Ty} {arms : List _root_.Surface.Arm} {hint : Option Check.Ty}
  {y : V}

/-- The match supplies its outer hint only to arms. The scrutinee
is checked without a hint and may allocate the input type itself. -/
theorem matchIndices (valid : RhsIndices b w)
    (child : (Check.exprAt d x none).run b = .ok (y,a)) :
    RhsIndices a w ∧ Good (extent a) y.ty := by
  obtain ⟨le,state,val⟩ := (Index.step d).exprAt _ _ Good.none (Extent.refl _) valid.1 child
  exact ⟨⟨state,Bound.more le valid.2⟩,Good.val val⟩

theorem inferredIndex {i : Extent} (dest : Good i w) (val : Good i y) :
    Good i (some (inferred w y)) := by
  cases w with
  | some => exact dest
  | none => exact Good.some (Good.siblingTy (Good.val val))

/-- An existing row witness fixes the exact prefix. This includes a
seed arm checked out of source order to establish the next hint. -/
theorem Prefix.indices {pre}
    (path : Prefix d arms input b pre w a hint) (valid : RhsIndices b w)
    (ty : Good (extent b) input) : RhsIndices a hint ∧ Good (extent a) input := by
  induction path with
  | nil => exact ⟨valid,ty⟩
  | cons enter pattern body leave _ ih =>
    obtain ⟨l₁,s₁,_⟩ := Index.Safe.enter (Extent.refl _) valid.1 enter
    obtain ⟨l₂,s₂,_⟩ := (Index.step d).patternAt _ _ none (Bound.more l₁ ty) Good.none
      (Extent.refl _) s₁ pattern
    have dest := Bound.more l₂ (Bound.more l₁ valid.2)
    obtain ⟨l₃,s₃,val⟩ := (Index.step d).exprAt _ _ dest (Extent.refl _) s₂ body
    obtain ⟨l₄,s₄,_⟩ := Index.Safe.leave (Extent.refl _) s₃ leave
    exact ih ⟨s₄,Bound.more l₄ (inferredIndex (Bound.more l₃ dest) val)⟩
      (Bound.more l₄ (Bound.more l₃ (Bound.more l₂ (Bound.more l₁ ty))))

theorem RowAt.indices {pat m}
    (row : RowAt d arms y.ty target a w pat e u m hint)
    (valid : RhsIndices b w) (child : (Check.exprAt d x none).run b = .ok (y,a)) :
    RhsIndices m hint := by
  obtain ⟨first,ty⟩ := matchIndices valid child
  obtain ⟨_,_,_,_,_,_,pre,_,enter⟩ := row.start
  obtain ⟨before,arg⟩ := pre.indices first ty
  obtain ⟨l₁,s₁,_⟩ := Index.Safe.enter (Extent.refl _) before.1 enter
  obtain ⟨_,pat⟩ := row.pattern
  obtain ⟨l₂,s₂,_⟩ := (Index.step d).patternAt _ _ none (Bound.more l₁ arg) Good.none
    (Extent.refl _) s₁ pat
  exact ⟨s₂,Bound.more l₂ (Bound.more l₁ before.2)⟩

/-- Both directions of contextual inference use the table *after*
checking the operand that supplied the hint. -/
theorem PairPosition.indices {l r left}
    (pos : PairPosition d b l r left a x hint) (valid : Index.State (extent b) b) :
    RhsIndices a hint := by
  cases pos with
  | lhs | rhs => exact ⟨valid,Good.none⟩
  | sibling _ run =>
    obtain ⟨_,state,val⟩ := (Index.step d).exprAt _ _ Good.none (Extent.refl _) valid run
    exact ⟨state,Good.some (Good.siblingTy (Good.val val))⟩
  | inferred order run =>
    obtain ⟨_,state,val⟩ := (Index.step d).exprAt _ _ Good.none (Extent.refl _) valid run
    refine ⟨state,?_⟩
    cases order with
    | literal _ _ eq =>
      rw [eq]
      split
      · exact Good.some (Good.val val)
      · exact Good.none
    | context => exact Good.some (Good.val val)

/-- The bit-vector probe runs only the inner check. In the reverse
order, the container supplies the element type for the probe. -/
theorem MemberOrder.indices {l r j}
    (order : MemberOrder d b l r j a w u hint) (valid : Index.State (extent b) b) :
    RhsIndices a w ∧ RhsIndices u hint := by
  have int : Good (extent b) (some Check.Ty.int) := Good.some (Index.Nominal.scalar trivial)
  cases order with
  | bits _ lhs _ _ =>
    obtain ⟨_,state,val⟩ := (Index.step d).exprInnerAt _ _ int (Extent.refl _) valid lhs
    exact ⟨⟨valid,int⟩,state,Good.some (Index.Nominal.set (Good.val val))⟩
  | ints _ lhs _ =>
    obtain ⟨_,state,_⟩ := (Index.step (d+1)).exprAt _ _ int (Extent.refl _) valid lhs
    exact ⟨⟨valid,int⟩,state,Good.some (Index.Nominal.set (Index.Nominal.scalar trivial))⟩
  | context _ _ lhs _ =>
    obtain ⟨_,state,val⟩ := (Index.step d).exprAt _ _ Good.none (Extent.refl _) valid lhs
    exact ⟨⟨valid,Good.none⟩,state,Good.some (Index.Nominal.set (Good.val val))⟩
  | container _ _ rhs ty _ =>
    obtain ⟨_,state,val⟩ := (Index.step d).exprAt _ _ Good.none (Extent.refl _) valid rhs
    have set := Good.val val
    rw [ty] at set
    exact ⟨⟨state,Good.some (Good.probe (Good.setTy set))⟩,valid,Good.none⟩

theorem Domain.indices (domain : Domain target y.ty input)
    (valid : Index.State (extent b) b) (base : (Check.exprAt d x none).run b = .ok (y,a)) :
    RhsIndices a (some input) := by
  obtain ⟨_,state,val⟩ := (Index.step d).exprAt _ _ Good.none (Extent.refl _) valid base
  refine ⟨state,Good.some ?_⟩
  have ty := Good.val val
  generalize y.ty = t at domain ty
  cases domain with
  | seq => exact Index.Nominal.scalar trivial
  | map => exact (Good.mapTy ty).1

theorem endpointIndices {lo hi : SExpr}
    (pos : (x = lo ∧ u = b) ∨ (x = hi ∧ ∃ v, (Check.exprAt d lo (some .int)).run b = .ok (v,u)))
    (valid : Index.State (extent b) b) : RhsIndices u (some .int) := by
  refine ⟨?_,Good.some (Index.Nominal.scalar trivial)⟩
  rcases pos with ⟨_,rfl⟩ | ⟨_,v,run⟩
  · exact valid
  exact ((Index.step d).exprAt _ (some .int) (Good.some (Index.Nominal.scalar trivial))
    (Extent.refl _) valid run).2.1

/-- Each flattened operation checks its right operand after all the
leaves of the left prefix, including any unrecorded intermediates. -/
theorem Spine.indices {op j} (path : Spine op d j b x a)
    (valid : Index.State (extent b) b) : RhsIndices a (some .bool) := by
  have bool : ∀ i, Good i (some Check.Ty.bool) := fun _ => Good.some (Index.Nominal.scalar trivial)
  induction path with
  | leaf _ run =>
    exact ⟨((Index.step d).exprAt _ _ (bool _) (Extent.refl _) valid run).2.1,bool _⟩
  | branch _ _ run ih =>
    obtain ⟨state,hint⟩ := ih valid
    exact ⟨((Index.step d).exprAt _ _ hint (Extent.refl _) state run).2.1,bool _⟩

theorem ArithSpine.indices {op j} (path : ArithSpine op d target j b x y a)
    (valid : Index.State (extent b) b) : RhsIndices a (some target) := by
  induction path with
  | leaf _ run ty =>
    refine ⟨((Index.step d).exprAt _ _ Good.none (Extent.refl _) valid run).2.1,?_⟩
    generalize Check.V.ty _ = t at ty
    cases t <;> simp only [scalar,Option.some.injEq] at ty <;>
      first | contradiction | subst target; exact Good.some (Index.Nominal.scalar trivial)
  | branch _ right _ _ ih =>
    obtain ⟨state,hint⟩ := ih valid
    obtain ⟨le,after,_⟩ := (Index.step d).exprAt _ _ hint (Extent.refl _) state right
    exact ⟨after,Bound.more le hint⟩

namespace TypedOp

theorem firstIndices {i : Extent} (op : _root_.Surface.BinaryOp) (d : Nat) (l r : SExpr)
    (hint : Good i w) : Index.Safe i (first op d w l r) := by
  unfold first
  split
  · apply Index.seq ((Index.step d).exprAt _ _ (Good.optionMap hint fun _ h => Good.operand h))
    intro p _ _ hp
    apply Index.seq ((Index.step d).exprAt _ _ (Good.some (Good.operand (Good.val hp))))
    intro q _ le hq
    exact Index.ret (Good.makePair (Bound.more le hp) hq)
  exact (Index.step d).pairAt _ _

theorem nextIndices {i : Extent} (op : _root_.Surface.BinaryOp) (d : Nat) (r : SExpr)
    (val : Good i y) : Index.Safe i (next op d w y r) := by
  unfold next
  split
  · apply Index.seq ((Index.step d).exprAt _ _ (Good.some (Good.operand (Good.val val))))
    intro q _ le hq
    exact Index.ret (Good.makePair (Bound.more le val) hq)
  exact (Index.step d).pairRhsAt _ _ val

/-- Recompute the accumulator type at every join. The state after
binaryValuesAt can have allocated more rows than either operand. -/
theorem Spine.indices {op} (path : Spine op d w b x y a) (valid : RhsIndices b w) :
    Index.State (extent a) a ∧ Good (extent a) y := by
  induction path with
  | start _ pair combine =>
    obtain ⟨_,state,values⟩ := firstIndices op d _ _ valid.2 (Extent.refl _) valid.1 pair
    obtain ⟨hp,hq⟩ := Good.prod values
    exact ((Index.step d).binaryValuesAt _ _ _ _ hp hq (Extent.refl _) state combine).2
  | extend _ pair combine ih =>
    obtain ⟨before,val⟩ := ih
    obtain ⟨_,state,values⟩ := nextIndices (w := w) op d _ val (Extent.refl _) before pair
    obtain ⟨hp,hq⟩ := Good.prod values
    exact ((Index.step d).binaryValuesAt _ _ _ _ hp hq (Extent.refl _) state combine).2

theorem Sibling.indices {op l r j} (pos : Sibling op w b l r d j y a)
    (valid : RhsIndices b w) : RhsIndices a (some (Check.siblingTy y.ty)) := by
  cases pos with
  | head _ _ _ lhs =>
    obtain ⟨_,state,val⟩ := (Index.step j).exprAt _ _ Good.none (Extent.refl _) valid.1 lhs
    exact ⟨state,Good.some (Good.siblingTy (Good.val val))⟩
  | later _ prev =>
    obtain ⟨state,val⟩ := prev.indices valid
    exact ⟨state,Good.some (Good.siblingTy (Good.val val))⟩

theorem rightIndices {op l}
    (prev : (sameLeft op l ≠ true ∧
      (Check.exprAt d l (w.map (Check.operandTy op))).run b = .ok (y,a)) ∨
      Spine op d w b l y a) (valid : RhsIndices b w) :
    RhsIndices a (some (Check.operandTy op y.ty)) := by
  have after : Index.State (extent a) a ∧ Good (extent a) y := by
    rcases prev with ⟨_,run⟩ | path
    · exact ((Index.step d).exprAt _ _ (Good.optionMap valid.2 fun _ h => Good.operand h)
        (Extent.refl _) valid.1 run).2
    exact path.indices valid
  exact ⟨after.1,Good.some (Good.operand (Good.val after.2))⟩

end TypedOp

theorem tupleIndices {xs} {i : Extent} (good : Good i w) : Good i (tupleWants xs w) := by
  unfold tupleWants
  split
  · split
    · exact Good.listMap (Good.tupleTy (Good.unsome good)) fun _ h => Good.some h
    · exact Good.listMap (fun _ _ => trivial) fun _ _ => Good.none
  · exact Good.listMap (fun _ _ => trivial) fun _ _ => Good.none

theorem Element.indices {xs ws m} (pos : Element d b xs ws n a x hint m)
    (valid : Index.State (extent b) b) (hints : Good (extent b) ws) : RhsIndices a hint := by
  induction pos with
  | here => exact ⟨valid,(Good.uncons hints).1⟩
  | later run _ ih =>
    obtain ⟨first,rest⟩ := Good.uncons hints
    obtain ⟨le,state,_⟩ := (Index.step d).exprAt _ _ first (Extent.refl _) valid run
    exact ih state (Bound.more le rest)

theorem seqIndices {i : Extent} (good : Good i w) : Good i (seqWant w) := by
  unfold seqWant
  split
  · exact Good.some (Good.seqTy (Good.unsome good))
  exact Good.none

theorem FilterRun.indices {filter} (path : FilterRun d b filter a) (valid : RhsIndices b w) :
    RhsIndices a (seqWant w) := by
  cases path with
  | absent => exact ⟨valid.1,seqIndices valid.2⟩
  | present run =>
    obtain ⟨le,state,_⟩ := (Index.step d).exprAt _ (some .bool)
      (Good.some (Index.Nominal.scalar trivial)) (Extent.refl _) valid.1 run
    exact ⟨state,seqIndices (Bound.more le valid.2)⟩

theorem enterIndices (enter : Check.enter.run b = .ok ((),a))
    (valid : RhsIndices b w) : RhsIndices a w := by
  obtain ⟨le,state,_⟩ := Index.Safe.enter (Extent.refl _) valid.1 enter
  exact ⟨state,Bound.more le valid.2⟩

/-- At a let RHS the annotation supplies a fresh hint. Passing the
whole binding preserves the enclosing block's result hint instead. -/
theorem NameVisit.indices {tail ss cx m} (pos : NameVisit d tail w c b ss n cx a x hint m)
    (valid : RhsIndices b w) : RhsIndices a hint := by
  induction pos with
  | tailValue => exact valid
  | rhs _ read => exact BodyLayout.StatementSlot.inputStart valid.1 read
  | later head _ _ ih =>
    have safe : ∀ i stmt, Index.Safe i (BodyStmt.binding d stmt) := by
      have _ih := Index.step d
      intro i stmt
      cases stmt <;> unfold BodyStmt.binding <;> checker_index
    obtain ⟨le,state,_⟩ := safe _ _ (Extent.refl _) valid.1 head
    exact ih ⟨state,Bound.more le valid.2⟩

/-- Inference may check a later branch, or even the terminal else,
before the first condition. Its type is available at the guard. -/
theorem IfPrefix.indices {test yes other} (start : IfPrefix d b w test yes other a hint)
    (valid : RhsIndices b w) : RhsIndices a hint := by
  obtain ⟨_,_,_,_,seed⟩ := start
  cases seed with
  | direct => exact valid
  | @search pick _ _ _ _ _ first =>
    cases pick with
    | some i =>
      obtain ⟨_,_,block,rfl⟩ := first
      obtain ⟨_,state,val⟩ := (Index.step d).blockAt _ _ Good.none (Extent.refl _) valid.1 block
      exact ⟨state,Good.some (Good.siblingTy (Good.val val))⟩
    | none =>
      obtain ⟨flag,_,fallback⟩ := first
      cases flag with
      | true =>
        obtain ⟨rfl,rfl⟩ := fallback
        exact ⟨valid.1,Good.none⟩
      | false =>
        obtain ⟨_,run,rfl⟩ := fallback
        obtain ⟨_,state,val⟩ := (Index.step d).exprAt _ _ Good.none (Extent.refl _) valid.1 run
        exact ⟨state,Good.some (Good.siblingTy (Good.val val))⟩

theorem IfFirst.indices {test yes other} (first : IfFirst d b w test yes other u hint y)
    (valid : RhsIndices b w) : RhsIndices u hint := by
  obtain ⟨_,_,_,start,guard,_⟩ := first
  obtain ⟨state,dest⟩ := start.indices valid
  obtain ⟨le,after,_⟩ := (Index.step d).exprAt _ (some .bool)
    (Good.some (Index.Nominal.scalar trivial)) (Extent.refl _) state guard
  exact ⟨after,Bound.more le dest⟩

theorem ElsePosition.indices {test yes other t v}
    (pos : ElsePosition d b w yes other u hint y a t v)
    (first : IfFirst d b w test yes other u hint y) (valid : RhsIndices b w) :
    RhsIndices a t := by
  cases pos with
  | early => exact ⟨valid.1,Good.none⟩
  | later _ block _ =>
    obtain ⟨state,dest⟩ := first.indices valid
    obtain ⟨le,after,val⟩ := (Index.step d).blockAt _ _ dest (Extent.refl _) state block
    exact ⟨after,inferredIndex (Bound.more le dest) val⟩

theorem setIndices {i : Extent} (good : Good i w) : Good i (setWant w) := by
  unfold setWant
  split
  · exact Good.some (Good.setTy (Good.unsome good))
  exact Good.none

/-- Skipping a previously checked seed must still supply an allocated
type to the next element. Keep the seed valid across all earlier rows. -/
theorem StepPosition.indices {xs pre is j} (pos : StepPosition d xs pre b is w j a hint)
    (valid : RhsIndices b w) (seed : Good (extent b) pre) : RhsIndices a hint := by
  induction pos with
  | here => exact valid
  | next _ run _ ih =>
    obtain ⟨le,state,val⟩ := (Index.step d).exprAt _ _ valid.2 (Extent.refl _) valid.1 run
    exact ih ⟨state,Good.some (Good.getD (Bound.more le valid.2) (Good.val val))⟩ (Bound.more le seed)
  | skip hit _ ih =>
    subst pre
    have val := Good.second (Good.unsome seed)
    exact ih ⟨valid.1,Good.some (Good.getD valid.2 (Good.val val))⟩ seed

theorem ListPosition.indices {xs j} (pos : ListPosition d xs b w j a hint)
    (valid : RhsIndices b w) : RhsIndices a hint := by
  cases pos with
  | first => exact valid
  | direct _ path => exact path.indices valid Good.none
  | later _ run path =>
    obtain ⟨_,state,val⟩ := (Index.step d).exprAt _ _ Good.none (Extent.refl _) valid.1 run
    exact path.indices ⟨state,Good.some (Good.siblingTy (Good.val val))⟩
      (Good.some (Good.makePair trivial val))

theorem mapIndices {i : Extent} (good : Good i w) : Good i (mapWants w) := by
  unfold mapWants
  split
  · obtain ⟨key,val⟩ := Good.mapTy (Good.unsome good)
    exact Good.makePair (Good.some key) (Good.some val)
  exact Good.makePair Good.none Good.none

theorem RowPosition.indices {xs kw vw j} (pos : RowPosition d b xs kw vw j a x hint)
    (valid : Index.State (extent b) b) (key : Good (extent b) kw) (val : Good (extent b) vw) :
    RhsIndices a hint := by
  induction pos with
  | key => exact ⟨valid,key⟩
  | value run =>
    obtain ⟨le,state,_⟩ := (Index.step d).exprAt _ _ key (Extent.refl _) valid run
    exact ⟨state,Bound.more le val⟩
  | later k v _ ih =>
    obtain ⟨le,mid,kv⟩ := (Index.step d).exprAt _ _ key (Extent.refl _) valid k
    have value := Bound.more le val
    obtain ⟨more,state,vv⟩ := (Index.step d).exprAt _ _ value (Extent.refl _) mid v
    exact ih state (Bound.more more (inferredIndex (Bound.more le key) kv))
      (inferredIndex (Bound.more more value) vv)

theorem Initializers.indices {fs gs} (path : Initializers d fs b gs a)
    (valid : Index.State (extent b) b) (fields : Good (extent b) fs) :
    Index.State (extent a) a ∧ Good (extent a) fs := by
  induction path with
  | nil => exact ⟨valid,fields⟩
  | cons found run _ ih =>
    have hint := Good.some (Good.field (fields _ (List.mem_of_find?_eq_some found)))
    obtain ⟨le,state,_⟩ := (Index.step d).exprAt _ _ hint (Extent.refl _) valid run
    exact ih state (Bound.more le fields)

/-- The successful struct lookup rules out the default row returned
by an out-of-bounds read. Its owner survives the initializer loop. -/
theorem spreadIndices {p args gs base sp v fs first}
    (run : (Check.exprBodyAt (d+2) (.mk (.struct p args gs (some base)) sp) w).run b = .ok (v,z))
    (start : (recordStart d p args gs w sp).run b = .ok (some (fs,first),a))
    (valid : Index.State (extent b) b) : RhsIndices a (some v.ty) := by
  obtain ⟨_,eq,_,_,_,_,pre,⟨id,ty,kind⟩,_⟩ := spreadRun run
  cases Nat.succ.inj eq
  rw [start] at pre
  cases pre
  obtain ⟨_,_,le,state⟩ := recordIndices start valid
  rw [ty]
  refine ⟨state,Good.some (Bound.more le (Index.Nominal.single ?_))⟩
  by_cases lt : id < first.types.size
  · exact lt
  rw [getElem!_def,Array.getElem?_eq_none (Nat.le_of_not_gt lt)] at kind
  contradiction

/-- Shorthand checks can allocate types just like explicit values.
Keep the whole declaration available at the selected field, including
when resolving a named constructor extended the table first. -/
theorem writtenIndices {p args gs base sp key f}
    (pos : BodyRecords.WrittenField d b p args gs base sp w a key e f)
    (valid : RhsIndices b w) : RhsIndices a (some f.ty) := by
  obtain @⟨pre,_,start,fs,_,_,_,_,_,id,_,_,route,eq,before,found,checked,_⟩ := pos
  have row : Index.State (extent start) start ∧ Good (extent start) fs := by
    cases route with
    | record init decl =>
      have state := (init.index valid.1).2
      have kind := Good.kind (Good.arrayBang (i := id) state.types (by checker_index))
      rw [decl] at kind
      exact ⟨state,Good.records kind⟩
    | @named _ i _ cs _ _ init ctor ctors =>
      obtain ⟨le,state⟩ := init.index valid.1
      obtain ⟨_,next,_⟩ := (Index.step d).resolveCtorAt _ _ (Bound.more le valid.2)
        (Extent.refl _) state ctor
      obtain ⟨_,_,entries⟩ := Index.Safe.variantCtors (.def_ id) (by checker_index)
        (Extent.refl _) next ctors
      exact ⟨next,Good.fields (Good.bang (Good.getD entries Good.nil) (Good.makeCtor Good.nil))⟩
  clear route eq checked
  induction before with
  | nil => exact ⟨row.1,Good.some (Good.field (row.2 _ (List.mem_of_find?_eq_some found)))⟩
  | cons lookup check _ ih =>
    have hint := Good.some (Good.field (row.2 _ (List.mem_of_find?_eq_some lookup)))
    cases check with
    | explicit expr =>
      obtain ⟨le,next,_⟩ := (Index.step d).exprAt _ _ hint (Extent.refl _) row.1 expr
      exact ih ⟨next,Bound.more le row.2⟩
    | shorthand path _ =>
      obtain ⟨le,next,_⟩ := (Index.step d).pathExprAt _ _ hint (Extent.refl _) row.1 path
      exact ih ⟨next,Bound.more le row.2⟩

theorem Slot.indices {sp i kind m} (pos : Slot c sp i b kind w n d a x hint m)
    (valid : RhsIndices b w) : RhsIndices a hint := by
  cases pos with
  | written field => exact writtenIndices field valid
  | initializer _ start _ pre found _ _ =>
    obtain ⟨state,fields,_⟩ := recordIndices start valid.1
    obtain ⟨after,rows⟩ := pre.indices state fields
    exact ⟨after,Good.some (Good.field (rows _ (List.mem_of_find?_eq_some found)))⟩
  | spread run start _ => exact spreadIndices run start valid.1
  | fallback first _ pos => exact pos.indices first valid
  | entry pos =>
    have hints := mapIndices valid.2
    exact pos.indices valid.1 (Good.first hints) (Good.second hints)
  | seq pos => exact pos.indices ⟨valid.1,seqIndices valid.2⟩
  | set pos _ => exact pos.indices ⟨valid.1,setIndices valid.2⟩
  | member order _ pos =>
    obtain ⟨state,dest⟩ := (order.indices valid.1).2
    exact pos.indices ⟨state,setIndices dest⟩

/-- Every visit carries its own checker state and hint. False indices
represent skipped prefixes and can still lead to real operand checks. -/
theorem VisitPath.indices {actual} (path : VisitPath rs c actual d b x w n)
    (selected : BodyLimits.roots st = .ok rs) : RhsIndices b w := by
  obtain ⟨_,_,checked⟩ := path.checkedModel
  have start : ∀ {c i a e t}, Boundary rs c i a e t → RhsIndices a t :=
    fun root => (root.indices checked selected).1
  have bool : ∀ i, Good i (some Check.Ty.bool) := fun _ => Good.some (Index.Nominal.scalar trivial)
  induction path with
  | root ok entry pos => exact start (pos.boundary ok entry)
  | predicate site => exact start (.predicate site.path)
  | guardLet site => exact start (.matching site.path)
  | guard site => exact start (.action (.guard site.path))
  | returned site ordinary miss => exact start (.action (.returned site.path ordinary miss))
  | seqFilter _ _ enter ih => exact ⟨(enterIndices enter ih).1,bool _⟩
  | seqValue _ _ enter guard _ _ _ ih => exact guard.indices (enterIndices enter ih)
  | ifGuard _ _ first _ ih => exact ⟨(first.indices ih).1,bool _⟩
  | ifElseTail _ _ _ first pos ih => exact pos.indices first ih
  | ifThen _ _ _ first enter pos ih => exact pos.indices (enterIndices enter (first.indices ih))
  | blockChild _ _ enter pos ih => exact pos.indices (enterIndices enter ih)
  | item _ _ pos ih => exact pos.indices ih.1 (tupleIndices ih.2)
  | argument _ _ pos _ _ _ ih => exact pos.indices ih
  | heldField _ _ _ _ _ ih | guarded _ _ _ _ _ _ ih => exact ih
  | indexKey _ _ run domain _ _ ih => exact domain.indices ih.1 run
  | endpoint _ _ child ih => exact endpointIndices child ih.1
  | operand _ _ _ _ pos ih | compared _ _ _ _ pos ih
  | subset _ _ _ pos _ _ ih | typedOrder _ _ _ _ _ _ pos ih => exact pos.indices ih.1
  | probe _ _ order ih => exact (order.indices ih.1).1
  | container _ _ order _ _ ih => exact (order.indices ih.1).2
  | memberBound _ _ order pos ih => exact endpointIndices pos (order.indices ih.1).2.1
  | typedPrefix _ _ _ _ ih => exact ih
  | typedLeft _ _ _ _ _ ih => exact ⟨ih.1,Good.optionMap ih.2 fun _ h => Good.operand h⟩
  | typedRight _ _ _ _ prev ih => exact TypedOp.rightIndices prev ih
  | typedSibling _ _ _ prev ih => exact prev.indices ih
  | arithRight _ _ _ _ tree ih | logicRight _ _ _ _ tree ih => exact tree.indices ih.1
  | logicLeft _ _ _ _ _ ih => exact ⟨ih.1,bool _⟩
  | arm _ _ child _ _ _ row _ _ _ _ _ ih => exact row.indices ih child
  | stored _ _ _ ih | component _ _ ih | scrutinee _ _ ih | indexed _ _ ih
  | negated _ _ ih | minus _ _ _ _ ih | arithLeft _ _ _ _ _ ih
  | getterReceiver _ _ _ _ ih => exact ⟨ih.1,Good.none⟩

theorem statementRoom {step tail ss Γ} (path : StmtPath rs tail step d b ss n Γ c) :
    8 * n+4 ≤ d ∧ d < checkDepth := by
  induction path with
  | root => cases step <;> decide
  | suffix _ _ _ ih => omega

private theorem NameVisit.fuel {tail ss cx u y t k}
    (pos : NameVisit d tail w c b ss n cx u y t k) : k ≤ n := by
  induction pos <;> omega

private theorem Element.fuel {xs ws u y t k}
    (pos : Element d b xs ws n u y t k) : k ≤ n := by
  induction pos <;> omega

private theorem slotFuel {sp i kind u t k}
    (pos : Slot c sp i b kind w n d u x t k) :
    8 * (n+1) ≤ i → 8 * (k-1) ≤ d := by
  cases pos <;> intros <;> omega

set_option maxHeartbeats 1000000 in
/-- Each descending edge spends at most eight checker levels per
translation step. Truncated subtraction also covers zero fuel and
flattened prefixes whose checker index does not move. -/
theorem VisitPath.checkerRoom {actual} (path : VisitPath rs c actual d b x w n) :
    8 * n ≤ d := by
  induction path with
  | root _ _ pos => cases pos <;> decide
  | predicate site | guardLet site | guard site | returned site _ _ =>
    have := statementRoom site.path
    omega
  | ifThen _ _ _ _ _ pos ih | blockChild _ _ _ pos ih =>
    have := pos.fuel
    omega
  | item _ _ pos ih =>
    have := pos.fuel
    omega
  | argument _ _ pos _ _ _ ih => exact slotFuel pos ih
  | heldField _ _ _ _ _ ih | guarded _ _ _ _ _ _ ih => exact ih
  | arm _ _ _ _ _ _ _ _ seen _ _ _ ih => have := seen.smaller; omega
  | probe _ _ order ih => cases order <;> omega
  | typedSibling _ _ _ prev ih => cases prev <;> omega
  | arithLeft _ _ _ _ left ih | logicLeft _ _ _ _ left ih => cases left <;> omega
  | compared =>
    unfold comparisonFuel
    split
    · split
      · omega
      · unfold equalityFuel; split <;> omega
    · omega
  | typedLeft | typedPrefix | typedOrder => unfold equalityFuel; split <;> omega
  | container => split <;> omega
  | minus => unfold minusCost; split <;> omega
  | _ => omega

/-- Even an entry at zero fuel retains its statement-depth margin. -/
theorem VisitPath.entryRoom {actual} (path : VisitPath rs c actual d b x w n) :
    d < checkDepth ∧ (actual = true → n+3 ≤ d ∨ d+3 < checkDepth) := by
  have bound := path.checkerRoom
  have depth : 6 < checkDepth := by decide
  exact ⟨path.location.1,fun _ => by omega⟩

/-- Recover the arm translation directly from the committed match,
including the checker state after the arms and the final tag table.
Only the input indices and the relative fuel bound are local. -/
theorem ScopedDescent.plannedBranches {Φ : FnTyEnv} {Γ : TyEnv} {sp} {τ : Ty}
    (descend : ScopedDescent rs d Φ Γ c)
    (plain : c.wantAtRec c.unit sp = none) (initial : Frame st b Γ c)
    (path : ValuePath rs c (d+3) b (.mk (.match_ x arms) sp) w (n+1))
    (resultLayout : Front.lay st Front.layDepth y.ty = some τ)
    (valid : RhsIndices b w) (room : n+1 ≤ d)
    (later : arms ≠ [] → Pass.Tables z c.st) :
    MatchBranches d n Φ Γ c τ b x arms sp w y z := by
  intro k v a t σ s fuel child schedule origin recorded layout _
  subst n
  obtain ⟨_,_,checked⟩ := path.checkedModel
  obtain ⟨history⟩ := checkedHistory checked
  have registry : BodyStmt.Guard.Registry c.st := by
    rw [initial.finalState]
    exact BodyStmt.Guard.registered history descend.selected
  have names : ConstructorNames c.st v.ty := by
    rw [initial.finalState]
    exact (BodyStmt.MatchRhs.Tags.checked checked).names _
  have clear : c.st.opaqueTys = [] := by rw [initial.finalState]; exact path.noOpaque
  obtain ⟨first,ty⟩ := matchIndices valid child
  have scan : ArmScan c t k arms :=
    (descend.budget path).2.2.2 plain k t rfl recorded
  by_cases empty : arms = []
  · subst arms
    refine scan.plan (by intro i _; rw [clear]; rfl) layout ?_ ?_ s
    · intro queue
      apply queue.orderedWithin
      intro q e fuel j fromArms
      obtain ⟨_,_,_,mem,_⟩ := fromArms
      simp at mem
    intro cs table known Δ ctor ts binds e j env member fields pick
    contradiction
  refine scan.checkedPlan schedule first.1 ty first.2 (later empty) path.matchScope
    (initial.transport (exprPreserves child)) registry (path.unitBound descend.selected)
    clear names origin layout room ?_ s
  intro p e u m hint fuel j Δ cx row scope paid scanned frame back
  obtain ⟨r,last,run,lay⟩ := row.body
  have target := (lay st Front.layDepth).trans resultLayout
  cases fuel with
  | zero => contradiction
  | succ i =>
    by_cases lit : BVLiteral τ e
    · exact lit.argument (descend.bounds.arm path plain child schedule recorded layout
        row scope scanned run target lit)
    have visit := VisitPath.arm path plain child schedule recorded layout row scope
      ⟨scanned,Nat.lt_succ_of_le paid,back⟩ run target lit
    exact ((descend.arm scope visit Δ).ready (Nat.le_refl _) visit frame run
      (fun _ _ _ _ => target)).2

/-- A committed expression provides its checker exit directly. -/
theorem BodyUse.checkedBranches {Φ : FnTyEnv} {Γ : TyEnv} {sp result out} {τ : Ty}
    (here : BodyUse rs (d+1) b (.mk (.match_ x arms) sp) w y z result out (n+1) Φ Γ c τ)
    (descend : ScopedDescent rs d Φ Γ c)
    (plain : c.wantAtRec c.unit sp = none)
    (valid : RhsIndices b w) (room : n+1 ≤ d) :
    MatchBranches d n Φ Γ c τ b x arms sp w y z := by
  refine descend.plannedBranches plain here.toFrame here.path
    ((here.finish.layout st Front.layDepth).symm.trans here.layout) valid room ?_
  intro _
  rw [here.finalState]
  exact (here.path.afterExit here.selected here.finish.body).toTables

/-- Even a caller with only the arm schedule can recover the exit
before applying the same selected-row proof. No pattern history
assumption is needed for the selected bodies. -/
theorem ScopedDescent.matchBranches {x : SExpr} {arms : List _root_.Surface.Arm}
    {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {sp : Span} {τ : Ty}
    {before after : St} {want : Option Check.Ty} {v : V}
    (descend : ScopedDescent rs d Φ Γ cx)
    (plain : cx.wantAtRec cx.unit sp = none) (frame : Frame st before Γ cx)
    (path : ValuePath rs cx (d+3) before (.mk (.match_ x arms) sp) want (n+1))
    (resultLayout : Front.lay st Front.layDepth v.ty = some τ)
    (_history : PatternHistory d n cx before x arms sp want v after) :
    MatchBranches d n Φ Γ cx τ before x arms sp want v after := by
  intro k y a t σ s fuel child schedule
  have room := path.checkerRoom
  refine descend.plannedBranches plain frame path resultLayout (path.indices descend.selected)
    (by omega) ?_ fuel child schedule
  intro live
  obtain ⟨_,body⟩ := schedule.exit child live
  rw [frame.finalState]
  exact (path.afterExit descend.selected body).toTables

/-- A match at statement depth has both inputs to checkedBranches.
The action sites sit one checker level below the predicate sites. -/
theorem BodyUse.entryBranches {Φ : FnTyEnv} {Γ : TyEnv} {sp result out} {τ : Ty}
    (here : BodyUse rs (d+1) b (.mk (.match_ x arms) sp) w y z result out (n+1) Φ Γ c τ)
    (descend : ScopedDescent rs d Φ Γ c)
    (plain : c.wantAtRec c.unit sp = none) (outer : ¬ d+3+3 < checkDepth) :
    MatchBranches d n Φ Γ c τ b x arms sp w y z := by
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  have root := ((here.path.location.2 rfl).resolve_right outer).1
  have room := (here.path.entryRoom.2 rfl).resolve_right outer
  intro _ _ _ _ _ _ fuel child schedule origin recorded layout translated
  exact here.checkedBranches descend plain (root.indices checked here.selected).1
    (by omega) fuel child schedule origin recorded layout translated

/-- Match translation at any visited depth. The checker indices and
resolver budget both come from the parent path, including after
ordered retry and nested alternatives. -/
theorem BodyUse.checkedMatch {Φ : FnTyEnv} {Γ : TyEnv} {sp result out} {τ : Ty}
    (here : BodyUse rs (d+1) b (.mk (.match_ x arms) sp) w y z result out (n+1) Φ Γ c τ)
    (descend : ScopedDescent rs d Φ Γ c) (history : TypeHistory rs c)
    (plain : c.wantAtRec c.unit sp = none) (read : RecordedLayout c sp τ) :
    ∃ term, tr (n+1) Φ Γ c (.mk (.match_ x arms) sp) = .ok ⟨τ,term⟩ := by
  have bound := here.path.checkerRoom
  exact descend.matchTerm history plain here.toFrame here.path here.finish.body read
    (here.checkedBranches descend plain (here.path.indices here.selected) (by omega))

/-- Close the match rule independently of the other expression cases. -/
theorem matchHistory {sp : Span} {v : V} : MatchHistory d n c b x arms sp w v z where
  translate := fun here => here.checkedMatch

theorem CoreRules.complete (laws : CoreRules rs c) : Rules rs c where
  toCoreRules := laws
  branches := fun _ _ => matchHistory

/-- Use the same derived match step after each lexical extension. -/
theorem Cases.ofCore (laws : ∀ {cx}, NestedScopes rs c cx → CoreRules rs cx) :
    Cases rs c where
  toRules := (laws .here).complete
  nested := fun scope _ => (laws scope).complete

/-- The family needs the non-match rules at reached scopes and the
action probe. Pattern checks come from the visited match itself. -/
theorem expressionsOfCore
    (laws : ∀ {step d b ss tail n Γ c}, BodyStmt.StmtReached rs step d b ss tail n Γ c →
      ∀ {cx}, NestedScopes rs c cx → CoreRules rs cx)
    (probe : ∀ {d b e n Γ c u},
      BodyStmt.StmtReached rs true (d+1) b [] e (n+1) Γ c → BodySound.CallForm e →
      (Check.actionCallAt d e).run b = .ok (none,u) →
      Preserves b u ∧ calledAction c e = none) :
    BodySound.Expressions rs where
  cases := fun site => Cases.ofCore (laws site)
  probe := probe

section NamedRow

variable {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty} {p : _root_.Surface.Path} {sp : Span}
  {args : List _root_.Surface.TypeExpr} {gs : Families.Records.Entries}
  {raw result : V} {mid m : St} {cs : Option (List Check.Ctor)} {i id : Nat}

/-- Recover the named constructor at the final table, even for an
inner check with no subsequent expected-value pass. The checker
indices are those after type arguments have been resolved. -/
theorem BodyUse.bracePayload
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs none) sp) w raw mid result z n Φ Γ c τ)
    (start : BodyRecords.RowStart d p args b a)
    (ctor : (Check.resolveCtorAt d p w).run a = .ok (some (.def_ id,i),u))
    (ctors : (Check.variantCtors (.def_ id)).run u = .ok (cs,u))
    (rows : BodyRecords.RowChecks d (cs.getD [])[i]!.fields u gs m)
    (note : (Check.noteRes p.span (.ctor (.def_ id) i)).run m = .ok ((),mid)) :
    c.literalCtor (.def_ id) (some (.ctor (.def_ id) i)) = some (i,(cs.getD [])[i]!.fields) := by
  obtain ⟨valid,expect⟩ := here.path.indices here.selected
  obtain ⟨le,allocated⟩ := start.index valid
  have after := here.path.afterExit here.selected here.finish.body
  rw [← here.finalState] at after
  have suffix := rows.tables.trans (((Pass.Safe.noteRes _ _).tables note).trans after.toTables)
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨history⟩ := checkedHistory checked
  have registry := BodyStmt.Guard.registered history here.selected
  rw [← here.finalState] at registry
  exact BodyLayout.RecordVisit.payload (c := ⟨c,Thunk.mk fun _ => some b⟩) ctor ctors
    allocated (Index.Bound.more le expect) suffix registry

/-- The final resolution at a named row is the write after its
last field. A direct struct lookup cannot bypass the conflict check
because the payload has already been located in the final table. -/
theorem BodyUse.braceRead
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs none) sp) w raw mid result z n Φ Γ c τ)
    (start : BodyRecords.RowStart d p args b a)
    (ctor : (Check.resolveCtorAt d p w).run a = .ok (some (.def_ id,i),u))
    (ctors : (Check.variantCtors (.def_ id)).run u = .ok (cs,u))
    (rows : BodyRecords.RowChecks d (cs.getD [])[i]!.fields u gs m)
    (note : (Check.noteRes p.span (.ctor (.def_ id) i)).run m = .ok ((),mid))
    (ty : raw.ty = .def_ id) (history : TypeHistory rs c) (trace : ScanTrace rs c) :
    c.checkTy sp = .ok (.def_ id) ∧
    c.resAtRec c.unit p.span = some (.ctor (.def_ id) i) ∧
    c.literalCtor (.def_ id) (c.resAtRec c.unit p.span) = some (i,(cs.getD [])[i]!.fields) := by
  have payload := here.bracePayload start ctor ctors rows note
  obtain ⟨_,inner⟩ := here.finish.inner
  have read : c.tyAtRec c.unit sp = some (.def_ id) := by
    rcases (history here.path inner).read (here.path.innerRecording here.selected inner)
      here.site (innerSlot inner) with found | ⟨narrow,_⟩
    · rw [← ty]; exact found
    rw [ty] at narrow
    contradiction
  obtain ⟨j,scan⟩ := trace.composite here.path (by intro lit; cases lit)
  obtain ⟨sc,same,job,_⟩ := BodyRecords.contextOf c
  have ok := (job _ _ _).mpr scan
  have typed : BodyLimits.typed sc sp = some (.def_ id) := by
    rw [BodyLimits.typed,same]; exact read
  have variant : BodyLayout.RecordVisit.direct sc (.def_ id) = none := by
    simp only [BodyLayout.RecordVisit.direct,same]
    cases slot : c.st.types[id]? with
    | none => rfl
    | some item =>
      obtain ⟨name,kind⟩ := item
      cases kind <;> try rfl
      simp [Cx.literalCtor,Cx.ctorInfo,slot] at payload
  have clean : BodyLimits.Failure.resolutionClash sc p.span = false := by
    apply Bool.eq_false_iff.mpr
    intro clash
    exact BodyLayout.RecordVisit.Issue.rejects (.lookup typed (.conflict variant clash)) ok
  rw [same] at clean
  have pre := start.progress.trans ((((Pass.step d).resolveCtorAt _ _).progress ctor).trans rows.progress)
  have hit := here.nameWrite pre note (.refl _) (BodyLayout.PathVisit.resOwner note) clean
  exact ⟨by rw [Cx.checkTy,read]; rfl,hit,by rwa [hit]⟩

/-- Reopen the precise checker call for a declared field. The
explicit site may follow shorthand values and may belong to a named
payload. Field uniqueness gives the declaration used by trDest. -/
theorem BodyUse.writtenChild {base fs depth key f g e σ}
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs base) sp) w raw mid result z (k+2) Φ Γ c τ)
    (ty : raw.ty = .def_ id)
    (route : BodyRecords.FieldRoute d b p args gs w id base fs a m mid)
    (names : (fs.map (·.name)).Nodup)
    (site : BodyRecords.ExplicitSite d depth k c a m fs gs f g key e) (lay : c.lay f.ty = .ok σ) :
    ∃ u y v, Slot c sp (d+4) b (.struct p args gs base) w (k+1) d u e (some f.ty) (k+1-2) ∧
      Frame st u Γ c ∧ (Check.exprAt d e (some f.ty)).run u = .ok (y,v) ∧
      Front.lay st Front.layDepth y.ty = some σ := by
  cases site.sameDeclaration names
  obtain ⟨pre,rest,u,v,y,pos,earlier,expr,later⟩ := site.checked
  have found := List.find?_some site.found
  have keyEq : key.text = f.name := eq_of_beq found
  have field : BodyRecords.WrittenField d b p args gs base sp w u key e f :=
    .atEntry here.finish.body ty route pos earlier (by rw [keyEq]; exact site.decl) expr later
  refine ⟨u,y,v,.written field,here.toFrame.transport (writtenPrefix field).2,expr,?_⟩
  obtain ⟨_,_,_,_,trace⟩ := traceExpr expr
  refine trace.expectedLayout.trans ?_
  rw [← here.finalState]
  unfold Cx.lay at lay
  split at lay <;> try contradiction
  cases lay
  assumption

/-- Explicit fields use the caller's scope or the temporary for a
computed base. The same checker slot supplies both recursive visits.
A literal emitted directly by trAt need not support a value visit. -/
theorem BodyUse.writtenValues {base fs depth} {Δ : TyEnv} {cx : Cx}
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs base) sp) w raw mid result z (k+2) Φ Γ c τ)
    (plain : c.wantAtRec c.unit sp = none) (ty : raw.ty = .def_ id)
    (route : BodyRecords.FieldRoute d b p args gs w id base fs a m mid)
    (names : (fs.map (·.name)).Nodup)
    (scope : (cx = c ∧ Δ = Γ) ∨
      (∃ x, base = some x ∧ cx = c.deeper ∧ Δ = Γ.extend (c.temp "base") τ))
    (go : Descent rs (d+1) Φ Γ c) (under : ∀ x, base = some x → BaseDescent rs (d+1) Φ c)
    (recording : LayoutRecording rs c) :
    BodyRecords.FieldValues d depth k Φ Δ cx a m fs gs := by
  intro f g key e σ site layout _ bits
  have original : BodyRecords.ExplicitSite d depth k c a m fs gs f g key e := by
    refine ⟨site.member,site.found,site.decl,site.checked,?_⟩
    rcases scope with ⟨rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> exact site.passed
  have lay : c.lay f.ty = .ok σ := by
    rcases scope with ⟨rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> exact layout
  have field : Front.lay c.st Front.layDepth f.ty = some σ := by
    unfold Cx.lay at lay
    split at lay <;> try contradiction
    cases lay; assumption
  cases original.sameDeclaration names
  obtain ⟨u,y,v,pos,frame,run,shape⟩ := here.writtenChild ty route names original lay
  have other : ¬ BVLiteral σ e := by
    intro lit
    have fits := go.bounds.slot ⟨_,_,_,_,_,_,here.path,plain,pos⟩ run shape lit
    refine bits ⟨?_,lit,fits⟩
    cases lit <;> have width := literalWidth (by rfl) run field <;>
      cases eq : f.ty <;> rw [eq] at width <;> first | contradiction | exact ⟨_,_,rfl⟩
  obtain ⟨q,same,_,dest⟩ := site.passed
  have expected := BodyRecords.destinationExpected dest
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := by
    cases eq : k-1 with
    | zero =>
      obtain ⟨_,bad⟩ := BodyLimits.Failure.expectedZero (d := depth) (c := q) (e := e)
      rw [eq,bad] at expected
      contradiction
    | succ j => exact ⟨j,by omega⟩
  have visit := VisitPath.argument here.path plain pos run shape other
  have ready : Ready j Φ Δ cx e σ := by
    rcases scope with ⟨rfl,rfl⟩ | ⟨x,rfl,rfl,rfl⟩
    · exact go.ready (Nat.le_succ _) visit frame run (fun _ _ _ _ => shape)
    have moved := VisitPath.heldField here.path plain pos visit
    exact (under x rfl moved _).ready (Nat.le_succ _) moved (frame.temporary here.path.baseSpace)
      run (fun _ _ _ _ => shape)
  split
  · by_cases direct : cx.wantAtRec cx.unit e.sp ≠ none ∨ natNested f.ty = false
    · exact BodyRecords.fieldDestination layout direct ready
    have nested : natNested f.ty = true := by
      cases h : natNested f.ty
      · exact (direct (.inr h)).elim
      rfl
    have nat : mentionsNat f.ty = true := (Bool.and_eq_true _ _).mp nested |>.2
    have step : NatStep cx e f.ty := by
      intro active unmet src read
      have on : (q.wantAtRec q.unit e.sp).isNone = true := by rw [same]; exact congrArg Option.isNone unmet
      have hit : BodyLimits.typed q e.sp = some src := by rw [same]; exact read
      simp only [BodyLimits.Failure.destinationRun,active,on,hit,Bool.and_self,↓reduceIte] at dest
      obtain ⟨⟨⟩,ok,_⟩ := BodyLimits.splitRun dest
      exact ⟨_,ok⟩
    obtain ⟨_,term⟩ := ready.2
    have read := recording.argument visit here.finalState run shape
    refine step.term nat ?_ ?_ term
    all_goals rcases scope with ⟨rfl,_⟩ | ⟨_,_,rfl,_⟩ <;> assumption
  intro i eq _
  cases eq
  exact ready

/-- Translate the named variant by descending through the written fields.
The lexical scope must still reflect absent locals.
Shorthand reads, declaration order and injection all use the row
selected by the checker, including on an inner operand. -/
theorem BodyUse.braceTerm
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs none) sp) w raw mid result z n Φ Γ c τ)
    (start : BodyRecords.RowStart d p args b a)
    (ctor : (Check.resolveCtorAt d p w).run a = .ok (some (.def_ id,i),u))
    (ctors : (Check.variantCtors (.def_ id)).run u = .ok (cs,u))
    (rows : BodyRecords.RowChecks d (cs.getD [])[i]!.fields u gs m)
    (note : (Check.noteRes p.span (.ctor (.def_ id) i)).run m = .ok ((),mid))
    (complete : BodyRecords.CompleteRow (cs.getD [])[i]!.fields gs)
    (ty : raw.ty = .def_ id) (history : TypeHistory rs c) (trace : ScanTrace rs c)
    (plain : c.wantAtRec c.unit sp = none)
    (free : BodyRecords.ReflectsLocals b c)
    (go : Descent rs (d+1) Φ Γ c) :
    ∃ term, tr n Φ Γ c (.mk (.struct p args gs none) sp) = .ok ⟨τ,term⟩ := by
  obtain ⟨recorded,read,lookup⟩ := here.braceRead start ctor ctors rows note ty history trace
  obtain ⟨depth,seen⟩ := trace.composite here.path (by intro lit; cases lit)
  have scan := VisitScan.canonical.mpr seen
  have normal : BodyStmt.scanCx c = BodyRecords.ValueScan.scanCx c := by
    simp [BodyStmt.scanCx,BodyStmt.caller,BodyRecords.ValueScan.scanCx,here.path.unmet]
  rw [normal] at scan
  obtain ⟨k,rfl,pass⟩ := BodyRecords.namedBudget plain recorded lookup scan
  have selected : ∃ name decl item, c.st.types[id]? = some ⟨name,.variant decl⟩ ∧
      decl[i]? = some item ∧ item.fields = (cs.getD [])[i]!.fields := by
    rw [read] at lookup
    cases table : c.st.types[id]? with
    | none => simp [Cx.literalCtor,Cx.ctorInfo,table] at lookup
    | some defn =>
      obtain ⟨name,kind⟩ := defn
      cases kind <;> simp [Cx.literalCtor,Cx.ctorInfo,table,guard,pure,Except.pure] at lookup
      rename_i decl
      cases tag : decl[i]? with
      | none => simp [tag] at lookup
      | some item =>
        refine ⟨name,decl,item,rfl,tag,?_⟩
        simpa [List.getElem?_map,tag] using lookup
  obtain ⟨_,decl,item,table,index,same⟩ := selected
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨h⟩ := checkedHistory checked
  have published := BodyRecords.checkedPublications h
  rw [← here.finalState] at published
  have names := published.variant table _ (List.mem_of_getElem? index)
  have tag : (BodyStmt.Guard.rows decl)[i]? = some (item.name,item.fields) := by
    rw [BodyStmt.Guard.rows,List.getElem?_map,index]; rfl
  rw [same] at names tag
  have clear : c.st.opaqueTys = [] := by rw [here.finalState,here.path.noOpaque]
  have layout : Front.lay c.st Front.layDepth (.def_ id) = some τ := by
    rw [here.finalState,← ty]
    exact (here.finish.layout st Front.layDepth).symm.trans here.layout
  have info : c.ctorInfo (.def_ id) = .ok (BodyStmt.Guard.rows decl) := by
    rw [Cx.ctorInfo,table]; rfl
  obtain ⟨pts,rfl,types,all⟩ := BodyRecords.flatLayouts clear info layout
  obtain ⟨ts,fields,slot,_⟩ := all _ i (List.mk_mem_zipIdx_iff_getElem?.mpr tag)
  have route : BodyRecords.FieldRoute d b p args gs w id none (cs.getD [])[i]!.fields u m mid :=
    .named start ctor ctors complete note
  obtain ⟨xs,run,ordered⟩ := here.orderedFields
    (term := (none : Option (Tm Φ Γ (Front.tupTy ts)))) pass route rows free (.inl ⟨rfl,rfl⟩)
      fields names rfl (here.writtenValues plain ty route names (.inl ⟨rfl,rfl⟩) go
        (by intro x eq; contradiction) (history.layouts here.selected go.budget))
  obtain ⟨value,payload⟩ := BodyRecords.rowPayload ordered
  obtain ⟨term,hit⟩ := BodyRecords.injectAt slot value
  have lay : c.lay (.def_ id) = .ok (Front.sumTy pts) := by rw [Cx.lay,layout]; rfl
  refine ⟨term,?_⟩
  rw [tr,plain]
  simp only [recorded,lay,table,lookup,fields,types,run,payload,hit,
    Bind.bind,Except.bind,pure,Except.pure,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
    Tm.at?,dite_eq_left rfl,Tm.cast] <;> rfl

/-- Recover both forms of brace construction at the depth of the
initializer checks. The final type slot names a declaration, so the
checker cannot have taken the option route or narrowed to Nat. -/
theorem BodyUse.braceConstruction {base}
    (here : BodyUse rs (d+1) b (.mk (.struct p args gs base) sp) w raw mid result z n Φ Γ c τ)
    (history : TypeHistory rs c) (trace : ScanTrace rs c) :
    ∃ j id, d = j+1 ∧ raw.ty = .def_ id ∧ c.checkTy sp = .ok (.def_ id) ∧
      BodyRecords.Construction j b p args gs w base raw mid := by
  obtain ⟨_,id,_,slot,_⟩ := (trace.budgetAt here.path).2.2.2
  change c.tyAtRec c.unit sp = some (.def_ id) at slot
  obtain ⟨_,inner⟩ := here.finish.inner
  have owner : raw.ty = .def_ id := by
    rcases (history here.path inner).read (here.path.innerRecording here.selected inner)
      here.site (innerSlot inner) with direct | ⟨_,narrow⟩
    · exact Option.some.inj (direct.symm.trans slot)
    exact nomatch narrow.symm.trans slot
  have run := here.finish.body
  rw [Check.exprBodyAt.eq_def] at run
  change (Check.structExprAt d p args gs base w sp).run b = .ok (raw,mid) at run
  cases d with
  | zero => rw [Check.structExprAt.eq_def] at run; contradiction
  | succ j =>
    exact ⟨j,id,rfl,owner,by rw [Cx.checkTy,slot]; rfl,(BodyRecords.structChecks run).1⟩

/-- The checker can allocate a fresh struct before the first
initializer. Keep that row through all fields and the possible
spread, then recover the payload layouts at the final table. -/
theorem BodyUse.writtenLayout {base fs}
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs base) sp) w raw mid result z n Φ Γ c τ)
    (ty : raw.ty = .def_ id) (read : c.checkTy sp = .ok (.def_ id))
    (plain : c.wantAtRec c.unit sp = none)
    (decl : a.types[id]!.kind = .struct fs)
    (rows : BodyRecords.RowChecks d fs a gs m)
    (finish : BodyRecords.RowFinish d id fs gs m base mid)
    (trace : ScanTrace rs c) :
    ∃ name ts, τ = Front.tupTy ts ∧ Families.Records.Layout c sp id name fs ts ∧
      (fs.map (·.name)).Nodup ∧ ∃ depth k, n = k+2 ∧ BodyRecords.RecordScan depth k c fs gs base := by
  have allocated : ∃ name, a.types[id]? = some ⟨name,.struct fs⟩ := by
    rw [getElem!_def] at decl
    cases hit : a.types[id]? with
    | none => rw [hit] at decl; contradiction
    | some item =>
      obtain ⟨name,kind⟩ := item
      rw [hit] at decl
      cases decl
      exact ⟨_,rfl⟩
  obtain ⟨name,row⟩ := allocated
  have after := here.path.afterExit here.selected here.finish.body
  rw [← here.finalState] at after
  have tables := rows.tables.trans (finish.tables.trans after.toTables)
  have kept := (tables.rows id (Array.getElem?_eq_some_iff.mp row).1).trans row
  have visible : c.st.opaqueTys.contains id = false := by
    rw [here.finalState,here.path.noOpaque]; rfl
  have layout : Front.lay c.st Front.layDepth (.def_ id) = some τ := by
    rw [here.finalState,← ty]
    exact (here.finish.layout st Front.layDepth).symm.trans here.layout
  obtain ⟨ts,rfl,mapped⟩ := recordTuple visible kept layout
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨h⟩ := checkedHistory checked
  have published := BodyRecords.checkedPublications h
  rw [← here.finalState] at published
  have shape : Families.Records.Layout c sp id name fs ts :=
    ⟨plain,read,by rw [Cx.lay,layout]; rfl,kept,mapped⟩
  obtain ⟨depth,seen⟩ := trace.composite here.path (by intro lit; cases lit)
  have scan := VisitScan.canonical.mpr seen
  have normal : BodyStmt.scanCx c = BodyRecords.ValueScan.scanCx c := by
    simp [BodyStmt.scanCx,BodyStmt.caller,BodyRecords.ValueScan.scanCx,here.path.unmet]
  rw [normal] at scan
  exact ⟨name,ts,rfl,shape,(published.record kept).names,depth,BodyRecords.structBudget shape scan⟩

/-- A spread selects the field environment only after its own
translation. In the computed branch, read the base once and descend
through the same initializer checks under the fresh temporary. -/
theorem BodyUse.writtenStruct {base fs}
    (here : BodyUse rs (d+2) b (.mk (.struct p args gs base) sp) w raw mid result z n Φ Γ c τ)
    (ty : raw.ty = .def_ id) (read : c.checkTy sp = .ok (.def_ id))
    (plain : c.wantAtRec c.unit sp = none)
    (decl : a.types[id]!.kind = .struct fs)
    (rows : BodyRecords.RowChecks d fs a gs m)
    (finish : BodyRecords.RowFinish d id fs gs m base mid)
    (start : BodyRecords.RowStart d p args b a)
    (trace : ScanTrace rs c) (recording : LayoutRecording rs c)
    (free : BodyRecords.ReflectsLocals b c)
    (go : Descent rs (d+1) Φ Γ c) (under : ∀ x, base = some x → BaseDescent rs (d+1) Φ c) :
    ∃ term, tr n Φ Γ c (.mk (.struct p args gs base) sp) = .ok ⟨τ,term⟩ := by
  obtain ⟨name,ts,rfl,layout,names,depth,k,rfl,pass⟩ :=
    here.writtenLayout ty read plain decl rows finish trace
  have route : BodyRecords.FieldRoute d b p args gs w id base fs a m mid :=
    .record start decl finish
  have current : BodyRecords.FieldValues d depth k Φ Γ c a m fs gs :=
    here.writtenValues plain ty route names (.inl ⟨rfl,rfl⟩)
      go under recording
  cases finish with
  | whole full =>
    obtain ⟨xs,run,types⟩ := here.orderedFields (term := none) pass route rows free
      (.inl ⟨rfl,rfl⟩) layout.types names rfl current
    refine ⟨Tm.tup ts xs types,?_⟩
    rw [tr,plain]
    simp only [layout.ty,Bind.bind,Except.bind,layout.lay,layout.decl,layout.types,run,
      tupOf,dite_eq_left types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
    rfl
  | update check =>
    obtain ⟨term,run⟩ := here.spreadTerm go plain
    by_cases variableBase : ∃ v, term.e = .var v
    · obtain ⟨xs,fields,types⟩ := here.orderedFields (term := some term) pass route rows free
        (.inl ⟨rfl,rfl⟩) layout.types names rfl current
      obtain ⟨v,eq⟩ := variableBase
      refine ⟨Tm.tup ts xs types,?_⟩
      rw [tr,plain]
      simp only [layout.ty,Bind.bind,Except.bind,layout.lay,layout.decl,layout.types,run,eq,
        fields,tupOf,dite_eq_left types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
      rfl
    have nonvar : ∀ v, term.e ≠ .var v := fun v eq => variableBase ⟨v,eq⟩
    obtain ⟨bv,bound⟩ := BodyRecords.freshRead (Φ := Φ) (Γ := Γ) (τ := Front.tupTy ts) (c.temp "base")
    obtain ⟨xs,fields,types⟩ := here.orderedFields (term := some bv) pass route rows free
      (.inr ⟨_,rfl,rfl,rfl⟩) layout.types names rfl
      (here.writtenValues plain ty route names (.inr ⟨_,rfl,rfl,rfl⟩) go under recording)
    refine ⟨Tm.letIn (c.temp "base") term (Tm.tup ts xs types),?_⟩
    rw [tr,plain]
    simp only [layout.ty,Bind.bind,Except.bind,layout.lay,layout.decl,layout.types,run,bound,
      fields,tupOf,dite_eq_left types,pure,Except.pure,Tm.at?,dite_eq_left rfl]
    rfl

/-- The recorded result identifies the owner on both checker routes.
A named variant cannot take a spread. -/
theorem BodyUse.allRows {base}
    (here : BodyUse rs (d+1) b (.mk (.struct p args gs base) sp) w raw mid result z n Φ Γ c τ)
    (history : TypeHistory rs c) (trace : ScanTrace rs c)
    (plain : c.wantAtRec c.unit sp = none)
    (free : BodyRecords.ReflectsLocals b c)
    (go : Descent rs d Φ Γ c) (under : ∀ x, base = some x → BaseDescent rs d Φ c) :
    ∃ term, tr n Φ Γ c (.mk (.struct p args gs base) sp) = .ok ⟨τ,term⟩ := by
  obtain ⟨j,id,rfl,ty,read,construction⟩ := here.braceConstruction history trace
  cases construction with
  | record start decl rows finish =>
    cases ty
    exact here.writtenStruct rfl read plain decl rows finish start trace
      (history.layouts here.selected go.budget) free go under
  | variant start ctor ctors rows complete note =>
    cases ty
    exact here.braceTerm start ctor ctors rows note complete rfl history trace plain free go

/-- All checker-supported brace expressions, including shorthand
under a selected match arm and spreads evaluated into a temporary. -/
theorem BodyUse.checkedRecord {base}
    (here : BodyUse rs (d+1) b (.mk (.struct p args gs base) sp) w raw mid result z n Φ Γ c τ)
    (history : TypeHistory rs c) (trace : ScanTrace rs c)
    (plain : c.wantAtRec c.unit sp = none)
    (go : Descent rs d Φ Γ c) (under : ∀ x, base = some x → BaseDescent rs d Φ c) :
    ∃ term, tr n Φ Γ c (.mk (.struct p args gs base) sp) = .ok ⟨τ,term⟩ :=
  here.allRows history trace plain (here.path.locals here.selected here.scan) go under

end NamedRow

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
