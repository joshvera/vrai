import Pipeline.Surface.Tr.Whole.Records.BodyImplicitLet

/-! F0019, #440. Use the original replay slice for the type slot and
its checker interval. The companion name proof tracks the path span,
which need not equal the type span of any expression. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open StatementSlot
open Operand (Single Pair)
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z h t : St} {e x y l r : Expr} {sp s : Span} {kind : ExprKind}
  {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}

/-- A child visit in an enclosing expression body. Both proofs refer
to the same two endpoints, also when inference visits the right side first. -/
structure NameSlice (b z : St) (e : Expr) (a u : St) (x : Expr) : Prop where
  types : Slice b z e a u x
  names : ∀ {pos}, Vacant x pos a u → Vacant e pos b z

theorem NameSlice.trans (outer : NameSlice b z e a u x) (inner : NameSlice a u x h t y) :
    NameSlice b z e h t y :=
  ⟨outer.types.trans inner.types,fun site => outer.names (inner.names site)⟩

theorem NameSlice.finish (part : NameSlice b h e a u x) (run : ValueRun d b e w z)
    (body : (Check.exprBodyAt d e w).run b = .ok (v,h)) : NameSlice b z e a u x := by
  refine ⟨part.types.finish run body,?_⟩
  intro pos hole
  have site := part.names hole
  exact ⟨site.cost,fun eq room start => finishName run body (site.keep eq room start)⟩

/-- The type slot may be below the chosen operand. The old slice
already protects it on both sides of that operand. -/
theorem NameSlice.inside (part : NameSlice b z e a u x) (site : InsideValue a u x y t) :
    InsideValue b z e y t := by
  obtain ⟨whole,_,lift⟩ := part.types.lift (y := y) site.cost
  refine ⟨site.later.trans part.types.post,whole,?_⟩
  intro mode n k start active room
  obtain ⟨⟨j,paid⟩,safe⟩ := lift n room
  obtain ⟨held,saved⟩ := site.protect ((safe (k := k) rfl).1 start)
    (part.types.pre.record.trans active) paid
  exact ⟨(safe (k := save k t) rfl).2 held,saved⟩

def NamePiece (b z : St) (e x : Expr) : Prop :=
  ∃ a u d w, NameSlice b z e a u x ∧ Index.Good (Index.extent a) w ∧ ValueRun d a x w u

def ChildVisit (e x : Expr) : Prop :=
  ∀ {d b v w z}, Index.State (Index.extent b) b → Index.Good (Index.extent b) w →
    (Check.exprBodyAt (d+1) e w).run b = .ok (v,z) → NamePiece b z e x

theorem ChildVisit.piece (check : ChildVisit e x) : CheckedPiece e x := by
  intro d b v w z valid good body
  obtain ⟨_,_,_,_,part,want,run⟩ := check valid good body
  exact ⟨_,_,_,_,part.types,want,run⟩

theorem ChildVisit.value (check : ChildVisit e x) (run : ValueRun d b e w z)
    (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w) :
    NamePiece b z e x := by
  obtain ⟨_,_,body,_⟩ := run.body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ =>
    obtain ⟨_,_,_,_,part,dest,hit⟩ := check valid good body
    exact ⟨_,_,_,_,part.finish run body,dest,hit⟩

theorem ChildVisit.trans (outer : ChildVisit e x) (inner : ChildVisit x y) : ChildVisit e y := by
  intro _ _ _ _ _ valid good body
  obtain ⟨_,_,_,_,part,dest,hit⟩ := outer valid good body
  obtain ⟨_,_,_,_,nested,expected,checked⟩ := inner.value hit part.types.valid dest
  exact ⟨_,_,_,_,part.trans nested,expected,checked⟩

theorem Framed.child (parent : Framed c e) (check : ChildVisit e x) : Framed c x := by
  obtain ⟨_,_,_,_,run,valid,good,home,post,keep,frame⟩ := parent.visit
  obtain ⟨_,_,_,_,part,dest,hit⟩ := check.value run valid good
  exact ⟨_,_,_,_,hit,part.types.valid,dest,part.types.pre.cur.trans home,
    part.types.post.trans post,fun site => keep (part.inside site),
    fun site => frame (part.names site)⟩

theorem ChildVisit.single (form : Single kind x)
    (scan : ∀ n, kind ≠ .unary .neg (.mk (.int n) x.sp)) :
    ChildVisit (.mk kind sp) x := by
  intro d b v w z valid _ body
  obtain ⟨_,operand⟩ := form.visit scan body
  obtain ⟨_,run⟩ := ValueRun.full operand
  refine ⟨_,_,_,_,⟨⟨.refl _,.refl _,rfl,valid,?_⟩,?_⟩,Index.Good.none,run⟩
  · intro y cost
    obtain ⟨whole,child,proper⟩ := form.enclose (sp := sp) (y := y) cost
    exact ⟨whole,proper,fun n room => ⟨⟨_,child n room⟩,fun _ => ⟨id,id⟩⟩⟩
  intro pos site
  have walks (m : Nat) : walk (m+1) (.expr (.mk kind sp)) =
      (do BodyLimits.Occurrence.add .expression sp; walk m (.expr x)) := by
    cases form <;> rw [BodyLimits.Occurrence.visit] <;> rfl
  constructor
  · intro m
    cases m with
    | zero => intro _ _ bad; contradiction
    | succ m => rw [walks]; exact ByRole.Cost.seq ByRole.growsAdd (site.cost m)
  intro k n eq room h
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    rw [walks] at room
    exact site.keep eq (room.split ByRole.growsAdd (site.cost n)).2 h

/-- Unlike a general expression frame, this one must preserve a name
only when its source is disjoint from the selected occurrence. -/
structure Sibling (b z : St) (x : Expr) : Prop where
  typed : Operand.Interval b z x
  safe : ∀ {k : FocusAt true}, Good k x → State k b → State k z

theorem Sibling.full (run : (Check.exprAt d x w).run b = .ok (v,z))
    (good : Index.Good (Index.extent b) w) : Sibling b z x :=
  ⟨Operand.interval run good,fun ok h => ((Slots.step d).exprAt _ _ ok h run).1⟩

theorem Sibling.inner (run : (Check.exprInnerAt d x w).run b = .ok (v,z))
    (good : Index.Good (Index.extent b) w) : Sibling b z x :=
  ⟨Operand.intrinsicInterval run good,fun ok h => ((Slots.step d).exprInnerAt _ _ ok h run).1⟩

theorem Sibling.chain (pair : Pair l r e) (one : Sibling b a l) (two : Sibling a z r) :
    Sibling b z e := by
  refine ⟨pair.chain one.typed two.typed,?_⟩
  intro k good start
  have kids : Good k l ∧ Good k r := by cases pair <;> exact good.decompose.2
  exact two.safe kids.2 (one.safe kids.1 start)

/-- The order of source charges stays fixed when the checker uses the
right operand to infer the left. -/
private def Side (e x y : Expr) :=
  ∀ pos, (∀ n, ByRole.Cost pos (walk n (.expr x)) 1 .resolution) →
    (∀ n, ByRole.Cost pos (walk n (.expr e)) 1 .resolution) ∧
      ∀ {k : FocusAt true} {n}, k.key.span = pos →
        ByRole.Room pos (walk n (.expr e)) 1 .resolution →
          (∃ m, ByRole.Room pos (walk m (.expr x)) 1 .resolution) ∧ Good k y

private theorem sides (pair : Pair l r e) : Side e l r ∧ Side e r l := by
  constructor
  · intro pos cost
    have both := fun m => ByRole.Cost.seq (cost m)
      (ByRole.growsVisit (node := .expr r) (d := m))
    constructor
    · intro m
      cases m with
      | zero => intro _ _ bad; contradiction
      | succ m => rw [pair.walks]; exact ByRole.Cost.seq ByRole.growsAdd (both m)
    intro k n eq room
    cases n with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ n =>
      rw [pair.walks] at room
      obtain ⟨paid,apart⟩ := (room.split ByRole.growsAdd (both n)).2.split (cost n) ByRole.growsVisit
      rw [← eq] at apart
      exact ⟨⟨n,paid⟩,child.expr fun _ => apart.none ByRole.growsVisit⟩
  intro pos cost
  have both := fun m => ByRole.Cost.seq (ByRole.growsVisit (node := .expr l) (d := m)) (cost m)
  constructor
  · intro m
    cases m with
    | zero => intro _ _ bad; contradiction
    | succ m => rw [pair.walks]; exact ByRole.Cost.seq ByRole.growsAdd (both m)
  intro k n eq room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    rw [pair.walks] at room
    obtain ⟨apart,paid⟩ := (room.split ByRole.growsAdd (both n)).2.split ByRole.growsVisit (cost n)
    rw [← eq] at apart
    exact ⟨⟨n,paid⟩,child.expr fun _ => apart.none ByRole.growsVisit⟩

private theorem ordered (parts : Side e l r ∧ Side e r l)
    (visits : Slice b z e b a l ∧ Slice b z e a z r)
    (first : Sibling b a l) (last : Sibling a z r) :
    NameSlice b z e b a l ∧ NameSlice b z e a z r := by
  refine ⟨⟨visits.1,?_⟩,⟨visits.2,?_⟩⟩
  · intro pos site
    obtain ⟨cost,keep⟩ := parts.1 pos site.cost
    refine ⟨cost,?_⟩
    intro k n eq room start
    obtain ⟨⟨_,paid⟩,away⟩ := keep eq room
    exact last.safe away (site.keep eq paid start)
  intro pos site
  obtain ⟨cost,keep⟩ := parts.2 pos site.cost
  refine ⟨cost,?_⟩
  intro k n eq room start
  obtain ⟨⟨_,paid⟩,away⟩ := keep eq room
  exact site.keep eq paid (first.safe away start)

theorem NameSlice.pair (pair : Pair l r e) (valid : Index.State (Index.extent b) b)
    (first : Sibling b a l) (last : Sibling a z r) :
    NameSlice b z e b a l ∧ NameSlice b z e a z r :=
  ordered (sides pair) (Slice.sibling pair valid first.typed last.typed) first last

theorem NameSlice.reverse (pair : Pair l r e) (valid : Index.State (Index.extent b) b)
    (first : Sibling b a r) (last : Sibling a z l) :
    NameSlice b z e a z l ∧ NameSlice b z e b a r :=
  (ordered (sides pair).symm (Slice.reverse pair valid first.typed last.typed).symm first last).symm

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
