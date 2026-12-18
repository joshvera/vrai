import Pipeline.Surface.Tr.Whole.Records.BodyReplayPath

/-! F0019, #440. Follow repeated projections, unary operations and indices. Each key
is checked against the type inferred for its own collection visit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open Operand

variable {c : ScanCx} {b u a z h q t : St} {x y r : Expr} {s : Span} {f : Ident}
  {w w' : Option Check.Ty} {i j n : Nat} {leaf : Child} {err : BodyLimits.Problem}

variable {kind : ExprKind}

/-- The two parent visits may use different expected types. Projection
and unary operands are inferred without an expectation on both passes. -/
theorem TwiceAt.single (twice : TwiceAt c (.mk kind s) w w') (form : Single kind x)
    (scan : ∀ a, kind ≠ .unary .neg (.mk (.int a) x.sp)) : TwiceAt c x none none := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,_,_,reg⟩ := twice
  obtain ⟨_,_,_,first,body,post⟩ := checkedBody one
  obtain ⟨_,_,_,second,body',post'⟩ := checkedBody two
  obtain ⟨_,left⟩ := form.visit scan body
  obtain ⟨_,right⟩ := form.visit scan body'
  refine ⟨_,_,_,_,_,_,_,_,left,right,Index.Good.none,Index.Good.none,reg.registry,reg.ready,reg.priorValid,reg.valid,
    reg.home,reg.owner,post.trans reg.between,reg.sameUnit,reg.sameFlag,reg.sameOwner,
    post'.trans reg.tables,?_⟩
  intro y t slot
  obtain ⟨cost,child,proper⟩ := form.enclose (sp := s) (y := y) slot.cost
  apply reg.keep
  refine ReplaySlot.wrap ⟨slot.later,cost,?_⟩ proper first body second body'
  intro mode m k start active room
  exact slot.protect start active (child m room)

theorem TwiceAt.singlePath (twice : TwiceAt c (.mk kind s) w w') (form : Single kind x)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf) (gap : Frontier err j leaf) :
    TwiceAt c x none none ∧ ∃ k fuel, i = k+1 ∧ ChildPath k (.job c fuel (.value x)) j leaf := by
  obtain ⟨scan,rest⟩ := form.child path gap
  exact ⟨twice.single form scan,rest⟩

theorem TwiceAt.index (twice : TwiceAt c (.mk (.index x r) s) w w') :
    TwiceAt c x none none ∧ ∃ k k', TwiceAt c r (some k) (some k') := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,_,_,reg⟩ := twice
  obtain ⟨_,_,_,first,body,_⟩ := checkedBody one
  obtain ⟨_,_,_,second,body',_⟩ := checkedBody two
  obtain ⟨_,_,_,_,base,dom,key⟩ := BodyExpr.indexRun body
  obtain ⟨_,_,_,_,base',dom',key'⟩ := BodyExpr.indexRun body'
  obtain ⟨left,right⟩ := reg.split .index first body second body'
    (interval base Index.Good.none) (interval key (indexExpected reg.priorValid base dom))
    (interval base' Index.Good.none) (interval key' (indexExpected reg.valid base' dom'))
    (PathVisit.exprOwner base) (PathVisit.exprOwner base')
  exact ⟨⟨_,_,_,_,_,_,_,_,base,base',Index.Good.none,Index.Good.none,left⟩,_,_,_,_,_,_,_,_,_,_,key,key',
    indexExpected reg.priorValid base dom,indexExpected reg.valid base' dom',right⟩

theorem TwiceAt.indexPath (twice : TwiceAt c (.mk (.index x r) s) w w')
    (path : ChildPath i (.job c n (.value (.mk (.index x r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k, i = k+1 ∧ ((TwiceAt c x none none ∧ ∃ m, ChildPath k (.job c m (.value x)) j leaf) ∨
      (∃ t t' m, TwiceAt c r (some t) (some t') ∧ ChildPath k (.job c m (.value r)) j leaf)) := by
  obtain ⟨k,rfl,steps⟩ := Operand.twoStep (by constructor) ⟨_,_,rfl⟩ path gap
  obtain ⟨base,_,_,key⟩ := twice.index
  rcases steps with left | ⟨_,tail⟩
  · exact ⟨_,rfl,.inl ⟨base,left⟩⟩
  exact ⟨_,rfl,.inr ⟨_,_,_,key,tail⟩⟩

/-- A derived field may record its callable after the receiver visit.
Protect the receiver across this suffix in both passes. -/
theorem ReplaySlot.field (slot : ReplaySlot b u a z x y t)
    (early : ∀ {k : Focus}, State k u → State k h)
    (later : ∀ {k : Focus}, State k z → State k q) (post : Pass.During z q) :
    ReplaySlot b h a q (.mk (.field x f) s) y t ∧ Proper (.mk (.field x f) s) y := by
  refine ⟨⟨slot.later.trans post,?_,?_⟩,?_⟩
  · intro m
    cases m with
    | zero => intro _ _ bad; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit]
      exact Cost.seq growsAdd (Cost.seq (slot.cost m) growsAdd)
  · intro mode m k start active room
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit] at room
      have both := (room.split growsAdd (Cost.seq (slot.cost m) growsAdd)).2
      obtain ⟨old,held,finish⟩ := slot.protect start active (both.split (slot.cost m) growsAdd).1
      refine ⟨old,early held,?_⟩
      intro prior record
      obtain ⟨last,saved⟩ := finish prior record
      exact ⟨later last,saved⟩
  · intro m room eq
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit] at room
      obtain ⟨before,_,hit,apart⟩ :=
        (room.split growsAdd (Cost.seq (slot.cost m) growsAdd)).1.none growsAdd
      cases hit
      change s = y.sp at eq
      rw [eq] at apart
      change (pin y.sp :: before).count (pin y.sp) = _ at apart
      simp at apart

theorem TwiceAt.field (twice : TwiceAt c (.mk (.field x f) s) w w') :
    TwiceAt c x none none := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,_,_,reg⟩ := twice
  obtain ⟨_,_,_,first,body,post⟩ := checkedBody one
  obtain ⟨_,_,_,second,body',post'⟩ := checkedBody two
  obtain ⟨_,_,recv,after,safe⟩ := FieldVisit.check body
  obtain ⟨_,_,recv',after',safe'⟩ := FieldVisit.check body'
  refine ⟨_,_,_,_,_,_,_,_,recv,recv',Index.Good.none,Index.Good.none,reg.registry,reg.ready,reg.priorValid,reg.valid,
    reg.home,reg.owner,after.trans (post.trans reg.between),reg.sameUnit,reg.sameFlag,
    reg.sameOwner,after'.trans (post'.trans reg.tables),?_⟩
  intro y t slot
  obtain ⟨both,proper⟩ := slot.field (f := f) (s := s) safe safe' after'
  exact reg.keep (both.wrap proper first body second body')

theorem TwiceAt.fieldPath {k child} (twice : TwiceAt c (.mk (.field x f) s) w w')
    (edge : ChildEdge i (.job c n (.value (.mk (.field x f) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    i = k+1 ∧ (Requirements.CallTarget c.st child ∨
      (TwiceAt c x none none ∧ ∃ m, ChildPath k (.job c m (.value x)) j leaf)) := by
  obtain ⟨rfl,step⟩ := FieldVisit.edgeOf edge
  refine ⟨rfl,?_⟩
  cases step with
  | direct => exact .inr ⟨twice.field,Operand.expected path gap⟩
  | receiver => exact .inr ⟨twice.field,_,path⟩
  | body _ target => exact .inl target

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
