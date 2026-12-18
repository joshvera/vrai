import Pipeline.Surface.Tr.Whole.Records.BodyReceiverReplay

/-! F0019, #440. The two visits to a pair may use different checker
depths. A single source walk separates both siblings on both passes. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open Operand

variable {c : ScanCx} {b m h u a p q z t : St} {e x l r : Expr} {s : Span}
  {d i : Nat} {v y : V} {w w' : Option Check.Ty}
local notation "walk" => BodyLimits.Occurrence.visit

theorem ReplaySlot.wrap (slot : ReplaySlot b h a q e x t) (proper : Proper e x)
    (first : ValueRun d b e w u) (firstBody : (Check.exprBodyAt d e w).run b = .ok (v,h))
    (second : ValueRun i a e w' z) (secondBody : (Check.exprBodyAt i e w').run a = .ok (y,q)) :
    ReplaySlot b u a z e x t := by
  obtain ⟨_,_,body,post⟩ := second.body
  rw [secondBody] at body
  cases body
  refine ⟨slot.later.trans post,slot.cost,?_⟩
  intro mode n k start active room
  obtain ⟨old,held,finish⟩ := slot.protect start active room
  refine ⟨old,first.finish firstBody held (fun _ => proper n room),?_⟩
  intro prior record
  obtain ⟨last,saved⟩ := finish prior record
  exact ⟨second.finish secondBody last (fun _ => proper n room),saved⟩

theorem ReplaySlot.left (pair : Pair l r e) (slot : ReplaySlot b m a p l x t)
    (one : Interval m h r) (two : Interval p q r) : ReplaySlot b h a q e x t ∧ Proper e x := by
  have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
    fun n => Cost.seq (slot.cost n) growsVisit
  obtain ⟨whole,proper⟩ := pair.enclose (x := x) cost
  refine ⟨⟨slot.later.trans two.progress.during,whole,?_⟩,proper⟩
  intro mode n k start active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    rw [pair.walks] at room
    obtain ⟨here,away⟩ := (room.split growsAdd (cost n)).2.split (slot.cost n) growsVisit
    obtain ⟨old,held,finish⟩ := slot.protect start active here
    have free : ∀ z, Good (save k z) r :=
      fun _ => child.expr (d := n) fun _ => away.none growsVisit
    refine ⟨old,one.safe (free old) held,?_⟩
    intro prior record
    obtain ⟨last,saved⟩ := finish prior record
    exact ⟨two.safe (free t) last,saved⟩

theorem ReplaySlot.right (pair : Pair l r e) (slot : ReplaySlot m h p q r x t)
    (one : Interval b m l) (two : Interval a p l) : ReplaySlot b h a q e x t ∧ Proper e x := by
  have cost : ∀ n, Cost x.sp (walk n (.expr l) >>= fun _ => walk n (.expr r)) 1 :=
    fun n => Cost.seq growsVisit (slot.cost n)
  obtain ⟨whole,proper⟩ := pair.enclose (x := x) cost
  refine ⟨⟨slot.later,whole,?_⟩,proper⟩
  intro mode n k start active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    rw [pair.walks] at room
    obtain ⟨away,here⟩ := (room.split growsAdd (cost n)).2.split growsVisit (slot.cost n)
    have pre := one.safe (child.expr (k := k) (d := n) fun _ => away.none growsVisit) start
    obtain ⟨old,held,finish⟩ := slot.protect pre (one.progress.record.trans active) here
    refine ⟨old,held,?_⟩
    intro prior record
    have next := two.safe (child.expr (k := save k old) (d := n) fun _ => away.none growsVisit) prior
    exact finish next (two.progress.record.trans record)

theorem ReplayRegion.split (reg : ReplayRegion c b u a z e) (pair : Pair l r e)
    (first : ValueRun d b e w u) (firstBody : (Check.exprBodyAt d e w).run b = .ok (v,h))
    (second : ValueRun i a e w' z) (secondBody : (Check.exprBodyAt i e w').run a = .ok (y,q))
    (lo : Interval b m l) (hi : Interval m h r) (lo' : Interval a p l) (hi' : Interval p q r)
    (prior : PathVisit.owner m = PathVisit.owner b)
    (owner : PathVisit.owner p = PathVisit.owner a) :
    ReplayRegion c b m a p l ∧ ReplayRegion c m h p q r := by
  obtain ⟨_,_,body,post⟩ := second.body
  rw [secondBody] at body
  cases body
  obtain ⟨_,_,early,finish⟩ := first.body
  rw [firstBody] at early
  cases early
  have bridge := finish.trans reg.between
  have later := post.trans reg.tables
  constructor
  · refine ⟨reg.registry,reg.ready,reg.priorValid,reg.valid,reg.home,reg.owner,
      hi.progress.during.trans bridge,reg.sameUnit,reg.sameFlag,reg.sameOwner,
      hi'.progress.during.trans later,?_⟩
    intro x t site
    obtain ⟨both,proper⟩ := site.left pair hi hi'
    exact reg.keep (both.wrap proper first firstBody second secondBody)
  obtain ⟨within,flags⟩ := Prod.mk.inj owner
  refine ⟨reg.registry,reg.ready,lo.indices reg.priorValid,lo'.indices reg.valid,
    lo'.progress.cur.trans reg.home,
    fun on => within.trans (reg.owner (flags.symm.trans on)),bridge.trans lo'.progress.during,
    lo.progress.cur.trans (reg.sameUnit.trans lo'.progress.cur.symm),
    lo.progress.record.trans (reg.sameFlag.trans lo'.progress.record.symm),
    prior.trans (reg.sameOwner.trans owner.symm),later,?_⟩
  intro x t site
  obtain ⟨both,proper⟩ := site.right pair lo lo'
  exact reg.keep (both.wrap proper first firstBody second secondBody)

theorem checkedBody (run : ValueRun d b e w u) :
    ∃ m raw h, ValueRun (m+1) b e w u ∧
      (Check.exprBodyAt (m+1) e w).run b = .ok (raw,h) ∧ Pass.During h u := by
  obtain ⟨_,_,body,later⟩ := run.body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ => exact ⟨_,_,_,run,body,later⟩

private theorem rangeRun {closed} (run : (Check.exprAt d (.mk (.range l r closed) s) w).run b =
    .ok (v,u)) :
    ∃ n m h lo hi raw, ValueRun (n+1) b (.mk (.range l r closed) s) w u ∧
      (Check.exprBodyAt (n+1) (.mk (.range l r closed) s) w).run b = .ok (raw,h) ∧
      (Check.exprAt n l (some .int)).run b = .ok (lo,m) ∧
      (Check.exprAt n r (some .int)).run m = .ok (hi,h) := by
  obtain ⟨_,full⟩ := ValueRun.full run
  obtain ⟨_,_,_,value,body,_⟩ := checkedBody full
  have check := body
  rw [Check.exprBodyAt.eq_def] at check
  simp only [Expr.k] at check
  obtain ⟨_,_,first,rest⟩ := bindRun check
  obtain ⟨_,_,last,done⟩ := bindRun rest
  cases done
  exact ⟨_,_,_,_,_,_,value,body,first,last⟩

/-- Even when range length skips the range node, both endpoint checks
run twice. The upper endpoint inherits the mode after the second lower. -/
theorem TwiceAt.endpoints {closed} (twice : TwiceAt c (.mk (.range l r closed) s) w w') :
    TwiceAt c l (some .int) (some .int) ∧ TwiceAt c r (some .int) (some .int) := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,_,_,reg⟩ := twice
  obtain ⟨_,_,_,_,_,_,first,body,lo,hi⟩ := rangeRun one
  obtain ⟨_,_,_,_,_,_,second,body',lo',hi'⟩ := rangeRun two
  have good : ∀ a : St, Index.Good (Index.extent a) (some Check.Ty.int) :=
    fun _ => Index.Good.some (Index.Nominal.scalar (by trivial))
  obtain ⟨left,right⟩ := reg.split .range first body second body'
    (interval lo (good _)) (interval hi (good _)) (interval lo' (good _)) (interval hi' (good _))
    (PathVisit.exprOwner lo) (PathVisit.exprOwner lo')
  exact ⟨⟨_,_,_,_,_,_,_,_,lo,lo',good _,good _,left⟩,⟨_,_,_,_,_,_,_,_,hi,hi',good _,good _,right⟩⟩

theorem TwiceAt.onPath {source n} (twice : TwiceAt c x w w')
    (path : ChildPath i source (d+1) (.job c n (.value x))) :
    ChildLimit i source c x.sp .siteConflict ∨
      ∃ j a v z ty, (Check.exprAt j x w').run a = .ok (v,z) ∧ a.cur = c.unit ∧
        Pass.During z c.st ∧ Saved c z x.sp ∧ BodyLimits.typed c x.sp = some ty ∧
        Check.compatible ty v.ty = true ∧ (w' = none → ty = v.ty) := by
  obtain ⟨_,_,_,_,_,_,_,_,first,second,_,_,reg⟩ := twice
  rcases reg.root first second with ⟨saved,_,hit,compatible⟩ | clash
  · exact .inr ⟨_,_,_,_,_,second,reg.home,reg.tables,saved,hit,compatible⟩
  exact .inl ⟨_,_,path,.value (.recorded (.instanceClash clash))⟩

variable {f : Ident} {args : List Arg}

/-- CallTarget alone only constrains a block. Retain the block
constructor when separating a call from its receiver and arguments. -/
inductive BlockTarget (st : St) : Child → Prop where
  | body {a : ScanCx} (target : Requirements.CallTarget st (.job a fuel (.block mode block))) :
      BlockTarget st (.job a fuel (.block mode block))

/-- Range length visits the two endpoints instead of translating the
range as a value. Follow each path with the actual two checks of its target. -/
theorem Remaining.methodPath {n j k child leaf err}
    (pending : Remaining c (.mk (.method x f args) s))
    (plain : BodyLimits.Failure.boundKey c (.mk (.method x f args) s) = none)
    (edge : ChildEdge i (.job c n (.value (.mk (.method x f args) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    i = k+1 ∧ (BlockTarget c.st child ∨
      ∃ y fuel, ChildPath k (.job c fuel (.value y)) j leaf ∧
        (ValueRecording c y ∨ TwiceAt c y none none ∨ TwiceAt c y (some .int) (some .int))) := by
  rcases pending with ⟨_,input⟩ | draw | action
  · obtain ⟨rfl,need⟩ := MethodVisit.edgeOf edge
    refine ⟨rfl,?_⟩
    cases Requirements.methodChildren need with
    | receiver => exact .inr ⟨_,_,path,.inr (.inl input.receiver.region)⟩
    | lower range _ =>
      cases x
      cases range
      obtain ⟨_,tail⟩ := Operand.expected path gap
      exact .inr ⟨_,_,tail,.inr (.inr input.receiver.region.endpoints.1)⟩
    | upper range _ =>
      cases x
      cases range
      obtain ⟨_,tail⟩ := Operand.expected path gap
      exact .inr ⟨_,_,tail,.inr (.inr input.receiver.region.endpoints.2)⟩
    | actual hit =>
      obtain ⟨_,_,_,arg,tail⟩ := hit.value path gap
      exact .inr ⟨_,_,tail,.inl (input.methodArgument arg)⟩
    | body _ target => exact .inl (.body target)
  · exact False.elim (draw rfl)
  exact False.elim (action plain)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
