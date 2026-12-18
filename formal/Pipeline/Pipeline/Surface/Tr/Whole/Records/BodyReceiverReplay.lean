import Pipeline.Surface.Tr.Whole.Records.BodyProbeActuals

/-! F0019, #440. A negative action probe and a value method check visit
the same receiver twice. Both visits share a single source occurrence. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open Operand

variable {c : ScanCx} {b a u z : St} {x : Expr} {f : Ident} {args : List Arg}
  {s : Span} {d i : Nat} {v r : V}

/-- Dispatch between the two visits may instantiate a generic method.
Keep its actual effect and the type-index bound on entry to the replay. -/
def Repeated (c : ScanCx) (x : Expr) : Prop :=
  ∃ b u a z d i v r, (Check.exprAt d x none).run b = .ok (v,u) ∧ Arguments.Frame u a ∧
    (Check.exprAt i x none).run a = .ok (r,z) ∧ Index.State (Index.extent a) a ∧
    ((a.inMono || a.synthetic) = true → a.within = some c.key) ∧ Region c b z x true

theorem ProbedValue.receiver (input : ProbedValue c (.mk (.method x f args) s)) :
    Repeated c x := by
  obtain ⟨_,_,_,_,_,_,_,test,body,valid,owner,reg⟩ := input.body
  obtain ⟨_,_,_,first,bridge⟩ := negativeReceiver test
  obtain ⟨_,_,_,second,later,safe⟩ := MethodVisit.check body
  exact ⟨_,_,_,_,_,_,_,_,first,bridge,second,valid,owner,
    MethodVisit.receiverRegion reg later (fun good => safe good)⟩

/-- A conflicting instance write marks this very slot. Ordinary conflicts
fail in the checker and cannot reach the successful second return. -/
def Clash (z : St) (s : Span) : Prop :=
  (z.inMono || z.synthetic) = true ∧ ∃ owner, z.within = some owner ∧
    z.monoClash.contains (owner,z.cur,s.lo,s.hi) = true

set_option maxHeartbeats 1400000 in
private theorem captureAgain {k : Focus} {w}
    (held : State k u) (clean : ¬ Clash z x.sp)
    (body : (Check.exprBodyAt d x w).run a = .ok (r,u))
    (run : (Check.exprInnerAt (d+1) x w).run a = .ok (r,z)) :
    State (k.expect (k.key.value z)) z := by
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at run
  clear body
  repeat' first
    | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
        pure_bind,Check.unit] at run
    | split at run
    | cases run
  all_goals first | exact State.capture held rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl | skip
  all_goals
    have active : (u.inMono || u.synthetic) = true := by grind
    exact False.elim (clean ⟨active,_,by assumption,by simp⟩)

local notation "walk" => BodyLimits.Occurrence.visit

/-- Two checker intervals, one source walk. Protect the first slot
through the rest of its pass. The next pass may start with that slot
already occupied, and records its own post-expectedV value. -/
structure ReplaySlot (b u a z : St) (e y : Expr) (t : St) : Prop where
  later : Pass.During t z
  cost : ∀ n, Cost y.sp (walk n (.expr e)) 1
  protect : ∀ {mode n}, let k := focus mode y.sp
    State k b → b.record = true → Room y.sp (walk n (.expr e)) 1 →
      ∃ old, State (save k old) u ∧ (State (save k old) a → a.record = true →
        State (save k t) z ∧ Recorded k y t)

variable {w w' : Option Check.Ty} {y : Expr} {t : St}

theorem ReplaySlot.atValue (first : ValueRun d b x w u) (second : ValueRun i a x w' z)
    (clean : ¬ Clash z x.sp) : ReplaySlot b u a z x x z := by
  have startVisit : InsideValue b u x x u := by
    obtain ⟨_,run|run⟩ := first
    · exact .here run
    exact .intrinsic run
  refine ⟨.refl _,fun n => costRoot n x,?_⟩
  intro mode n k start active room
  refine ⟨u,(startVisit.protect start active room).1,?_⟩
  intro held record
  obtain ⟨_,second|second⟩ := second
  case inr =>
    obtain ⟨_,body⟩ := BodyExpr.innerRun second
    have before := (insideBody (children (k := save k u) room rfl) held body).1
    have node : State (save k z) z := captureAgain (k := save k u) before clean body second
    exact ⟨node,node,_,_,_,_,record,.inr second⟩
  suffices h : State (save k z) z from ⟨h,h,_,_,_,_,record,.inl second⟩
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr second
  obtain ⟨m,inner,meet,_⟩ := trace.continuation
  have before := (insideBody (children (k := save k u) room rfl) held trace.body).1
  have clear : ¬ Clash m x.sp := by
    rintro ⟨flag,key,within,bad⟩
    obtain ⟨owner,flags⟩ := Prod.mk.inj (PathVisit.expectedOwner meet)
    have post := (Pass.Safe.expectedV _ _ _).progress (b := true) meet
    exact clean ⟨flags.trans flag,key,owner.trans within,by rw [post.cur]; exact post.clashes _ bad⟩
  exact Slots.atExpected (k := k) trace.accepts
    (captureAgain (k := save k u) before clear trace.body inner) meet

theorem ReplaySlot.here (first : (Check.exprAt d x w).run b = .ok (v,u))
    (second : (Check.exprAt i x w').run a = .ok (r,z))
    (clean : ¬ Clash z x.sp) : ReplaySlot b u a z x x z := by
  obtain ⟨_,left⟩ := ValueRun.full first
  obtain ⟨_,right⟩ := ValueRun.full second
  exact .atValue left right clean

theorem ReplaySlot.join (slot : ReplaySlot b u a z x y t) (bridge : Arguments.Frame u a)
    (first : Pass.Progress true b u) : InsideValue b z x y t := by
  refine ⟨slot.later,slot.cost,?_⟩
  intro mode n k start active room
  obtain ⟨_,held,finish⟩ := slot.protect start active room
  exact finish (bridge.safe held) (bridge.progress.record.trans (first.record.trans active))

theorem replay (first : (Check.exprAt d x none).run b = .ok (v,u))
    (bridge : Arguments.Frame u a) (second : (Check.exprAt i x none).run a = .ok (r,z))
    (clean : ¬ Clash z x.sp) : InsideValue b z x x z :=
  (ReplaySlot.here first second clean).join bridge (interval first Index.Good.none).progress

/-- Use the receiver's owner and unit at the instant of the second
write. Later visits need not be in the same unit or callable. -/
theorem Clash.later (bad : Clash z x.sp)
    (unit : z.cur = a.cur) (same : PathVisit.owner z = PathVisit.owner a)
    (home : a.cur = c.unit) (owner : (a.inMono || a.synthetic) = true → a.within = some c.key)
    (later : Pass.During z c.st) :
    c.st.monoClash.contains (c.key,c.unit,x.sp.lo,x.sp.hi) = true := by
  obtain ⟨active,key,hit,mark⟩ := bad
  obtain ⟨within,flags⟩ := Prod.mk.inj same
  have eq := Option.some.inj (hit.symm.trans (within.trans (owner (flags.symm.trans active))))
  rw [eq,unit.trans home] at mark
  exact later.clashes _ mark

theorem Clash.survives (bad : Clash z x.sp)
    (second : (Check.exprAt i x w).run a = .ok (r,z))
    (home : a.cur = c.unit) (owner : (a.inMono || a.synthetic) = true → a.within = some c.key)
    (later : Pass.During z c.st) :
    c.st.monoClash.contains (c.key,c.unit,x.sp.lo,x.sp.hi) = true := by
  exact bad.later (((Pass.step i).exprAt _ _).run (b := true) second).cur
    (PathVisit.exprOwner second) home owner later

/-- The two visits may be separated by siblings on both sides.
Only the second interval supplies the recording used for translation. -/
structure ReplayRegion (c : ScanCx) (b u a z : St) (e : Expr) : Prop where
  registry : BodyStmt.Guard.Registry c.st
  ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = []
  priorValid : Index.State (Index.extent b) b
  valid : Index.State (Index.extent a) a
  home : a.cur = c.unit
  owner : (a.inMono || a.synthetic) = true → a.within = some c.key
  between : Pass.During u a
  sameUnit : b.cur = a.cur
  sameFlag : b.record = a.record
  sameOwner : PathVisit.owner b = PathVisit.owner a
  tables : Pass.During z c.st
  keep : ∀ {y t}, ReplaySlot b u a z e y t → Saved c t y.sp

def TwiceAt (c : ScanCx) (x : Expr) (w w' : Option Check.Ty) : Prop :=
  ∃ b u a z d i v r, (Check.exprAt d x w).run b = .ok (v,u) ∧
    (Check.exprAt i x w').run a = .ok (r,z) ∧ Index.Good (Index.extent b) w ∧
    Index.Good (Index.extent a) w' ∧ ReplayRegion c b u a z x

theorem Repeated.region (twice : Repeated c x) : TwiceAt c x none none := by
  obtain ⟨_,_,_,_,_,_,_,_,first,bridge,second,valid,owner,reg⟩ := twice
  have pre := (interval first Index.Good.none).progress
  have same := PathVisit.inactiveOwner (b := _) (z := _) fun {_} _ h => bridge.safe h
  exact ⟨_,_,_,_,_,_,_,_,first,second,Index.Good.none,Index.Good.none,reg.registry,reg.ready,reg.valid,valid,
    bridge.progress.cur.trans (pre.cur.trans reg.home),
    owner,bridge.progress.during,(bridge.progress.cur.trans pre.cur).symm,
    (bridge.progress.record.trans pre.record).symm,(same.trans (PathVisit.exprOwner first)).symm,
    reg.tables,fun slot => reg.keep (slot.join bridge pre) (by simp)⟩

theorem ReplayRegion.root (reg : ReplayRegion c b u a z x)
    (first : (Check.exprAt d x w).run b = .ok (v,u))
    (second : (Check.exprAt i x w').run a = .ok (r,z)) :
    (Saved c z x.sp ∧ ∃ ty, BodyLimits.typed c x.sp = some ty ∧
      Check.compatible ty r.ty = true ∧ (w' = none → ty = r.ty)) ∨
      c.st.monoClash.contains (c.key,c.unit,x.sp.lo,x.sp.hi) = true := by
  by_cases bad : Clash z x.sp
  · exact .inr (bad.survives second reg.home reg.owner reg.tables)
  have saved := reg.keep (ReplaySlot.here first second bad)
  have record := (((Pass.step i).exprAt _ _).run (b := true) second).record.symm.trans saved.active
  exact .inl ⟨saved,BodyStmt.TypeWrite.agreement second record saved.stable⟩

theorem Repeated.root (twice : Repeated c x) :
    ∃ i a r z, (Check.exprAt i x none).run a = .ok (r,z) ∧ a.cur = c.unit ∧
      Pass.During z c.st ∧ ((Saved c z x.sp ∧ BodyLimits.typed c x.sp = some r.ty) ∨
        c.st.monoClash.contains (c.key,c.unit,x.sp.lo,x.sp.hi) = true) := by
  obtain ⟨_,_,_,_,_,_,_,_,first,second,_,_,reg⟩ := twice.region
  refine ⟨_,_,_,_,second,reg.home,reg.tables,?_⟩
  rcases reg.root first second with ⟨saved,_,hit,_,same⟩ | clash
  · exact .inl ⟨saved,by rw [same rfl] at hit; exact hit⟩
  exact .inr clash

/-- A structural child path by itself does not imply that the site
scan succeeded. In the conflict case the same path supplies the named
limit, without a scanner-success premise. -/
theorem Repeated.onPath {source n}
    (twice : Repeated c x) (path : ChildPath i source (d+1) (.job c n (.value x))) :
    ChildLimit i source c x.sp .siteConflict ∨
      ∃ j a r z, (Check.exprAt j x none).run a = .ok (r,z) ∧ a.cur = c.unit ∧
        Pass.During z c.st ∧ Saved c z x.sp ∧ BodyLimits.typed c x.sp = some r.ty := by
  obtain ⟨_,_,_,_,second,home,later,saved | clash⟩ := twice.root
  · exact .inr ⟨_,_,_,_,second,home,later,saved⟩
  exact .inl ⟨_,_,path,.value (.recorded (.instanceClash clash))⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
