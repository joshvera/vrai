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
private theorem captureAgain {k : Focus}
    (held : State k u) (clean : ¬ Clash z x.sp)
    (body : (Check.exprBodyAt d x none).run a = .ok (r,u))
    (run : (Check.exprInnerAt (d+1) x none).run a = .ok (r,z)) :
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

theorem replay (first : (Check.exprAt d x none).run b = .ok (v,u))
    (bridge : Arguments.Frame u a) (second : (Check.exprAt i x none).run a = .ok (r,z))
    (clean : ¬ Clash z x.sp) : InsideValue b z x x z := by
  refine ⟨.refl _,fun n => costRoot n x,?_⟩
  intro mode n k start active room
  have held := bridge.safe (snapshot start active room first).atNode
  have record := bridge.progress.record.trans ((interval first Index.Good.none).progress.record.trans active)
  suffices h : State (save k z) z from ⟨h,h,_,_,_,_,record,.inl second⟩
  obtain ⟨_,_,_,rfl,_⟩ := BodyExpr.traceExpr second
  rw [Check.exprAt] at second
  obtain ⟨_,_,inner,last⟩ := bindRun second
  cases last
  obtain ⟨_,body⟩ := BodyExpr.innerRun inner
  have before := (insideBody (children (k := save k u) room rfl) held body).1
  exact captureAgain (k := save k u) before clean body inner

/-- Use the receiver's owner and unit at the instant of the second
write. Later visits need not be in the same unit or callable. -/
theorem Clash.survives (bad : Clash z x.sp)
    (second : (Check.exprAt i x none).run a = .ok (r,z))
    (home : a.cur = c.unit) (owner : (a.inMono || a.synthetic) = true → a.within = some c.key)
    (later : Pass.During z c.st) :
    c.st.monoClash.contains (c.key,c.unit,x.sp.lo,x.sp.hi) = true := by
  obtain ⟨active,key,hit,mark⟩ := bad
  obtain ⟨within,flags⟩ := Prod.mk.inj (PathVisit.exprOwner second)
  have eq := Option.some.inj (hit.symm.trans (within.trans (owner (flags.symm.trans active))))
  rw [eq,(interval second Index.Good.none).progress.cur.trans home] at mark
  exact later.clashes _ mark

theorem Repeated.root (twice : Repeated c x) :
    ∃ i a r z, (Check.exprAt i x none).run a = .ok (r,z) ∧ a.cur = c.unit ∧
      Pass.During z c.st ∧ ((Saved c z x.sp ∧ BodyLimits.typed c x.sp = some r.ty) ∨
        c.st.monoClash.contains (c.key,c.unit,x.sp.lo,x.sp.hi) = true) := by
  obtain ⟨_,_,_,z,_,_,_,_,first,bridge,second,_,owner,reg⟩ := twice
  have home := bridge.progress.cur.trans ((interval first Index.Good.none).progress.cur.trans reg.home)
  refine ⟨_,_,_,_,second,home,reg.tables,?_⟩
  by_cases bad : Clash z x.sp
  · exact .inr (bad.survives second home owner reg.tables)
  have saved := reg.keep (replay first bridge second bad) (by simp)
  have record := (interval second Index.Good.none).progress.record.symm.trans saved.active
  obtain ⟨_,hit,_,same⟩ := BodyStmt.TypeWrite.agreement second record saved.stable
  exact .inl ⟨saved,by rw [same rfl] at hit; exact hit⟩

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

/-- Range length visits the two endpoints instead of translating the
range as a value. Keep the repeated receiver for those paths too. -/
theorem Remaining.methodPath {n j k child leaf err}
    (pending : Remaining c (.mk (.method x f args) s))
    (plain : BodyLimits.Failure.boundKey c (.mk (.method x f args) s) = none)
    (edge : ChildEdge i (.job c n (.value (.mk (.method x f args) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    i = k+1 ∧ (Requirements.CallTarget c.st child ∨
      ∃ y fuel, ChildPath k (.job c fuel (.value y)) j leaf ∧
        (ValueRecording c y ∨ Repeated c x ∧
          (y = x ∨ ∃ lo hi closed, x.k = .range lo hi closed ∧ f.text = "len" ∧
            (y = lo ∨ y = hi)))) := by
  rcases pending with ⟨_,input⟩ | draw | action
  · obtain ⟨rfl,need⟩ := MethodVisit.edgeOf edge
    refine ⟨rfl,?_⟩
    cases Requirements.methodChildren need with
    | receiver => exact .inr ⟨_,_,path,.inr ⟨input.receiver,.inl rfl⟩⟩
    | lower range len =>
      obtain ⟨_,tail⟩ := Operand.expected path gap
      exact .inr ⟨_,_,tail,.inr ⟨input.receiver,.inr ⟨_,_,_,range,len,.inl rfl⟩⟩⟩
    | upper range len =>
      obtain ⟨_,tail⟩ := Operand.expected path gap
      exact .inr ⟨_,_,tail,.inr ⟨input.receiver,.inr ⟨_,_,_,range,len,.inr rfl⟩⟩⟩
    | actual hit =>
      obtain ⟨_,_,_,arg,tail⟩ := hit.value path gap
      exact .inr ⟨_,_,tail,.inl (input.methodArgument arg)⟩
    | body _ target => exact .inl target
  · exact False.elim (draw rfl)
  exact False.elim (action plain)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
