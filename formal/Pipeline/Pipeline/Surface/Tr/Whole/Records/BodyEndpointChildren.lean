import Pipeline.Surface.Tr.Whole.Records.BodyEndpointTrail

/-! F0019, #440. Carry a computed endpoint's recording down to an
operand. The checker may use a fresh expectation on each operand.
Preserve its intrinsic observation across both the local expectedV
write and the rest of the enclosing check. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyHistory.Index (extent TypeTrail)
open BodyLimits (ScanCx site typed)

variable {c : ScanCx} {d : Nat} {b a z : St} {x : Expr} {w : Option Check.Ty} {v : V}

/-- The entry is specific to the operand. The last interval starts
at its exit and ends in the completed recording state. -/
structure EndpointRegion (c : ScanCx) (b z : St) : Prop where
  valid : Index.State (extent b) b
  active : b.record = true
  home : b.cur = c.unit
  owner : (b.inMono || b.synthetic) = true → b.within = some c.key
  ordinary : (b.inMono || b.synthetic) = false → c.key = ""
  later : TypeTrail z c.st

theorem EndpointRun.region {key} (run : EndpointRun c key x d b z v) :
    EndpointRegion c b z := by
  refine ⟨run.valid,run.active,run.unit,?_,?_,run.slots,run.types⟩
  · intro on
    have same := Prod.mk.inj (PathVisit.exprOwner run.checked)
    exact same.1.symm.trans (run.owned (same.2.trans on))
  intro off
  rw [run.entryOwner,off]
  rfl

namespace EndpointRegion

theorem before (r : EndpointRegion c b z) (suffix : TypeTrail a z) :
    EndpointRegion c b a := {r with later := suffix.trans r.later}

theorem after (r : EndpointRegion c b z) (pre : Pass.Progress true b a)
    (same : PathVisit.owner a = PathVisit.owner b) (valid : Index.State (extent a) a) :
    EndpointRegion c a z := by
  obtain ⟨owner,mode⟩ := Prod.mk.inj same
  exact ⟨valid,pre.record.trans r.active,pre.cur.trans r.home,
    fun on => owner.trans (r.owner (mode.symm.trans on)),
    fun off => r.ordinary (mode.symm.trans off),r.later⟩

theorem body (r : EndpointRegion c b z) (run : ValueRun d b x w z)
    (raw : (Check.exprBodyAt d x w).run b = .ok (v,a)) : EndpointRegion c b a :=
  r.before (run.typeTrail raw)

/-- Isolate the intrinsic write even when the enclosing checker
proceeds to an expected-value conversion. -/
theorem intrinsic (r : EndpointRegion c b z) (run : ValueRun d b x w z) :
    ∃ raw a m, (Check.exprBodyAt d x w).run b = .ok (raw,a) ∧
      (Check.exprInnerAt (d+1) x w).run b = .ok (raw,m) ∧ EndpointRegion c b m := by
  obtain ⟨_,full | inner⟩ := run
  · rw [Check.exprAt] at full
    obtain ⟨_,_,inner,meet⟩ := bindRun full
    obtain ⟨_,body⟩ := BodyExpr.innerRun inner
    exact ⟨_,_,_,body,inner,r.before (.expected meet)⟩
  obtain ⟨_,body⟩ := BodyExpr.innerRun inner
  exact ⟨_,_,_,body,inner,r⟩

theorem occupied (r : EndpointRegion c b z)
    (inner : (Check.exprInnerAt (d+1) x w).run b = .ok (v,z)) :
    Index.occupied c.st (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,x.sp.lo,x.sp.hi) := by
  have visit : ValueRun d b x w z := ⟨_,.inr inner⟩
  obtain ⟨pre,same⟩ := visit.progressOwner
  have hit := BodyExpr.innerActive inner (pre.record.trans r.active)
  rw [← r.home,← pre.cur]
  apply r.later.occupied
  split at hit
  · rename_i on
    rw [ite_eq_left on]
    have flags := Prod.mk.inj same
    exact hit _ (flags.1.trans (r.owner (flags.2.symm.trans on)))
  · rename_i off
    rw [ite_eq_right off]
    exact hit

theorem checkedValue (r : EndpointRegion c b z) (run : ValueRun d b x w z) :
    CheckedValue c x := by
  obtain ⟨_,_,_,body,inner,atInner⟩ := r.intrinsic run
  refine ⟨⟨_,_,_,_,_,body⟩,?_⟩
  have h := atInner.occupied inner
  unfold typed Cx.tyAtRec
  cases slot : c.st.monoTy.get? (c.key,c.unit,x.sp.lo,x.sp.hi) with
  | some ty => exact ⟨ty,rfl⟩
  | none =>
    split at h
    · exact False.elim (h slot)
    exact Option.ne_none_iff_exists'.mp h

theorem agreement {g model} (r : EndpointRegion c b z) (run : ValueRun d b x w z)
    (hc : Check.checkModel g model true = .ok c.st) (ok : site c.toCx x.sp = .ok ())
    (raw : (Check.exprBodyAt d x w).run b = .ok (v,a)) :
    Index.Agrees v.ty (typed c.toCx x.sp) := by
  obtain ⟨_,_,m,body,inner,atInner⟩ := r.intrinsic run
  rw [raw] at body
  cases body
  have visit : ValueRun d b x w m := ⟨_,.inr inner⟩
  obtain ⟨pre,same⟩ := visit.progressOwner
  obtain ⟨owner,mode⟩ := Prod.mk.inj same
  refine EndpointRun.readSlot (z := m) (e := x) (v := v) (atInner.occupied inner) ?_ ok ?_
  · exact EndpointRun.physicalAt (e := x) (v := v) atInner.later.types
      (pre.cur.trans r.home) (fun on => owner.trans (r.owner (mode.symm.trans on)))
      (BodyStmt.TypeWrite.inner raw inner _ (pre.record.trans r.active))
  intro off
  obtain ⟨hist⟩ := checkedHistory hc
  rw [r.ordinary (mode.symm.trans off)]
  exact (Slots.emptyKey hist c.unit x.sp).1

end EndpointRegion

/-- A recursive value visit keeps the actual expectation, which need not
be the endpoint's outer Int expectation. -/
def EndpointValue (c : ScanCx) (x : Expr) : Prop :=
  ∃ d b w z, ValueRun d b x w z ∧ Index.Good (extent b) w ∧ EndpointRegion c b z

theorem EndpointRegion.full (r : EndpointRegion c b z)
    (run : (Check.exprAt d x w).run b = .ok (v,z))
    (good : Index.Good (extent b) w) : EndpointValue c x := by
  obtain ⟨_,visit⟩ := ValueRun.full run
  exact ⟨_,_,_,_,visit,good,r⟩

theorem EndpointRun.value {key} (run : EndpointRun c key x d b z v) : EndpointValue c x :=
  run.region.full run.checked (Index.Good.some (Index.Nominal.scalar trivial))

namespace EndpointValue

theorem checked (seen : EndpointValue c x) : CheckedValue c x := by
  obtain ⟨_,_,_,_,run,_,r⟩ := seen
  exact r.checkedValue run

theorem body (seen : EndpointValue c x) :
    ∃ i b w raw a, (Check.exprBodyAt (i+1) x w).run b = .ok (raw,a) ∧
      Index.Good (extent b) w ∧ EndpointRegion c b a := by
  obtain ⟨_,_,_,_,run,good,r⟩ := seen
  obtain ⟨_,_,_,visit,raw,_⟩ := StatementSlot.checkedBody run
  exact ⟨_,_,_,_,_,raw,good,r.body visit raw⟩

/-- A projection or unary node uses its actual operand visit. A
negated literal is folded by the scanner and has no such edge. -/
theorem single {kind s i n j leaf err}
    (seen : EndpointValue c (.mk kind s)) (form : Operand.Single kind x)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k fuel, k < i ∧ EndpointValue c x ∧ ChildPath k (.job c fuel (.value x)) j leaf := by
  obtain ⟨scan,_,_,rfl,tail⟩ := form.child path gap
  obtain ⟨_,_,_,_,_,raw,_,region⟩ := seen.body
  obtain ⟨_,run⟩ := form.visit scan raw
  exact ⟨_,_,Nat.lt_succ_self _,region.full run Index.Good.none,tail⟩

/-- The key is checked after the collection. Its expected type comes
from that collection's checked domain and can differ from Int. -/
theorem indexKey {base s} (seen : EndpointValue c (.mk (.index base x) s)) :
    EndpointValue c x := by
  obtain ⟨_,_,_,_,_,body,_,region⟩ := seen.body
  obtain ⟨_,_,_,_,first,domain,last⟩ := BodyExpr.indexRun body
  have pre := Operand.interval first Index.Good.none
  exact (region.after pre.progress (PathVisit.exprOwner first) (pre.indices region.valid)).full
    last (Operand.indexExpected region.valid first domain)

end EndpointValue
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
