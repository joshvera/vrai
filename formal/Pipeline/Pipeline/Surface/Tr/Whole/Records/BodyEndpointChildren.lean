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

variable {cut : Check.St} {c : ScanCx} {d : Nat} {b a z : St} {x : Expr} {w : Option Check.Ty} {v : V}

/-- The entry is specific to the operand. The last interval starts
at its exit and ends in the completed recording state. Signatures
are carried to the chosen enclosing exit, which can precede the
last declaration. Keep that exit fixed across nested children. -/
structure EndpointRegion (c : ScanCx) (cut : Check.St) (b z : St) : Prop where
  valid : Index.State (extent b) b
  active : b.record = true
  home : b.cur = c.unit
  owner : (b.inMono || b.synthetic) = true → b.within = some c.key
  ordinary : (b.inMono || b.synthetic) = false → c.key = ""
  constants : Index.KeepsConstants b.consts c.st.consts
  later : TypeTrail z c.st
  calls : Pass.CallFrame z cut
  input : BodyHistory.Stable b c.st
  published : Pass.Published b.ctors c.st.ctors
  /-- The original endpoint exit can precede further declarations.
  Nested argument visits can allocate rows before reaching that exit. -/
  exit : ∃ key root depth start last result,
    EndpointRun c key root depth start last result ∧ Pass.Tables z last

theorem EndpointRun.region {key} (run : EndpointRun c key x d b z v)
    (later : Pass.CallFrame z cut) :
    EndpointRegion c cut b z := by
  refine ⟨run.valid,run.active,run.unit,?_,?_,run.constants,⟨run.slots,run.types,run.resolutions⟩,later,run.input,?_,⟨_,_,_,_,_,_,run,.refl _⟩⟩
  · intro on
    have same := Prod.mk.inj (PathVisit.exprOwner run.checked)
    exact same.1.symm.trans (run.owned (same.2.trans on))
  · intro off
    rw [run.entryOwner,off]
    rfl
  rw [← (run.progress.tables rfl).globals]
  exact run.published

namespace EndpointRegion

theorem before (r : EndpointRegion c cut b z) (suffix : TypeTrail a z)
    (step : Pass.During a z) : EndpointRegion c cut b a := by
  obtain ⟨_,_,_,_,_,_,run,rows⟩ := r.exit
  exact {r with later := suffix.trans r.later, calls := step.calls.trans r.calls,
                exit := ⟨_,_,_,_,_,_,run,step.toTables.trans rows⟩}

theorem after (r : EndpointRegion c cut b z) (pre : Pass.Progress true b a)
    (same : PathVisit.owner a = PathVisit.owner b) (valid : Index.State (extent a) a) :
    EndpointRegion c cut a z := by
  obtain ⟨owner,mode⟩ := Prod.mk.inj same
  exact ⟨valid,pre.record.trans r.active,pre.cur.trans r.home,
    fun on => owner.trans (r.owner (mode.symm.trans on)),
    fun off => r.ordinary (mode.symm.trans off),by rw [pre.constants]; exact r.constants,r.later,r.calls,
    Eq.trans r.input (Eq.symm pre.input),by rw [(pre.tables rfl).globals]; exact r.published,r.exit⟩

theorem body (r : EndpointRegion c cut b z) (run : ValueRun d b x w z)
    (raw : (Check.exprBodyAt d x w).run b = .ok (v,a)) : EndpointRegion c cut b a :=
  r.before (run.typeTrail raw) (run.afterBody raw).1.during

/-- Isolate the intrinsic write even when the enclosing checker
proceeds to an expected-value conversion. -/
theorem intrinsic (r : EndpointRegion c cut b z) (run : ValueRun d b x w z) :
    ∃ raw a m, (Check.exprBodyAt d x w).run b = .ok (raw,a) ∧
      (Check.exprInnerAt (d+1) x w).run b = .ok (raw,m) ∧ EndpointRegion c cut b m := by
  obtain ⟨_,full | inner⟩ := run
  · rw [Check.exprAt] at full
    obtain ⟨_,_,inner,meet⟩ := bindRun full
    obtain ⟨_,body⟩ := BodyExpr.innerRun inner
    exact ⟨_,_,_,body,inner,r.before (.expected meet)
      ((Pass.Safe.expectedV _ _ _).progress meet).during⟩
  obtain ⟨_,body⟩ := BodyExpr.innerRun inner
  exact ⟨_,_,_,body,inner,r⟩

theorem occupied (r : EndpointRegion c cut b z)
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

theorem checkedValue (r : EndpointRegion c cut b z) (run : ValueRun d b x w z) :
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

theorem agreement {g model} (r : EndpointRegion c cut b z) (run : ValueRun d b x w z)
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
def EndpointValue (c : ScanCx) (cut : Check.St) (x : Expr) : Prop :=
  ∃ d b w z, ValueRun d b x w z ∧ Index.Good (extent b) w ∧ EndpointRegion c cut b z

theorem EndpointRegion.full (r : EndpointRegion c cut b z)
    (run : (Check.exprAt d x w).run b = .ok (v,z))
    (good : Index.Good (extent b) w) : EndpointValue c cut x := by
  obtain ⟨_,visit⟩ := ValueRun.full run
  exact ⟨_,_,_,_,visit,good,r⟩

theorem EndpointRun.valueThrough {key} (run : EndpointRun c key x d b z v)
    (later : Pass.CallFrame z cut) : EndpointValue c cut x :=
  (run.region later).full run.checked (Index.Good.some (Index.Nominal.scalar trivial))

/-- Selection discharges the registration condition for this same
indexed expression visit, including nested children of the endpoint. -/
theorem EndpointRun.selectedValue {key rs} (run : EndpointRun c key x d b z v)
    (selected : BodyLimits.roots c.st = .ok rs) : EndpointValue c c.st x :=
  run.valueThrough (run.calls selected)

theorem EndpointRun.value {key} (run : EndpointRun c key x d b z v) : EndpointValue c z x :=
  run.valueThrough (.same rfl rfl)

/-- Successful visits preserve earlier recordings, whether they stop
after inference or continue to the expected type. -/
theorem ValueRun.growth (run : ValueRun d b x w z)
    (valid : Index.State (extent b) b) (good : Index.Good (extent b) w) :
    extent b ≤ extent z ∧ Index.State (extent z) z := by
  obtain ⟨_,run | run⟩ := run
  · obtain ⟨le,ok,_⟩ := (Index.step _).exprAt _ _ good (Index.Extent.refl _) valid run
    exact ⟨le,ok⟩
  obtain ⟨le,ok,_⟩ := (Index.step _).exprInnerAt _ _ good (Index.Extent.refl _) valid run
  exact ⟨le,ok⟩

variable {y : Expr} {i : Nat} {t : Option Check.Ty}

/-- The first child needs the second's type trail. The second child
needs the first's frame and owner preservation. -/
theorem EndpointRegion.siblings (region : EndpointRegion c cut b z)
    (first : ValueRun d b x w a) (last : ValueRun i a y t z)
    (left : Index.Good (extent b) w) (right : Index.Good (extent a) t) :
    EndpointValue c cut x ∧ EndpointValue c cut y := by
  have mid := (first.growth region.valid left).2
  have rest := Index.Extent.trail (last.growth mid right).1
  obtain ⟨pre,mode⟩ := first.progressOwner
  exact ⟨⟨_,_,_,_,first,left,region.before rest last.progressOwner.1.during⟩,
    ⟨_,_,_,_,last,right,region.after pre mode mid⟩⟩

theorem EndpointRegion.pair {u : V} (region : EndpointRegion c cut b z)
    (first : (Check.exprAt d x w).run b = .ok (v,a))
    (last : (Check.exprAt i y t).run a = .ok (u,z))
    (left : Index.Good (extent b) w) (right : Index.Good (extent a) t) :
    EndpointValue c cut x ∧ EndpointValue c cut y := by
  obtain ⟨_,l⟩ := ValueRun.full first
  obtain ⟨_,r⟩ := ValueRun.full last
  exact region.siblings l r left right

namespace EndpointValue

theorem checked (seen : EndpointValue c cut x) : CheckedValue c x := by
  obtain ⟨_,_,_,_,run,_,r⟩ := seen
  exact r.checkedValue run

theorem body (seen : EndpointValue c cut x) :
    ∃ i b w raw a, (Check.exprBodyAt (i+1) x w).run b = .ok (raw,a) ∧
      Index.Good (extent b) w ∧ EndpointRegion c cut b a := by
  obtain ⟨_,_,_,_,run,good,r⟩ := seen
  obtain ⟨_,_,_,visit,raw,_⟩ := StatementSlot.checkedBody run
  exact ⟨_,_,_,_,_,raw,good,r.body visit raw⟩

/-- A projection or unary node uses its actual operand visit. A
negated literal is folded by the scanner and has no such edge. -/
theorem single {kind s i n j leaf err}
    (seen : EndpointValue c cut (.mk kind s)) (form : Operand.Single kind x)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k fuel, k < i ∧ EndpointValue c cut x ∧ ChildPath k (.job c fuel (.value x)) j leaf := by
  obtain ⟨scan,_,_,rfl,tail⟩ := form.child path gap
  obtain ⟨_,_,_,_,_,raw,_,region⟩ := seen.body
  obtain ⟨_,run⟩ := form.visit scan raw
  exact ⟨_,_,Nat.lt_succ_self _,region.full run Index.Good.none,tail⟩

/-- The key's expected type comes from the collection's checked domain. -/
theorem indexPair {s} (seen : EndpointValue c cut (.mk (.index x y) s)) :
    EndpointValue c cut x ∧ EndpointValue c cut y := by
  obtain ⟨_,_,_,_,_,body,_,region⟩ := seen.body
  obtain ⟨_,_,_,_,first,domain,last⟩ := BodyExpr.indexRun body
  exact region.pair first last Index.Good.none (Operand.indexExpected region.valid first domain)

theorem indexKey {base s} (seen : EndpointValue c cut (.mk (.index base x) s)) :
    EndpointValue c cut x := seen.indexPair.2

theorem rangePair {s closed} (seen : EndpointValue c cut (.mk (.range x y closed) s)) :
    EndpointValue c cut x ∧ EndpointValue c cut y := by
  obtain ⟨_,_,_,_,_,body,_,region⟩ := seen.body
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  obtain ⟨_,_,first,rest⟩ := bindRun body
  obtain ⟨_,_,last,done⟩ := bindRun rest
  cases done
  exact region.pair first last (Index.Good.some (Index.Nominal.scalar trivial))
    (Index.Good.some (Index.Nominal.scalar trivial))

theorem paired {kind s n j leaf err} (seen : EndpointValue c cut (.mk kind s))
    (shape : kind = .index x y ∨ ∃ closed, kind = .range x y closed)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f child, k < i ∧ EndpointValue c cut child ∧ ChildPath k (.job c f (.value child)) j leaf := by
  rcases shape with rfl | ⟨_,rfl⟩
  all_goals
    obtain ⟨left,right⟩ := (by first | exact seen.indexPair | exact seen.rangePair :
      EndpointValue c cut x ∧ EndpointValue c cut y)
    obtain ⟨k,rfl,steps⟩ := Operand.twoStep (by constructor) ⟨_,_,rfl⟩ path gap
    rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
    · exact ⟨k,_,_,Nat.lt_succ_self _,left,tail⟩
    · exact ⟨k,_,_,Nat.lt_succ_self _,right,tail⟩

end EndpointValue
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
