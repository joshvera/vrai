import Pipeline.Surface.Tr.Whole.Records.BodyGuardRecorded

/-! F0019, #440. Local statement failures in a committed callee. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem roots)

variable {c : ScanCx} {step : Bool} {n : Nat} {x : Stmt} {req : Requirements Unit}
  {p : Problem} {s : Span}

namespace Requirements

private theorem unpackMissing {q : Pattern} {rhs : Expr} {want}
    (known : BindingKnown q)
    (issue : (assign c n q want rhs).issue s .missingRecord) :
    (BodyLimits.simple q).isNone = true ∧ BodyLimits.typed c rhs.sp = none ∧ s = rhs.sp := by
  unfold assign at issue
  rcases issue with why | ⟨_,_,why⟩
  · exact False.elim why
  by_cases unpack : (BodyLimits.simple q).isNone = true
  · rw [ite_eq_left unpack] at why
    unfold observed at why
    cases hit : BodyLimits.typed c rhs.sp with
    | some t =>
      rw [hit] at why
      exact False.elim (known why)
    | none =>
      rw [hit] at why
      exact ⟨unpack,rfl,why.1⟩
  rw [ite_eq_right unpack] at why
  exact False.elim why

/-- At any depth the only residual local error at a recorded statement
is the disagreement between a successful action probe and dispatch. -/
theorem StatementPlan.localGap {rs} (selected : roots c.st = .ok rs)
    (plan : StatementPlan c n step x req) (read : GuardRead c step x)
    (loc : Located c s p) (miss : p.kind = .missingRecord)
    (err : req.issue s .missingRecord) : ProbeGap c p step x := by
  cases plan with
  | guard => exact False.elim err
  | rejected => exact nomatch err.2
  | tested =>
    obtain ⟨t,hit,known⟩ := read
    rcases err with why | ⟨_,_,issue⟩
    · exact False.elim why
    unfold observed at issue
    rw [hit] at issue
    exact False.elim (known issue rfl)
  | let_ ready _ plan =>
    obtain ⟨known,recorded⟩ := read
    cases plan with
    | draw => exact False.elim err
    | maps => exact nomatch err.2.choose_spec.1
    | action =>
      rcases err with why | ⟨_,_,why⟩
      · exact False.elim (known why)
      exact False.elim why
    | plain plain =>
      obtain ⟨unpack,absent,rfl⟩ := unpackMissing known err
      rcases recorded (fun h => (plain h).1) with ⟨_,hit⟩ | ⟨rfl,_,_,checked⟩
      · rw [hit] at absent; contradiction
      exact .binding (checked.gap selected rfl ready (plain rfl).1 (plain rfl).2)
        plain unpack absent loc miss

end Requirements

variable {g : Graph} {m : String} {f : FnItem} {y : Expr} {sp : Span}

/-- The callee need not itself be a selected root. Its final signature
selects a committed checker visit, regardless of arity and caller. -/
theorem recordedCall {rs} {sig : BodyHistory.Signature} {ss}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (item : c.st.fnDefs.get? c.key = some (f,c.unit))
    (hit : BodyHistory.signature (c.st.callables.get? c.key) = some sig)
    (mode : ∀ id, sig.action = false → sig.result = .def_ id → Check.hasTryLet ss = false)
    (body : f.body = .mk ss y sp) :
    RecordedSuffix g m c f sig.action ss y := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨i,q,atQ,key⟩ := BodyHistory.callableCoverage w selected hit
  have decl := BodyHistory.declarationPreservation selected atQ
  rw [key] at decl
  obtain ⟨fn,unit⟩ := Prod.mk.inj (Option.some.inj (decl.item.symm.trans item))
  have same := Option.some.inj (decl.callable.symm.trans hit)
  subst sig
  have loop : BodyHistory.Slots.OrdinaryLoop q := by
    intro id pure nominal xs tail site shape
    rw [fn,body] at shape
    cases shape
    exact mode id pure nominal
  have trace : BodyStmt.OrdinaryTrace q := by
    rcases BodyStmt.traceBlock atQ with ok | ⟨pure,id,nominal,xs,tail,site,_,_,_,_,_,_,shape,has,_⟩
    · exact ok
    exact nomatch (loop id pure nominal xs tail site shape).symm.trans has
  obtain ⟨xs,z,site,b,a,v,last,eq,enter,run,leave⟩ := trace
  rw [fn,body] at eq
  cases eq
  exact ⟨w,i,q,b,a,v,last,atQ,key,fn,unit,rfl,loop,enter,run,leave⟩

variable {block : Block} {i : Nat} {params : List Check.Ty} {result : Check.Ty}

/-- A failed local statement in an inlined action has to be an action
probe. Preserve the split of the callee body around that exact let. -/
theorem actionFrontier {rs}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (item : c.st.fnDefs.get? c.key = some (f,c.unit))
    (sig : c.st.callables.get? c.key = some (.action params result))
    (body : f.body = block)
    (more : Frontier p i (.job c n (.block true block))) :
    ∃ before stmt after tail site, f.body = .mk (before ++ stmt :: after) tail site ∧
      ProbeGap c p true stmt := by
  cases more with
  | statement kind loc plan issue _ _ =>
    have ev := recordedCall (c := c) (sig := ⟨params,true,result⟩) hc selected item
      (by rw [sig]; rfl) (by intro _ bad; contradiction) body
    exact ⟨_,_,_,_,_,body,plan.localGap selected (ev.guardRead selected body) loc kind issue⟩

/-- A missing record local to a pure callable block requires the
separate Result checker loop. Missing records in operands or in
nested blocks belong to later nodes of the child path. -/
theorem pureFrontier {rs}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (item : c.st.fnDefs.get? c.key = some (f,c.unit))
    (sig : c.st.callables.get? c.key = some (.fn params result))
    (body : f.body = block)
    (more : Frontier p i (.job c n (.block false block))) :
    ∃ id xs tail site, result = .def_ id ∧ f.body = .mk xs tail site ∧
      Check.hasTryLet xs = true := by
  cases more with
  | statement kind loc plan issue _ _ =>
    apply Classical.byContradiction
    intro noResult
    have ev := recordedCall (c := c) (sig := ⟨params,false,result⟩) hc selected item
      (by rw [sig]; rfl)
      (fun id _ eq => Bool.eq_false_iff.mpr fun has => noResult ⟨id,_,_,_,eq,body,has⟩) body
    exact nomatch plan.localGap selected (ev.guardRead selected body) loc kind issue

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
