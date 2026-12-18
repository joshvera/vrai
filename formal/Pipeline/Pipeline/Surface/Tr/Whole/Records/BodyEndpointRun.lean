import Pipeline.Surface.Tr.Whole.Records.BodyBinderExclusion

/-! F0019, #440. Follow the first writer of a computed endpoint into
the ordinary expression checker. The unit, owner and substitution are
those of the writer even for a key used by a different specialization. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyLimits (ScanCx Problem)
open BodyHistory
open BodyHistory.Index (extent)
variable {c : ScanCx} {key : String} {e : Expr} {d : Nat} {b z : St} {v : V}

/-- The exact expression interval. The checker has already restored
the enclosing body when it records the payload, so keep its expression
exit separately from the state containing the new key. -/
structure EndpointRun (a : ScanCx) (key : String) (e : Expr)
    (d : Nat) (b z : St) (v : V) : Prop where
  valid : Index.State (extent b) b
  active : b.record = true
  slots : Index.KeepsSlots z (Index.occupied a.st)
  types : Index.PreservesTypes (Index.cells z) (Index.cells a.st)
  resolutions : Pass.ResFrame z a.st
  constants : Index.KeepsConstants b.consts a.st.consts
  input : Stable b a.st
  flags : Pass.modeBits a.st = Pass.modeBits b
  unit : b.cur = a.unit
  body : b.body = Check.freshBody (.const false)
  checked : (Check.exprAt d e (some .int)).run b = .ok (v,z)
  fresh : z.boundExprs.get? key = none
  owner : a.key = (if z.inMono || z.synthetic then z.within.getD "" else "")
  context : a.source.get = some {a.st with tySubst := z.tySubst, selfTy? := z.selfTy?}
  published : Pass.Published z.ctors a.st.ctors
  populated : Index.PopulatedRows a.st.units z.types a.st.types
  patterns : Index.PatternSlots z a.st
  calls : ∀ {rs}, BodyLimits.roots a.st = .ok rs → Pass.CallFrame z a.st

/-- Folding an exclusive literal changes its payload, while the recording
belongs to the expression checked before folding. -/
theorem endpointWriter {g m u adj}
    (hc : Check.checkModel g m true = .ok c.st)
    (hit : c.st.boundExprs.get? key = some (e,u,adj)) :
    ∃ original dec d b z v, PayloadOf original dec e adj ∧
      EndpointRun (endpoint c key u) key original d b z v := by
  obtain ⟨d,original,dec,s,v,z,post,name,out,valid,active,slots,types,resolutions,constants,calls,published,populated,patterns,input,flags,_,expr,rfl,
    unit,_,_,stored,absent,_,scope⟩ := endpointSnapshot hc hit
  let b := {s with body := Check.freshBody (.const false)}
  have initial : Index.State (extent b) b := by
    cases valid
    constructor <;> first | assumption | exact Index.Good.fresh
  refine ⟨original,dec,d,b,z,v,stored,initial,active,slots,types,resolutions,constants,input,flags,unit,rfl,expr,absent,?_,?_,published,populated,patterns,calls⟩
  all_goals simp only [endpoint,Check.St.boundOwner,Check.St.boundContext,scope,Check.St.boundInfo]
  all_goals rfl

theorem endpointRun {g m u adj}
    (hc : Check.checkModel g m true = .ok c.st)
    (hit : c.st.boundExprs.get? key = some (e,u,adj))
    (computed : ∀ i sp, e ≠ .mk (.int i) sp) :
    ∃ d b z v, EndpointRun (endpoint c key u) key e d b z v := by
  obtain ⟨_,_,d,b,z,v,stored,run⟩ := endpointWriter hc hit
  cases stored with
  | fold => exact False.elim (computed _ _ rfl)
  | same => exact ⟨d,b,z,v,run⟩

/-- A failed endpoint visit excludes integer literals, including
exclusive literals for which the checker stored the predecessor. -/
theorem ChildPath.endpointRun {g m u adj i n j leaf} {err : Problem}
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j leaf)
    (hc : Check.checkModel g m true = .ok c.st)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (gap : Frontier err j leaf) :
    ∃ d b z v, EndpointRun (endpoint c key u) key e d b z v :=
  BodyLayout.endpointRun hc stored (path.nonliteral gap)

/-- For a failing visit, recover both callable and resolution tables
from the first expression exit. The occurrence which triggered the
lookup may itself be in a different specialization. -/
theorem ChildPath.endpointCalls {g m u adj i n j leaf rs} {err : Problem}
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j leaf)
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (gap : Frontier err j leaf) :
    ∃ d, ∃ b z : St, ∃ v, b.record = true ∧ b.cur = u ∧
      (Check.exprAt d e (some .int)).run b = .ok (v,z) ∧
      z.boundExprs.get? key = none ∧ Pass.ResFrame z c.st ∧ Pass.CallFrame z c.st ∧
      (endpoint c key u).key = (if z.inMono || z.synthetic then z.within.getD "" else "") ∧
      (endpoint c key u).source.get = some {c.st with tySubst := z.tySubst, selfTy? := z.selfTy?} := by
  obtain ⟨d,s,v,z,_,expr,fresh,scope,active,home,res,calls⟩ :=
    endpointCallSnapshot hc selected stored (path.nonliteral gap)
  refine ⟨d,{s with body := Check.freshBody (.const false)},z,v,active,home,expr,fresh,res,calls,?_,?_⟩
  all_goals simp only [endpoint,Check.St.boundOwner,Check.St.boundContext,scope,Check.St.boundInfo]
  all_goals rfl

namespace EndpointRun

theorem indices (run : EndpointRun c key e d b z v) :
    extent b ≤ extent z ∧ Index.State (extent z) z ∧ Index.Good (extent z) v :=
  (Index.step d).exprAt e (some .int) (Index.Good.some (Index.Nominal.scalar True.intro))
    (Index.Extent.refl _) run.valid run.checked

theorem progress (run : EndpointRun c key e d b z v) : Pass.Progress true b z :=
  ((Pass.step d).exprAt e (some .int)).progress run.checked

/-- Even a recursive endpoint check did not start with this key. -/
theorem absent (run : EndpointRun c key e d b z v) : b.boundExprs.get? key = none := by
  cases before : b.boundExprs.get? key with
  | none => rfl
  | some => exact nomatch run.fresh.symm.trans (run.progress.bounds _ _ before).1

theorem recorded (run : EndpointRun c key e d b z v) :
    Slots.Write e z ∧ InsideValue b z e e z :=
  ⟨⟨d,_,b,v,run.active,.inl run.checked⟩,InsideValue.here run.checked⟩

theorem entryOwner (run : EndpointRun c key e d b z v) :
    c.key = (if b.inMono || b.synthetic then b.within.getD "" else "") := by
  have same := Prod.mk.inj (PathVisit.exprOwner run.checked)
  rw [run.owner,same.1,same.2]

theorem specialized (run : EndpointRun c key e d b z v) (named : c.key ≠ "") :
    (b.inMono || b.synthetic) = true ∧ b.within = some c.key := by
  have eq := run.entryOwner
  split at eq
  · rename_i mode
    refine ⟨mode,?_⟩
    cases owner : b.within with
    | none => rw [owner] at eq; exact False.elim (named eq)
    | some o => rw [owner] at eq; exact congrArg some eq.symm
  · exact False.elim (named eq)

end EndpointRun
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
