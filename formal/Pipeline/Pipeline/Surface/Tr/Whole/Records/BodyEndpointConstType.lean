import Pipeline.Surface.Tr.Whole.Records.BodyEndpointRegistration

/-! F0019, #440. A scheduled constant type can load another constant
lazily. Trace a new ordinary slot to the declaration that was actually
checked, before any of the scheduled value checks. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
open _root_.Surface BodyHistory
open _root_.Surface.Check (St)
open BoundOrigin (constantStart declarationExit)
open ConstantRows (checkType)

variable {s z st : St} {d u : Nat} {t sp : Span} {k : String} {ty : Check.Ty}

/-- A hit in the type cache cannot introduce an expression recording.
Keep the exact visit under the declaration's empty substitution. -/
theorem Written.constTy (hit : Written u t s z)
    (run : (Check.constTyAt (d+1) k sp).run s = .ok (ty,z)) :
    s.constTys.get? k = none ∧ ∃ row b, s.consts.get? k = some row ∧
      (Check.tyAt d row.item.ty).run (constantStart s k row) = .ok (ty,b) ∧
      Written u t (constantStart s k row) b := by
  rw [Check.constTyAt.eq_def] at run
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
  cases cached : s.constTys.get? k with
  | some old =>
    rw [cached] at run
    cases run
    exact (hit.changed rfl).elim
  | none =>
    rw [cached] at run
    refine ⟨rfl,?_⟩
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    cases found : s.consts.get? k with
    | none => rw [found] at run; contradiction
    | some row =>
      rw [found,StateT.run_bind,StateT.run_modify,pure_bind] at run
      obtain ⟨_,_,read,rest⟩ := bindRun run
      cases rest
      obtain ⟨b,checked,rfl⟩ := declarationExit read
      exact ⟨row,b,rfl,checked,hit.1,hit.2⟩

theorem Written.checkType (hit : Written u t s z)
    (run : (checkType s k).run s = .ok ((),z)) :
    s.constTys.get? k = none ∧ ∃ row ty b, s.consts.get? k = some row ∧
      (Check.tyAt (checkDepth-1) row.item.ty).run (constantStart s k row) = .ok (ty,b) ∧
      Written u t (constantStart s k row) b := by
  unfold ConstantRows.checkType at run
  obtain ⟨v,_,unit,last⟩ := bindRun run
  cases last
  obtain ⟨a,check,rfl⟩ := Pass.inUnitEffect unit
  have inside : Written u t {s with cur := (s.consts.get! k).unit} a := ⟨hit.1,hit.2⟩
  obtain ⟨cold,row,b,found,checked,write⟩ :=
    inside.constTy (d := checkDepth-1) (k := k) (sp := (s.consts.get! k).item.name.span) check
  exact ⟨cold,row,v,b,found,checked,write⟩

theorem Passes.headers (h : Passes st z) :
    ConstantRows.headers.run (BodyEntry.recordingStart st) = .ok ((),h.specs) := by
  unfold ConstantRows.headers
  rw [StateT.run_bind,h.typesRun,okBind,StateT.run_bind,h.constantsRun,okBind,
    StateT.run_bind,h.givenRun,okBind,StateT.run_bind,h.defineRun,okBind,
    StateT.run_bind,h.registerRun,okBind,StateT.run_bind,h.derivedRun,okBind,h.specsRun]

open Index in
theorem Valid.constantStart {row : Check.ConstDef} (ok : Valid s) :
    Valid (BoundOrigin.constantStart s k row) := by
  cases ok
  constructor <;> first | assumption | exact Good.fresh | exact Good.none |
    exact Owned.quiet rfl rfl | exact Good.nil

theorem Passes.constantTypeWriter (h : Passes st z)
    (hit : Written u t h.specs h.typed) :
    ∃ k ∈ h.specs.constOrder, ∃ row a ty b,
      ConstantRows.DeclaredIn (BodyLimits.Cache.source st) k row ∧
      a.consts.get? k = some row ∧ a.constTys.get? k = none ∧
      Valid (constantStart a k row) ∧
      (Check.tyAt (checkDepth-1) row.item.ty).run (constantStart a k row) = .ok (ty,b) ∧
      Written u t (constantStart a k row) b := by
  obtain ⟨ls,key,rs,a,_,order,pre,run,write,_⟩ := scheduled h.typePass hit
  obtain ⟨cold,row,ty,b,found,checked,used⟩ := write.checkType run
  have same := (pre.progress ConstantRows.typeSafe).constants
  have decl := (ConstantRows.scheduledRows h.headers).2.2 key row (by rw [← same]; exact found)
  have valid := pre.index (by intro x name ok; unfold ConstantRows.checkType; checker_index) (ConstantRows.headersValid h.headers)
  exact ⟨key,by simp [order],row,a,ty,b,decl.2,found,cold,Valid.constantStart valid,checked,used⟩

theorem Passes.beforeValues (h : Passes st z)
    (used : h.typed.tyAt.get? (u,t.lo,t.hi) ≠ none) :
    ∃ n a b x adj, n < checkDepth ∧ EndpointWrite u t a b n x adj := by
  by_cases empty : h.specs.tyAt.get? (u,t.lo,t.hi) = none
  · obtain ⟨_,_,_,_,_,_,_,_,_,ok,run,write⟩ := h.constantTypeWriter (u := u) (t := t) ⟨empty,used⟩
    have src := write.source ok run (Environment.refl _)
    obtain ⟨_,_,_,_,_,lt,_,visit⟩ := (src.more (Nat.sub_le checkDepth 1)).resolve
    exact ⟨_,_,_,_,_,lt,visit⟩
  exact h.beforeConstants empty

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Early
