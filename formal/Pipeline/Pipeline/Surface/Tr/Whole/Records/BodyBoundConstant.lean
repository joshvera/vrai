import Pipeline.Surface.Tr.Whole.Records.BodyBoundOrigin

/-! F0019, #440. Trace a stored bound through constant type resolution.
A cache hit cannot supply the first write. A miss visits the declared
type with the caller's substitution, receiver and recording owner cleared. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory
open _root_.Surface.Check (St BoundPayload)

namespace BoundOrigin

variable {s t st : St} {key : String} {value : BoundPayload} {g : Graph} {m : String}
  {w : History g m st} {k : String} {d : Nat}

def declarationStart (s : St) (u : Nat) (sub : List (String × Check.Ty)) : St :=
  {s with
    cur := u, within := none, inMono := false, synthetic := false,
    tySubst := sub, selfTy? := none, body := Check.freshBody .fn}

/-- Strip only the restorations made by inDeclaration. Keep the exact
exit of the nested check, including any pending specializations. -/
theorem declarationExit {α : Type} {u sub} {f : Check.M α} {x}
    (run : (Check.inDeclaration u sub f).run s = .ok (x,t)) :
    ∃ z, f.run (declarationStart s u sub) = .ok (x,z) ∧
      t = {z with
        cur := s.cur, within := s.within, inMono := s.inMono,
        synthetic := s.synthetic, tySubst := s.tySubst, selfTy? := s.selfTy?, body := s.body} := by
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,_⟩,good,last⟩ := bindResult run
  cases last
  obtain ⟨_,inside,rfl⟩ := Pass.inUnitEffect (Pass.uncatch good (fun _ => ⟨_,rfl⟩))
  simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at inside
  obtain ⟨⟨_,_⟩,step,reset⟩ := bindResult inside
  cases reset
  have self := Pass.uncatch step (fun _ => ⟨_,rfl⟩)
  simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at self
  obtain ⟨⟨_,_⟩,call,restore⟩ := bindResult self
  cases restore
  obtain ⟨z,body,rfl⟩ := NamedDispatch.HeaderName.Lookup.Guard.restoreBody
    (Pass.uncatch call (fun _ => ⟨_,rfl⟩))
  exact ⟨z,body,rfl⟩

theorem Inserted.declaration {α : Type} {u sub} {f : Check.M α} {x}
    (hit : Inserted key value s t) (run : (Check.inDeclaration u sub f).run s = .ok (x,t)) :
    ∃ z, f.run (declarationStart s u sub) = .ok (x,z) ∧
      Inserted key value (declarationStart s u sub) z := by
  obtain ⟨z,body,rfl⟩ := declarationExit run
  exact ⟨z,body,hit.absent,hit.present⟩

def constantStart (s : St) (k : String) (row : Check.ConstDef) : St :=
  declarationStart {s with constStack := k :: s.constStack} row.unit []

theorem Inserted.constTy {sp ty}
    (hit : Inserted key value s t)
    (run : (Check.constTyAt (d+1) k sp).run s = .ok (ty,t)) :
    s.constTys.get? k = none ∧ ∃ row z, s.consts.get? k = some row ∧
      (Check.tyAt d row.item.ty).run (constantStart s k row) = .ok (ty,z) ∧
      Inserted key value (constantStart s k row) z := by
  rw [Check.constTyAt.eq_def] at run
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
  cases cached : s.constTys.get? k with
  | some old =>
    rw [cached] at run
    cases run
    cases hit.absent.symm.trans hit.present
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
      obtain ⟨_,a,read,rest⟩ := bindRun run
      cases rest
      have write : Inserted key value {s with constStack := k :: s.constStack} a :=
        ⟨hit.absent,hit.present⟩
      obtain ⟨z,checked,stored⟩ := write.declaration read
      exact ⟨row,z,rfl,checked,stored⟩

/-- Also covers a lazy request for another constant while visiting
an annotation. Only the type declaration determines the active unit. -/
theorem Inserted.constant {sp ty} (hit : Inserted key value s t)
    (p : Phases w) (later : st.consts = s.consts)
    (run : (Check.constTyAt (d+1) k sp).run s = .ok (ty,t)) :
    s.constTys.get? k = none ∧ ∃ row z, st.consts.get? k = some row ∧
      DeclarationType st row.unit row.item.ty ∧
      (Check.tyAt d row.item.ty).run (constantStart s k row) = .ok (ty,z) ∧
      Inserted key value (constantStart s k row) z := by
  obtain ⟨cold,row,z,found,checked,write⟩ := hit.constTy run
  rw [← later] at found
  obtain ⟨lt,mem,_⟩ := ConstantRows.declarationItem p found
  exact ⟨cold,row,z,found,.constant lt mem,checked,write⟩

/-- Cut the scheduled type pass at the row that inserted this key.
Keep the original store before the per-row unit switch as well as
the declaration-scoped input and exit of the actual type visit. -/
theorem constantTypeVisit {a b : St} (p : Phases w)
    (values : ConstantRows.Visits ConstantRows.checkValue b a.constOrder p.declared)
    (write : ConstantAt ConstantRows.checkType a b a.constOrder key value) :
    ∃ k ∈ a.constOrder, ∃ row y z ty, st.consts.get? k = some row ∧
      DeclarationType st row.unit row.item.ty ∧ Pass.During y st ∧ Pass.Env y st ∧
      y.constTys.get? k = none ∧
      (Check.tyAt (checkDepth - 1) row.item.ty).run (constantStart y k row) = .ok (ty,z) ∧
      Inserted key value (constantStart y k row) z := by
  obtain ⟨ls,k,rs,y,u,order,_,run,tail,hit⟩ := write
  have after := (tail.progress ConstantRows.typeSafe).trans
    (values.progress ConstantRows.valueSafe)
  have through := ((ConstantRows.typeSafe _ _).progress run).trans after
  have later := through.during.trans (Pass.intervals p).total
  have env := through.toEffect.env.trans
    ((Pass.direct p.calls).effect.toEffect.env.trans (Pass.logs p).1.env)
  unfold ConstantRows.checkType at run
  obtain ⟨ty,_,unit,done⟩ := bindRun run
  cases done
  obtain ⟨out,check,rfl⟩ := Pass.inUnitEffect unit
  have inside : Inserted key value {y with cur := (y.consts.get! k).unit} out :=
    ⟨hit.absent,hit.present⟩
  obtain ⟨cold,row,z,found,decl,checked,stored⟩ :=
    inside.constant (d := checkDepth - 1) (k := k) (sp := (y.consts.get! k).item.name.span)
      p later.constants check
  exact ⟨k,by simp [order],row,y,z,ty,found,decl,later,env,cold,checked,stored⟩

theorem constantType {a b : St} (p : Phases w)
    (values : ConstantRows.Visits ConstantRows.checkValue b a.constOrder p.declared)
    (write : ConstantAt ConstantRows.checkType a b a.constOrder key value) :
    ∃ k ∈ a.constOrder, ∃ row y z ty, st.consts.get? k = some row ∧
      DeclarationType st row.unit row.item.ty ∧ Pass.During y st ∧
      y.constTys.get? k = none ∧
      (Check.tyAt (checkDepth - 1) row.item.ty).run (constantStart y k row) = .ok (ty,z) ∧
      Inserted key value (constantStart y k row) z := by
  obtain ⟨k,mem,row,y,z,ty,found,decl,later,_,cold,checked,stored⟩ :=
    constantTypeVisit p values write
  exact ⟨k,mem,row,y,z,ty,found,decl,later,cold,checked,stored⟩

end BoundOrigin

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
