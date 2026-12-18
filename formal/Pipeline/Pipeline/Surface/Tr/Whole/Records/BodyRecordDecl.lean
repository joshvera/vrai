import Pipeline.Surface.Tr.Whole.Records.BodyRecordCtor

/-! F0019, #440. Recover the literal declaration from a successful
checker run. The checker must find each supplied field in that same
declaration before checking its value or shorthand. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M V)
open BodyHistory
open BodyLimits (ScanCx)

namespace RecordVisit
variable {b a z : St} {p : _root_.Surface.Path} {c : ScanCx} {rows : List Row}
  {fs : List Check.Field} {d : Nat} {w : Option Check.Ty} {n : Index.Extent}
  {v : V} {sp : Span}

def Has (fs : List Check.Field) (r : Row) :=
  ∃ f, fs.find? (·.name == r.1.text) = some f

def Declared (c : ScanCx) (p : _root_.Surface.Path) (rows : List Row) (v : V) (z : St) :=
  v.lit = none ∧ ∃ fs, (∀ r ∈ rows, Has fs r) ∧
    (direct c v.ty = some fs ∨ ∃ i a, (Check.noteRes p.span (.ctor v.ty i)).run a = .ok ((),z) ∧
      c.literalCtor v.ty (some (.ctor v.ty i)) = some (i,fs))

/-- During declaration checking a global tag can be published before
its payload is installed. Keep the exact table read, even in that case. -/
def PayloadRead (c : ScanCx) (t : Check.Ty) (i : Nat) (fs : List Check.Field) :=
  ∃ a : St, Tag a t i ∧ Index.Good (Index.extent a) t ∧ Pass.Tables a c.st ∧
    fs = ((BodyStmt.Guard.variants a t).getD [])[i]!.fields

def Observed (c : ScanCx) (p : _root_.Surface.Path) (rows : List Row) (v : V) (z : St) :=
  v.lit = none ∧ ∃ fs, (∀ r ∈ rows, Has fs r) ∧
    (direct c v.ty = some fs ∨ ∃ i a, (Check.noteRes p.span (.ctor v.ty i)).run a = .ok ((),z) ∧
      PayloadRead c v.ty i fs)

private def Checks (c : ScanCx) (p : _root_.Surface.Path) (rows : List Row)
    (n : Index.Extent) (f : M V) :=
  ∀ ⦃b : St⦄, n ≤ Index.extent b → Index.State (Index.extent b) b →
    ∀ ⦃v z⦄, f.run b = .ok (v,z) → Pass.Tables z c.st → Observed c p rows v z

private theorem loop {f : Row → List String → M (ForInStep (List String))} {acc out}
    (step : ∀ r acc b a v, (f r acc).run b = .ok (v,a) →
      Has fs r ∧ ∃ names, v = .yield names)
    (run : (forIn rows acc f).run b = .ok (out,a)) :
    ∀ r ∈ rows, Has fs r := by
  induction rows generalizing b acc with
  | nil => simp
  | cons r rows ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,_,first,rest⟩ := bindRun run
    obtain ⟨found,_,rfl⟩ := step r acc _ _ _ first
    exact List.forall_mem_cons.mpr ⟨found,ih rest⟩

private theorem record {id : Nat} {f : Row → List String → M (ForInStep (List String))}
    {g : List String → M V} (decl : direct c (.def_ id) = some fs)
    (step : ∀ r acc b a v, (f r acc).run b = .ok (v,a) →
      Has fs r ∧ ∃ names, v = .yield names)
    (done : ∀ names b v z, (g names).run b = .ok (v,z) → v = {ty := .def_ id}) :
    Checks c p rows n (forIn rows [] f >>= g) := by
  intro b _ _ v z run _
  obtain ⟨_,_,first,last⟩ := bindRun run
  cases done _ _ _ _ last
  exact ⟨rfl,_,loop step first,.inl decl⟩

private theorem variant {t : Check.Ty} {i : Nat}
    {f : Row → List String → M (ForInStep (List String))} {g : List String → M V}
    (decl : PayloadRead c t i fs)
    (step : ∀ r acc b a v, (f r acc).run b = .ok (v,a) →
      Has fs r ∧ ∃ names, v = .yield names)
    (done : ∀ names b v z, (g names).run b = .ok (v,z) →
      v = {ty := t} ∧ (Check.noteRes p.span (.ctor t i)).run b = .ok ((),z)) :
    Checks c p rows n (forIn rows [] f >>= g) := by
  intro b _ _ v z run _
  obtain ⟨_,_,first,last⟩ := bindRun run
  obtain ⟨rfl,note⟩ := done _ _ _ _ last
  exact ⟨rfl,_,loop step first,.inr ⟨_,_,note,decl⟩⟩

private theorem atDef {id : Nat} {g : Check.TypeDef → M V}
    (eff : ∀ t, Pass.Safe (g t))
    (next : ∀ t, (∀ {decl}, t.kind = .struct decl → direct c (.def_ id) = some decl) →
      Checks c p rows n (g t)) :
    Checks c p rows n (Check.defOf id >>= g) := by
  intro b le valid v z run later
  obtain ⟨_,_,hit,rest⟩ := bindRun run
  cases hit
  have more := ((eff _).tables rest).trans later
  refine next _ ?_ le valid rest later
  intro decl eq
  by_cases lt : id < b.types.size
  · rw [getElem!_pos b.types id lt] at eq
    have slot := more.slot (Array.getElem?_eq_getElem lt)
    rw [direct,slot]
    generalize b.types[id] = row at eq ⊢
    cases row
    cases eq
    rfl
  rw [getElem!_def,Array.getElem?_eq_none (Nat.le_of_not_gt lt)] at eq
  contradiction

private theorem atCtor {t : Check.Ty} {i : Nat} {g : Option (List Check.Ctor) → M V}
    (found : Tag b t i) (good : Index.Good (Index.extent b) t)
    (eff : ∀ opt, Pass.Safe (g opt))
    (next : ∀ opt, PayloadRead c t i (opt.getD [])[i]!.fields →
      Checks c p rows n (g opt))
    (le : n ≤ Index.extent b) (valid : Index.State (Index.extent b) b)
    (run : (Check.variantCtors t >>= g).run b = .ok (v,z)) (later : Pass.Tables z c.st) :
    Observed c p rows v z := by
  obtain ⟨_,_,hit,rest⟩ := bindRun run
  rw [BodyStmt.Guard.variantRun] at hit
  cases hit
  exact next _ ⟨_,found,good,((eff _).tables rest).trans later,rfl⟩ le valid rest later

private theorem atResolve {g : Option (Check.Ty × Nat) → M V}
    (expect : Index.Good n w)
    (miss : ∀ b v z, (g none).run b ≠ .ok (v,z))
    (next : ∀ a t i, Tag a t i → Index.Good (Index.extent a) t →
      Index.State (Index.extent a) a → ∀ v z, (g (some (t,i))).run a = .ok (v,z) →
      Pass.Tables z c.st → Observed c p rows v z) :
    Checks c p rows n (Check.resolveCtorAt d p w >>= g) := by
  intro b le valid v z run later
  obtain ⟨choice,a,hit,rest⟩ := bindRun run
  obtain _ | ⟨t,i⟩ := choice
  · exact (miss _ _ _ rest).elim
  cases d with
  | zero => rw [Check.resolveCtorAt] at hit; contradiction
  | succ d =>
    obtain ⟨_,ready,good⟩ := (Index.step (d+1)).resolveCtorAt _ _ expect le valid hit
    exact next _ _ _ (tag hit) (by checker_index) ready _ _ rest later

private theorem before {α} [Index.Bound α] {f : M α} {g : α → M V}
    (index : Index.Safe n f)
    (next : ∀ x m, n ≤ m → Index.Good m x → Checks c p rows m (g x)) :
    Checks c p rows n (f >>= g) := by
  intro b le valid v z run later
  obtain ⟨val,_,first,last⟩ := bindRun run
  obtain ⟨big,ready,hit⟩ := index le valid first
  exact next val _ big hit (Index.Extent.refl _) ready last later

local macro "checked_fields" : tactic => `(tactic|
  (intro r acc b a v run
   split at run
   · rename_i fld found
     split at run
     · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
     · obtain ⟨_,_,_,done⟩ := bindRun run
       cases done
       exact ⟨⟨_,found⟩,_,rfl⟩
   · obtain ⟨_,_,first,last⟩ := bindRun run
     first | contradiction | (split at last <;> obtain ⟨_,_,bad,_⟩ := bindRun last <;> contradiction)))

private theorem read {g : St → M V}
    (next : ∀ b, n ≤ Index.extent b → Index.State (Index.extent b) b →
      Checks c p rows (Index.extent b) (g b)) :
    Checks c p rows n (get >>= g) :=
  fun {b} le valid => next b le valid (Index.Extent.refl _) valid

private theorem stopped {α} {msg} {g : α → M V} :
    Checks c p rows n (Check.err sp msg >>= g) := by
  intro b le valid v z run
  obtain ⟨_,_,bad,_⟩ := bindRun run
  contradiction

private theorem skip {α} {x : α} {g : α → M V}
    (next : Checks c p rows n (g x)) :
    Checks c p rows n (pure x >>= g) := by rwa [pure_bind]

private theorem branch {q : Prop} [Decidable q] {f g : M V}
    (yes : q → Checks c p rows n f) (no : ¬ q → Checks c p rows n g) :
    Checks c p rows n (if q then f else g) := by split <;> solve_by_elim

open Lean Meta Elab Tactic in
local elab "declaration_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  unless t.isAppOf ``Checks do throwError "expected Checks {t.getAppFn.constName?}"
  let e := t.appArg!.consumeMData.headBeta.consumeMData
  if (← matchMatcherApp? e).isSome then
    return ← replaceMainGoal (← Split.splitMatch g e)
  if e.isAppOf ``ite then return ← evalTactic (← `(tactic| (apply branch <;> intro test)))
  if e.isAppOf ``Check.err then return ← evalTactic (← `(tactic| (intro _ _ _ _ _ h; contradiction)))
  unless e.isAppOf ``Bind.bind do throwError "unsupported {e.getAppFn}"
  let x := e.appFn!.appArg!.headBeta
  match x.getAppFn.constName?.getD .anonymous with
  | ``Check.err => evalTactic (← `(tactic| exact stopped))
  | ``MonadState.get => evalTactic (← `(tactic| (apply read; intro st upper typed)))
  | ``Pure.pure => evalTactic (← `(tactic| apply skip))
  | ``Check.defOf => evalTactic (← `(tactic|
      (apply atDef
       · intro t; checker_effect
       intro t row)))
  | ``Check.resolveCtorAt => evalTactic (← `(tactic|
      (refine atResolve ?_ ?_ ?_
       · checker_index
       · intro _ _ _ bad; contradiction
       intro a t i found good valid v z run later
       dsimp only at run
       split at run
       · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
       refine atCtor found good ?_ ?_ (Index.Extent.refl _) valid run later
       · intro opt; checker_effect
       intro opt decl
       refine variant decl ?_ ?_
       · checked_fields
       intro names b v z last
       split at last
       · obtain ⟨_,_,bad,_⟩ := bindRun last; contradiction
       obtain ⟨_,_,note,done⟩ := bindRun last
       cases done
       exact ⟨rfl,note⟩)))
  | ``ForIn.forIn => evalTactic (← `(tactic|
      (refine record (by solve_by_elim) ?_ ?_
       · checked_fields
       intro names b v z last
       split at last
       · obtain ⟨_,_,_,done⟩ := bindRun last; cases done; rfl
       split at last
       · obtain ⟨_,_,bad,_⟩ := bindRun last; contradiction
       cases last; rfl)))
  | _ => evalTactic (← `(tactic|
      (refine before ?_ ?_
       · checker_index
       intro val m inc good)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem checks {base ts} (expect : Index.Good n w) :
    Checks c p rows n (Check.structExprAt (d+1) p ts rows base w sp) := by
  rw [Check.structExprAt.eq_def]
  dsimp only
  have _ih := Index.step d
  have _eff := Pass.step d
  repeat' first | declaration_step | contradiction
  done

theorem observed {base ts}
    (valid : Index.State (Index.extent b) b) (expect : Index.Good (Index.extent b) w)
    (body : (Check.exprBodyAt d (.mk (.struct p ts rows base) sp) w).run b = .ok (v,z))
    (later : Pass.Tables z c.st) : Observed c p rows v z := by
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    cases d with
    | zero => rw [Check.structExprAt] at body; contradiction
    | succ d => exact checks expect (Index.Extent.refl _) valid body later

theorem declaration {base ts} (registry : BodyStmt.Guard.Registry c.st)
    (valid : Index.State (Index.extent b) b) (expect : Index.Good (Index.extent b) w)
    (body : (Check.exprBodyAt d (.mk (.struct p ts rows base) sp) w).run b = .ok (v,z))
    (later : Pass.Tables z c.st) : Declared c p rows v z := by
  obtain ⟨plain,fs,all,source⟩ := observed valid expect body later
  refine ⟨plain,fs,all,source.imp_right ?_⟩
  rintro ⟨i,atNote,note,a,tag,good,post,rfl⟩
  exact ⟨i,atNote,note,tag.payload good post registry⟩

end RecordVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
