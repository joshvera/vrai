import Pipeline.Surface.Tr.Whole.Records.BodyArgumentSlots

/-! F0019, #440. Both literal forms check fields in source order.
Shorthand resolves a path without a value visit. Only a struct can
supply a final spread, checked after every field. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M V)
open BodyHistory BodyHistory.Slots Operand Arguments

namespace RecordVisit
def inputs (rows : List Row) (base : Option Expr) : List Row :=
  rows ++ base.toList.map fun e => (default,some e)

/-- Shorthand takes the identifier's own span, with no enclosing exprAt. -/
def ShortRun (name : Ident) (b a : St) :=
  (∃ d ty v, (Check.pathExprAt d ⟨[name],name.span⟩ (some ty)).run b = .ok (v,a)) ∧
    Index.TypeTrail b a

theorem ShortRun.frame {name b a} (run : ShortRun name b a) : Frame b a := by
  obtain ⟨d,_,_,hit⟩ := run.1
  exact Arguments.frame ((Pass.step d).pathExprAt _ _) (fun {k} => (Slots.step d).pathExprAt (k := k) _ _ trivial) hit

inductive Visits : St → List Row → St → Prop where
  | nil {b} : Visits b [] b
  | short {b a z rows name} (step : ShortRun name b a) (rest : Visits a rows z) : Visits b ((name,none) :: rows) z
  | value {b a z d x w v rows name} (run : (Check.exprAt d x w).run b = .ok (v,a))
      (valid : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) w)
      (rest : Visits a rows z) : Visits b ((name,some x) :: rows) z

def Trace (ts : List TypeExpr) (rows : List Row) (base : Option Expr) (b z : St) :=
  ∃ a u, Pass.Progress true b a ∧ (∀ {k : Focus}, Good k ts → State k b → State k a) ∧
    Visits a (inputs rows base) u ∧ Frame u z

-- A variant writes its constructor after the last field. The name
-- belongs to the literal path, even when its type was inferred.
structure Finish (loc : Span) (b z : St) : Prop where
  progress : Pass.Progress true b z
  safeAt : ∀ {names} {k : FocusAt names}, k.named loc → State k b → State k z
  trail : Index.TypeTrail b z

def TraceAt (loc : Span) (ts : List TypeExpr) (rows : List Row) (base : Option Expr) (b z : St) :=
  ∃ a u, Pass.Progress true b a ∧
    (∀ {names} {k : FocusAt names}, Good k ts → State k b → State k a) ∧
    Visits a (inputs rows base) u ∧ Finish loc u z

/-- Retain the two effectful checks that can precede the row loop.
A generic lookup may be followed by the variant fallback. -/
inductive Header (d : Nat) (ts : List TypeExpr) : St → St → Prop where
  | same {b a} (eq : a.tyAt = b.tyAt) : Header d ts b a
  | inst {b a key sp ty} (run : (Check.instGenericAt d key ts sp).run b = .ok (ty,a)) :
      Header d ts b a
  | ctor {b a p w result} (run : (Check.resolveCtorAt d p w).run b = .ok (result,a)) :
      Header d ts b a
  | seq {b a z} (first : Header d ts b a) (pre : Pass.Progress true b a)
      (valid : Index.State (Index.extent a) a) (rest : Header d ts a z) : Header d ts b z

/-- The common visit trace forgets fuel and the indexed state at
shorthand reads. Keep both until a first writer has been selected. -/
inductive Ordered (d : Nat) : St → List Row → St → Prop where
  | nil {b} : Ordered d b [] b
  | short {b a z name ty v rows}
      (run : (Check.pathExprAt d ⟨[name],name.span⟩ (some ty)).run b = .ok (v,a))
      (valid : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) (some ty))
      (rest : Ordered d a rows z) : Ordered d b ((name,none) :: rows) z
  | value {b a z x w v rows name} (run : (Check.exprAt d x w).run b = .ok (v,a))
      (valid : Index.State (Index.extent b) b) (dest : Index.Good (Index.extent b) w)
      (rest : Ordered d a rows z) : Ordered d b ((name,some x) :: rows) z

variable {b a z : St} {x : Expr} {d : Nat} {w : Option Check.Ty}
  {name : Ident} {rows : List Row} {ts : List TypeExpr} {base : Option Expr}
  {p : _root_.Surface.Path} {s loc : Span} {n : Index.Extent}

theorem Ordered.visits (order : Ordered d b rows z) : Visits b rows z := by
  induction order with
  | nil => exact .nil
  | short path valid dest _ rest =>
    have grow := (Index.step d).pathExprAt _ _ dest (Index.Extent.refl _) valid path
    exact .short ⟨⟨_,_,_,path⟩,Index.Extent.trail grow.1⟩ rest
  | value run valid dest _ rest => exact .value run valid dest rest

def Schedule (d : Nat) (loc : Span) (ts : List TypeExpr) (rows : List Row)
    (base : Option Expr) (b z : St) :=
  ∃ a u, Header d ts b a ∧ Pass.Progress true b a ∧
    (∀ {names} {k : FocusAt names}, Good k ts → State k b → State k a) ∧
    Ordered d a (inputs rows base) u ∧ Finish loc u z ∧ z.tyAt = u.tyAt

private def One (d : Nat) (n : Index.Extent) (r : Row) (step : M (ForInStep (List String))) :=
  ∀ ⦃b : St⦄, n ≤ Index.extent b → Index.State (Index.extent b) b →
    ∀ ⦃out a⦄, step.run b = .ok (out,a) →
      (∃ names, out = .yield names) ∧ n ≤ Index.extent a ∧ Index.State (Index.extent a) a ∧
      ∀ {ys z}, Ordered d a ys z → Ordered d b (r :: ys) z

private def checkField (d : Nat) (r : Row) (ty : Check.Ty) : M V := do
  match r.2 with
  | some e => Check.exprAt d e (some ty)
  | none =>
    let v ← Check.pathExprAt d ⟨[r.1], r.1.span⟩ (some ty)
    Check.expectTy v.ty ty r.1.span
    return Check.coerce v ty

private theorem one {r : Row} {ty : Check.Ty} {names : List String}
    (good : Index.Good n ty) :
    One d n r (checkField d r ty >>= fun _ => pure (.yield names)) := by
  intro b le valid out a run
  obtain ⟨_,_,first,last⟩ := bindRun run
  cases last
  have dest := Index.Good.some (Index.Bound.more le good)
  obtain ⟨id,_|e⟩ := r
  · simp only [checkField] at first
    obtain ⟨_,_,path,tail⟩ := bindRun first
    obtain ⟨_,_,check,done⟩ := bindRun tail
    cases done
    unfold Check.expectTy at check
    split at check
    case isFalse =>
      obtain ⟨_,_,_,bad⟩ := bindRun check
      obtain ⟨_,_,_,bad⟩ := bindRun bad
      contradiction
    cases check
    obtain ⟨big,ready,_⟩ := (Index.step d).pathExprAt _ _ (Index.Good.some good) le valid path
    exact ⟨⟨_,rfl⟩,big,ready,fun more =>
      .short path valid dest more⟩
  · simp only [checkField] at first
    obtain ⟨big,ready,_⟩ := (Index.step d).exprAt _ _ (Index.Good.some good) le valid first
    exact ⟨⟨_,rfl⟩,big,ready,fun more => .value first valid dest more⟩

private theorem many {f : Row → List String → M (ForInStep (List String))}
    (step : ∀ r names, One d n r (f r names)) {acc out}
    (run : (forIn rows acc f).run b = .ok (out,a)) (le : n ≤ Index.extent b)
    (valid : Index.State (Index.extent b) b) :
    n ≤ Index.extent a ∧ Index.State (Index.extent a) a ∧
    ∀ {ys z}, Ordered d a ys z → Ordered d b (rows ++ ys) z := by
  induction rows generalizing b acc with
  | nil => cases run; exact ⟨le,valid,fun more => more⟩
  | cons r rows ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,_,first,rest⟩ := bindRun run
    obtain ⟨⟨_,rfl⟩,big,ready,push⟩ := step r acc le valid first
    obtain ⟨last,ok,next⟩ := ih rest big ready
    exact ⟨last,ok,fun more => push (next more)⟩


private def Covers (d : Nat) (loc : Span) (n : Index.Extent) (ts : List TypeExpr) (rows : List Row) (base : Option Expr)
    (f : M V) :=
  ∀ ⦃b : St⦄, n ≤ Index.extent b → Index.State (Index.extent b) b →
    ∀ ⦃v z⦄, f.run b = .ok (v,z) → Schedule d loc ts rows base b z

private def Tail (d : Nat) (loc : Span) (n : Index.Extent) (base : Option Expr) (f : M V) :=
  ∀ ⦃b : St⦄, n ≤ Index.extent b → Index.State (Index.extent b) b →
    ∀ ⦃v z⦄, f.run b = .ok (v,z) →
      ∃ a, Ordered d b (inputs [] base) a ∧ Finish loc a z ∧ z.tyAt = a.tyAt

private theorem spread {v : V} {ty : Check.Ty} (good : Index.Good n ty) :
    Tail d loc n (some x) (Check.exprAt d x (some ty) >>= fun _ => pure v) := by
  intro b le valid _ z run
  obtain ⟨_,_,expr,last⟩ := bindRun run
  cases last
  exact ⟨_,.value expr valid (Index.Good.some (Index.Bound.more le good)) .nil,⟨.refl _,fun _ h => h,.refl _⟩,rfl⟩

private theorem done {f : M V} (eff : Pass.Safe f) (safe : ∀ {names} {k : FocusAt names}, k.named loc → Slots.Safe k f)
    (same : ∀ {s v z}, f.run s = .ok (v,z) → z.tyAt = s.tyAt)
    (index : ∀ m, n ≤ m → Index.Safe m (f >>= fun _ => pure ())) :
    Tail d loc n none f := by
  intro b le valid _ z run
  have frame : FrameAt loc b z := ⟨eff.progress run,fun clean h => (safe clean h run).1⟩
  exact ⟨_,.nil,⟨frame.progress,frame.safe,(finishAt frame valid run (index _ le)).trail⟩,same run⟩

private theorem fields {f : Row → List String → M (ForInStep (List String))}
    {g : List String → M V} (step : ∀ r names, One d n r (f r names))
    (tail : ∀ names, Tail d loc n base (g names)) :
    Covers d loc n ts rows base (forIn rows [] f >>= g) := by
  intro b le valid _ z run
  obtain ⟨names,_,first,last⟩ := bindRun run
  obtain ⟨big,ready,push⟩ := many step first le valid
  obtain ⟨_,more,finish⟩ := tail names big ready last
  exact ⟨_,_,.same rfl,.refl _,fun _ h => h,push more,finish⟩

private theorem before {α} [Support α] [Index.Bound α] {p : M α} {g : α → M V}
    (index : Index.Safe n p) (eff : Pass.Safe p)
    (safe : ∀ {names} {k : FocusAt names}, Good k ts → Slots.Safe k p)
    (head : ∀ {s v z}, p.run s = .ok (v,z) → Header d ts s z)
    (next : ∀ x m, n ≤ m → Index.Good m x → Covers d loc m ts rows base (g x)) :
    Covers d loc n ts rows base (p >>= g) := by
  intro b le valid v z run
  obtain ⟨val,_,first,last⟩ := bindRun run
  obtain ⟨big,ready,hit⟩ := index le valid first
  obtain ⟨_,_,route,pre,keep,more⟩ := next val _ big hit (Index.Extent.refl _) ready last
  exact ⟨_,_,.seq (head first) (eff.progress first) ready route,(eff.progress first).trans pre,
    fun clean h => keep clean ((safe clean h first).1),more⟩

private theorem lookup {i : Nat} {g : Check.TypeDef → M V}
    (next : ∀ t m, n ≤ m → Index.Good m t →
      (∀ {fs}, t.kind = .struct fs → Index.Good m (Check.Ty.def_ i)) →
      Covers d loc m ts rows base (g t)) :
    Covers d loc n ts rows base (Check.defOf i >>= g) := by
  intro b le valid v z run
  obtain ⟨_,_,hit,last⟩ := bindRun run
  cases hit
  refine next _ _ le (Index.Good.arrayBang valid.types (Index.Good.row Index.Good.atoms))
    ?_ (Index.Extent.refl _) valid last
  intro fs eq
  by_cases lt : i < b.types.size
  · exact Index.Nominal.single lt
  rw [getElem!_def,Array.getElem?_eq_none (Nat.le_of_not_gt lt)] at eq
  contradiction


private theorem read {g : St → M V}
    (next : ∀ b, n ≤ Index.extent b → Index.State (Index.extent b) b →
      Covers d loc (Index.extent b) ts rows base (g b)) :
    Covers d loc n ts rows base (get >>= g) :=
  fun {b} le valid => next b le valid (Index.Extent.refl _) valid

private theorem stopped {α} {msg} {g : α → M V} :
    Covers d loc n ts rows base (Check.err s msg >>= g) := by
  intro b le valid v z run
  obtain ⟨_,_,bad,_⟩ := bindRun run
  contradiction

private theorem skip {α} {x : α} {g : α → M V}
    (next : Covers d loc n ts rows base (g x)) :
    Covers d loc n ts rows base (pure x >>= g) := by rwa [pure_bind]

private theorem branch {q : Prop} [Decidable q] {f g : M V}
    (yes : q → Covers d loc n ts rows base f) (no : ¬ q → Covers d loc n ts rows base g) :
    Covers d loc n ts rows base (if q then f else g) := by split <;> solve_by_elim

private theorem variants {ty cs} (run : (Check.variantCtors ty).run b = .ok (cs,z)) :
    Header d ts b z := by
  apply Header.same
  cases ty <;> simp only [Check.variantCtors,Check.defOf,StateT.run_bind,StateT.run_get,
    StateT.run_pure,pure_bind] at run
  all_goals repeat' first | (cases run; rfl) | split at run

private theorem finishTypes {sp r} (run : (Check.noteRes sp r).run b = .ok ((),z)) :
    z.tyAt = b.tyAt := by
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
  repeat' first | (cases run; rfl) | split at run

open Lean Meta Elab Tactic in
local elab "literal_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  unless t.isAppOf ``Covers do throwError "expected Covers {t.getAppFn.constName?}"
  let e := t.appArg!.consumeMData.headBeta.consumeMData
  if (← matchMatcherApp? e).isSome then
    return ← replaceMainGoal (← Split.splitMatch g e)
  if e.isAppOf ``ite then return ← evalTactic (← `(tactic| (apply branch <;> intro test)))
  if e.isAppOf ``Check.err then return ← evalTactic (← `(tactic| (intro _ _ _ _ _ h; contradiction)))
  unless e.isAppOf ``Bind.bind do throwError "unsupported {e.getAppFn}"
  let x := e.appFn!.appArg!.headBeta
  match x.getAppFn.constName?.getD .anonymous with
  | ``Check.err => evalTactic (← `(tactic| exact RecordVisit.stopped))
  | ``MonadState.get => evalTactic (← `(tactic| (apply RecordVisit.read; intro st upper typed)))
  | ``Pure.pure => evalTactic (← `(tactic| apply RecordVisit.skip))
  | ``Check.defOf => evalTactic (← `(tactic| (apply lookup; intro ty m grow good own)))
  | ``ForIn.forIn => evalTactic (← `(tactic|
      (refine RecordVisit.fields ?_ ?_
       · intro r acc
         try dsimp only
         split
         · rename_i fld found
           split
           · intro b le valid out a run
             obtain ⟨_,_,bad,_⟩ := bindRun run
             contradiction
           · refine one (ty := fld.ty) ?_
             checker_index
         · intro b le valid out a run
           obtain ⟨_,_,first,last⟩ := bindRun run
           first | contradiction | (split at last <;> obtain ⟨_,_,bad,_⟩ := bindRun last <;> contradiction)
       · intro names
         try dsimp only
         cases ‹Option _root_.Surface.Expr›
         · refine RecordVisit.done ?_ ?_ ?_ ?_
           · checker_effect
           · intro _ _ clear; checker_slots
           · intro b v z run
             repeat' first
               | split at run
               | contradiction
               | (cases run; rfl)
               | (obtain ⟨_,_,note,ret⟩ := bindRun run; cases ret; exact finishTypes note)
           · intro m later; try simp only [bind_assoc,pure_bind]
             checker_index
         · first | contradiction | (refine spread ?_; solve_by_elim))))
  | _ => evalTactic (← `(tactic|
      (refine RecordVisit.before ?_ ?_ ?_ ?_ ?_
       · checker_index
       · checker_effect
       · intro _ _ clean; first | exact (Slots.step _).instGenericAt _ _ _ clean | checker_slots
       · intro b v z run
         first | exact Header.inst run | exact Header.ctor run | exact variants run
               | (cases run; exact Header.same rfl)
       intro val m inc good)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem covers (expect : Index.Good n w) :
    Covers d p.span n ts rows base (Check.structExprAt (d+1) p ts rows base w s) := by
  rw [Check.structExprAt.eq_def]
  dsimp only
  have _ih := Index.step d
  have _eff := Pass.step d
  have _slots := Slots.step d
  repeat' first | literal_step | contradiction
  done

theorem schedule {v} (run : (Check.structExprAt (d+1) p ts rows base w s).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b) (expect : Index.Good (Index.extent b) w) :
    Schedule d p.span ts rows base b z :=
  covers expect (Index.Extent.refl _) valid run

theorem traceAt {v} (run : (Check.structExprAt (d+1) p ts rows base w s).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b) (expect : Index.Good (Index.extent b) w) :
    TraceAt p.span ts rows base b z := by
  obtain ⟨_,_,_,start,keep,order,finish,_⟩ := schedule run valid expect
  exact ⟨_,_,start,keep,order.visits,finish⟩

theorem trace {v} (run : (Check.structExprAt (d+1) p ts rows base w s).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b) (expect : Index.Good (Index.extent b) w) :
    Trace ts rows base b z := by
  obtain ⟨_,_,start,keep,order,finish⟩ := traceAt run valid expect
  exact ⟨_,_,start,fun good h => keep good h,order,finish.progress,fun h => finish.safeAt trivial h⟩

end RecordVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
