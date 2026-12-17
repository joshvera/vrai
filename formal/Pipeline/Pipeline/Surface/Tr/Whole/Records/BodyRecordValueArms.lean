import Pipeline.Surface.Tr.Whole.Records.BodyRecords
import Pipeline.Surface.Tr.Whole.Records.BodyRecordProbes

/-! F0019, #440. Value-match inference can visit an arm out of order.
Keep each pattern and body at its real checker state, and restore
source indices before reading coverage or plainness. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (M St IPat V)
open BodyHistory (bindRun scopeRun)
open Front (CTy)

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

abbrev ArmRows := List (Nat × IPat × V)

variable {d n i : Nat} {b u z st : St} {xs : Arms} {s : Span} {e : SExpr}
  {want first : Option CTy} {t : CTy} {order : List Nat} {seen rows : ArmRows}
  {raw : V}

private def inputs (xs : Arms) : List (_root_.Surface.Arm × Option SExpr) :=
  xs.map (·,none)

private def candidate (d : Nat) (xs : Arms) (i : Nat) : M Bool := do
  let .mk _ body _ := (inputs xs)[i]!.1
  return !(← Check.needsContextAt d body)

private theorem chosen {indices : List Nat} {f : Nat → M Bool}
    (run : (indices.findM? f).run b = .ok (some i,u)) : i ∈ indices := by
  induction indices generalizing b with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.findM?] at run
    obtain ⟨yes,m,_,rest⟩ := bindRun run
    cases yes
    · exact .tail _ (ih rest)
    · cases rest; exact .head _

def InferenceOrder (d : Nat) (xs : Arms) (want : Option CTy) (u a : St)
    (order : List Nat) : Prop :=
  (want.isSome = true ∧ a = u ∧ order = List.range xs.length) ∨
  (want = none ∧ ∃ picked,
    ((List.range xs.length).findM? (candidate d xs)).run u = .ok (picked,a) ∧
    order = match picked with
      | none => List.range xs.length
      | some i => i :: (List.range xs.length).filter (· != i))

theorem InferenceOrder.perm (h : InferenceOrder d xs want u b order) :
    order.Perm (List.range xs.length) := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,picked,run,rfl⟩
  · exact .refl _
  cases picked with
  | none => exact .refl _
  | some _ => exact inferFirst (chosen run)

private def loopValues (d : Nat) (xs : Arms) (s : Span) (t : CTy)
    (want seed : Option CTy) (order : List Nat) (seen : ArmRows) : M V := do
  let arms := inputs xs
  let mut target := want
  let mut first := seed
  let mut out := seen
  for i in order do
    let (.mk p body _, guardExpr) := arms[i]!
    let (pv,v) ← Check.scope do
      let pv ← Check.patternAt d p t none
      if let some g := guardExpr then
        discard <| Check.exprAt d g (some .bool)
      let v ← Check.exprAt d body target
      return (pv,v)
    if target.isNone then
      first := some v.ty
      target := some (Check.siblingTy v.ty)
    out := out ++ [(i,pv,v)]
  if let some f := first then
    target := some (Check.joinSiblings f (out.map (·.2.2.ty)))
  let sorted := sourceRows xs.length out
  let unguarded := sorted.filter fun row => arms[row.1]!.2.isNone
  Check.exhaustive t (unguarded.map (·.2.1)) s
  let some rt := target | Check.err s "a `match` needs an arm"
  return { ty := rt, plain := (sorted.head?.map (·.2.2.plain)).getD .none }

private theorem orderRun
    (run : (Check.exprBodyAt (d+1) (.mk (.match_ e xs) s) want).run b = .ok (raw,z)) :
    ∃ v u a order, (Check.exprAt d e none).run b = .ok (v,u) ∧
      InferenceOrder d xs want u a order ∧
      (loopValues d xs s v.ty want none order []).run a = .ok (raw,z) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨v,u,expr,rest⟩ := bindRun run
  cases want with
  | some w =>
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte,pure_bind,List.length_map] at rest
    exact ⟨v,u,u,_,expr,.inl ⟨rfl,rfl,rfl⟩,rest⟩
  | none =>
    simp only [Option.isNone_none,↓reduceIte,List.length_map,bind_assoc] at rest
    obtain ⟨picked,a,probe,later⟩ := bindRun rest
    cases picked <;> try simp only [pure_bind] at later
    case none => exact ⟨v,u,a,_,expr,.inr ⟨rfl,none,probe,rfl⟩,later⟩
    case some i => exact ⟨v,u,a,_,expr,.inr ⟨rfl,some i,probe,rfl⟩,later⟩

/-- Each tail starts after leaving the preceding arm's scope. The first
inferred value sets the expectation for all following siblings. -/
inductive ValueRuns (d : Nat) (xs : Arms) (t : CTy) :
    St → Option CTy → List Nat → ArmRows → St → Prop where
  | done {b w} : ValueRuns d xs t b w [] [] b
  | cons {b w i p body sp a pat m v y next order rows finish}
      (source : xs[i]? = some (.mk p body sp))
      (enter : Check.enter.run b = .ok ((),a))
      (pattern : (Check.patternAt d p t none).run a = .ok (pat,m))
      (child : (Check.exprAt d body w).run m = .ok (v,y))
      (leave : Check.leave.run y = .ok ((),next))
      (later : ValueRuns d xs t next (w.orElse fun _ => some (Check.siblingTy v.ty))
        order rows finish) :
      ValueRuns d xs t b w (i :: order) ((i,pat,v) :: rows) finish

theorem ValueRuns.indices (h : ValueRuns d xs t b want order rows z) :
    rows.map Prod.fst = order := by
  induction h with
  | done => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg (_ :: ·) ih

def joined (want first : Option CTy) (rows : ArmRows) : Option CTy :=
  match first with
  | some f => some (Check.joinSiblings f (rows.map (·.2.2.ty)))
  | none => want

def seed (want first : Option CTy) (rows : ArmRows) :=
  if want.isNone then (rows.head?.map (·.2.2.ty)).orElse fun _ => first else first

def covered (xs : Arms) (rows : ArmRows) : List IPat :=
  ((sourceRows xs.length rows).filter fun row => (inputs xs)[row.1]!.2.isNone).map (·.2.1)

private theorem loopRun (bounds : ∀ i ∈ order, i < xs.length)
    (run : (loopValues d xs s t want first order seen).run b = .ok (raw,z)) :
    ∃ rows finish, ValueRuns d xs t b want order rows finish ∧
      (Check.exhaustive t (covered xs (seen ++ rows)) s).run finish = .ok ((),z) ∧
      joined want (seed want first rows) (seen ++ rows) = some raw.ty ∧
      raw.plain = ((sourceRows xs.length (seen ++ rows)).head?.map (·.2.2.plain)).getD .none := by
  induction order generalizing b want first seen with
  | nil =>
    cases first <;> cases want <;>
      simp only [loopValues,List.forIn_nil,pure_bind] at run
    all_goals
      obtain ⟨_,finish,check,done⟩ := bindRun run
      cases done
      refine ⟨[],_,.done,?_⟩
      rw [List.append_nil]
      exact ⟨check,rfl,rfl⟩
  | cons i order ih =>
    obtain ⟨lt,tail⟩ := List.forall_mem_cons.mp bounds
    have hit := List.getElem?_eq_getElem lt
    generalize eq : xs[i] = arm at hit
    obtain ⟨p,body,sp⟩ := arm
    have read : (inputs xs)[i]! = (.mk p body sp,none) := by
      rw [getElem!_pos _ _ (by simp [inputs,lt])]
      simp only [inputs,List.getElem_map,eq]
    simp only [loopValues,List.forIn_cons,read,bind_assoc,pure_bind] at run
    obtain ⟨⟨_,_⟩,next,head,later⟩ := bindRun run
    obtain ⟨a,y,enter,inside,leave⟩ := scopeRun head
    obtain ⟨pat,m,pattern,branch⟩ := bindRun inside
    obtain ⟨v,_,expr,last⟩ := bindRun branch
    cases last
    cases want with
    | none =>
      simp only [Option.isNone_none,↓reduceIte,pure_bind] at later
      obtain ⟨rs,finish,trace,check,ty,plain⟩ :=
        ih (b := next) (want := some (Check.siblingTy v.ty)) (first := some v.ty)
          (seen := seen ++ [(i,pat,v)]) tail later
      rw [List.append_assoc] at check ty plain
      exact ⟨(i,pat,v)::rs,finish,.cons hit enter pattern expr leave trace,check,ty,plain⟩
    | some w =>
      simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte,pure_bind] at later
      obtain ⟨rs,finish,trace,check,ty,plain⟩ :=
        ih (b := next) (want := some w) (first := first)
          (seen := seen ++ [(i,pat,v)]) tail later
      rw [List.append_assoc] at check ty plain
      exact ⟨(i,pat,v)::rs,finish,.cons hit enter pattern expr leave trace,check,ty,plain⟩

/-- Inversion at the recorded value visit, before expectedV can coerce
the match result. Coverage and the join use different row orders. -/
theorem valueMatch {rs : BodyLimits.RequestRoots st} {Γ : TyEnv} {c : Cx}
    {result : V} {τ : Ty} {after : St}
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after n Γ c τ) :
    ∃ v u a order rows finish, (Check.exprAt d e none).run b = .ok (v,u) ∧
      InferenceOrder d xs want u a order ∧ ValueRuns d xs v.ty a want order rows finish ∧
      (Check.exhaustive v.ty (covered xs rows) s).run finish = .ok ((),z) ∧
      joined want (seed want none rows) rows = some raw.ty ∧
      raw.plain = ((sourceRows xs.length rows).head?.map (·.2.2.plain)).getD .none := by
  obtain ⟨v,u,a,order,expr,chosen,run⟩ := orderRun visit.body
  obtain ⟨rs,finish,trace,check,ty,plain⟩ :=
    loopRun (fun _ mem => List.mem_range.mp (chosen.perm.mem_iff.mp mem)) run
  exact ⟨v,u,a,order,rs,finish,expr,chosen,trace,check,ty,plain⟩

private theorem rowRun {pat : IPat} {v : V}
    (runs : ValueRuns d xs t b want order rows z) (mem : (i,pat,v) ∈ rows) :
    ∃ p body sp q a m w y, xs[i]? = some (.mk p body sp) ∧
      Check.enter.run q = .ok ((),a) ∧
      (Check.patternAt d p t none).run a = .ok (pat,m) ∧
      (Check.exprAt d body w).run m = .ok (v,y) := by
  induction runs with
  | done => contradiction
  | cons hit enter pattern child leave later ih =>
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact ⟨_,_,_,_,_,_,_,_,hit,enter,pattern,child⟩
    exact ih mem

/-- Find the exact pattern and body which supply the restored row.
The child's expectation is the one in force at its checker visit. -/
theorem ValueRuns.source {a : St} {p : Pattern} {body : SExpr} {sp : Span}
    (picked : InferenceOrder d xs want u a order)
    (runs : ValueRuns d xs t a want order rows z)
    (pos : xs[i]? = some (.mk p body sp)) :
    ∃ pat v q entry m w y, (sourceRows xs.length rows)[i]? = some (i,pat,v) ∧
      Check.enter.run q = .ok ((),entry) ∧
      (Check.patternAt d p t none).run entry = .ok (pat,m) ∧
      (Check.exprAt d body w).run m = .ok (v,y) := by
  have perm : (rows.map Prod.fst).Perm (List.range xs.length) := by
    rw [runs.indices]; exact picked.perm
  obtain ⟨⟨pat,v⟩,hit,mem⟩ := sourceRowAt perm (List.getElem?_eq_some_iff.mp pos).choose
  obtain ⟨_,_,_,q,entry,m,w,y,same,enter,pattern,child⟩ := rowRun runs mem
  rw [pos] at same; cases same
  exact ⟨pat,v,q,entry,m,w,y,hit,enter,pattern,child⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
