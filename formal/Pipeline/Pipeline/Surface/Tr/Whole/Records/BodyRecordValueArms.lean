import Pipeline.Surface.Tr.Whole.Records.BodyExprCases
import Pipeline.Surface.Tr.Whole.Records.BodyRecordProbes
import Pipeline.Surface.Tr.Whole.Records.CheckerIndexQueries
import Pipeline.Surface.Tr.Whole.Records.CheckerQueries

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

private def candidate (xs : Arms) (i : Nat) : M Bool := do
  let .mk _ body _ := (inputs xs)[i]!.1
  return !(← Check.needsContext body)

private theorem chosen {indices : List Nat} {f : Nat → M Bool}
    (run : (indices.findM? f).run b = .ok (some i,u)) : i ∈ indices := by
  induction indices generalizing b with
  | nil => rw [List.findM?] at run; cases run
  | cons x xs ih =>
    rw [List.findM?] at run
    obtain ⟨yes,m,_,rest⟩ := bindRun run
    cases yes
    · exact .tail _ (ih rest)
    · cases rest; exact .head _

def InferenceOrder (xs : Arms) (want : Option CTy) (u a : St)
    (order : List Nat) : Prop :=
  (want.isSome = true ∧ a = u ∧ order = List.range xs.length) ∨
  (want = none ∧ ∃ picked,
    ((List.range xs.length).findM? (candidate xs)).run u = .ok (picked,a) ∧
    order = match picked with
      | none => List.range xs.length
      | some i => i :: (List.range xs.length).filter (· != i))

theorem InferenceOrder.perm (h : InferenceOrder xs want u b order) :
    order.Perm (List.range xs.length) := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,picked,run,rfl⟩
  · exact .refl _
  cases picked with
  | none => exact .refl _
  | some _ => exact inferFirst (chosen run)

def armCandidate (xs : Arms) (i : Nat) : M Bool := do
  let .mk _ body _ := xs[i]!
  return !(← Check.needsContext body)

/-- The checker wraps each source arm with an absent guard. On
in-range indices this makes exactly the same needsContext probes as
the value pattern path, even if the first usable body comes later. -/
theorem InferenceOrder.probes (picked : InferenceOrder xs none u b order) :
    ∃ seed, ((List.range xs.length).findM? (armCandidate xs)).run u = .ok (seed,b) ∧
      order = match seed with
        | none => List.range xs.length
        | some i => i :: (List.range xs.length).filter (· != i) := by
  rcases picked with ⟨bad,_⟩ | ⟨_,seed,run,eq⟩
  · contradiction
  refine ⟨seed,?_,eq⟩
  suffices same : ∀ is : List Nat, (∀ i ∈ is, i < xs.length) →
      is.findM? (candidate xs) = is.findM? (armCandidate xs) by
    rw [← same _ (fun _ h => List.mem_range.mp h)]
    exact run
  intro is
  induction is with
  | nil => intro; rfl
  | cons i is ih =>
    intro bounds
    obtain ⟨lt,rest⟩ := List.forall_mem_cons.mp bounds
    have item : (inputs xs)[i]!.1 = xs[i]! := by
      rw [getElem!_pos _ _ (by simp [inputs,lt]),getElem!_pos xs i lt]
      simp only [inputs,List.getElem_map]
    rw [List.findM?,List.findM?,ih rest]
    simp only [candidate,armCandidate,item]

open BodyHistory.Index (extent Extent)

private theorem ctorQuery {p : _root_.Surface.Path} {flag}
    (run : (Check.usedCtorPath p).run b = .ok (flag,u)) : u = b := by
  unfold Check.usedCtorPath at run
  split at run
  · unfold Check.usedCtor Check.lookup at run
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
    cases run; rfl
  · cases run; rfl

private theorem contextQuery {flag} (run : (Check.needsContextAt d e).run b = .ok (flag,u)) :
    u = b := by
  induction d generalizing e b flag u with
  | zero => rw [Check.needsContextAt.eq_def] at run; contradiction
  | succ d ih =>
    have all : ∀ {es : List SExpr} {b u : St} {flag},
        (es.allM (Check.needsContextAt d)).run b = .ok (flag,u) → u = b := by
      intro es
      induction es with
      | nil => intro b u flag h; cases h; rfl
      | cons e es later =>
        intro b u flag h
        rw [List.allM_cons] at h
        obtain ⟨yes,m,test,rest⟩ := bindRun h
        have eq := ih test
        subst m
        cases yes
        · cases rest; rfl
        exact later rest
    rw [Check.needsContextAt.eq_def] at run
    dsimp only at run
    repeat' first
      | exact ih run
      | exact all run
      | exact ctorQuery run
      | solve | cases run; rfl
      | split at run
    · obtain ⟨_,_,test,done⟩ := bindRun run
      cases done
      exact ctorQuery test
    · obtain ⟨_,_,left,rest⟩ := bindRun run
      obtain ⟨_,_,right,done⟩ := bindRun rest
      cases done
      exact (ih right).trans (ih left)

/-- Choosing an inference seed reads the current scope and constructor
registry. Every successful probe leaves the entire state unchanged. -/
theorem InferenceOrder.state (h : InferenceOrder xs want u b order) : b = u := by
  rcases h with ⟨_,eq,_⟩ | ⟨_,picked,run,_⟩
  · exact eq
  generalize List.range xs.length = indices at run
  induction indices generalizing u with
  | nil => rw [List.findM?] at run; cases run; rfl
  | cons i rest ih =>
    rw [List.findM?] at run
    obtain ⟨yes,m,probe,later⟩ := bindRun run
    unfold candidate at probe
    generalize (inputs xs)[i]!.1 = arm at probe
    obtain ⟨p,body,sp⟩ := arm
    obtain ⟨flag,_,checked,done⟩ := bindRun probe
    cases done
    have same := contextQuery checked
    subst m
    cases flag
    · cases later; rfl
    exact ih later

theorem InferenceOrder.bounds (h : InferenceOrder xs want u b order)
    (valid : BodyHistory.Index.State (extent u) u) :
    extent u ≤ extent b ∧ BodyHistory.Index.State (extent b) b ∧ b.cur = u.cur := by
  rw [h.state]
  exact ⟨Extent.refl _,valid,rfl⟩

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
      InferenceOrder xs want u a order ∧
      (loopValues d xs s v.ty want none order []).run a = .ok (raw,z) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨v,u,expr,rest⟩ := bindRun run
  cases want with
  | some w =>
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte,List.length_map] at rest
    exact ⟨v,u,u,_,expr,.inl ⟨rfl,rfl,rfl⟩,rest⟩
  | none =>
    simp only [Option.isNone_none,↓reduceIte,List.length_map] at rest
    obtain ⟨picked,a,probe,later⟩ := bindRun rest
    cases picked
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
    all_goals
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
    simp only [loopValues,List.forIn_cons,read,bind_assoc] at run
    obtain ⟨⟨pat,v⟩,next,head,later⟩ := bindRun run
    obtain ⟨a,y,enter,inside,leave⟩ := scopeRun head
    obtain ⟨_,m,pattern,branch⟩ := bindRun inside
    obtain ⟨_,_,expr,last⟩ := bindRun branch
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

/-- Follow the checker even for nested matches whose containing
expression is still being checked. -/
theorem valueMatchTrace
    (checked : (Check.exprBodyAt (d+1) (.mk (.match_ e xs) s) want).run b = .ok (raw,z)) :
    ∃ v u a order rows finish, (Check.exprAt d e none).run b = .ok (v,u) ∧
      InferenceOrder xs want u a order ∧ ValueRuns d xs v.ty a want order rows finish ∧
      (Check.exhaustive v.ty (covered xs rows) s).run finish = .ok ((),z) ∧
      joined want (seed want none rows) rows = some raw.ty ∧
      raw.plain = ((sourceRows xs.length rows).head?.map (·.2.2.plain)).getD .none := by
  obtain ⟨v,u,a,order,expr,chosen,run⟩ := orderRun checked
  obtain ⟨rs,finish,trace,check,ty,plain⟩ :=
    loopRun (fun _ mem => List.mem_range.mp (chosen.perm.mem_iff.mp mem)) run
  exact ⟨v,u,a,order,rs,finish,expr,chosen,trace,check,ty,plain⟩

/-- Inversion at the recorded value visit, before expectedV can coerce
the match result. Coverage and the join use different row orders. -/
theorem valueMatch {rs : BodyLimits.RequestRoots st} {Γ : TyEnv} {c : Cx}
    {result : V} {τ : Ty} {after : St}
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after n Γ c τ) :
    ∃ v u a order rows finish, (Check.exprAt d e none).run b = .ok (v,u) ∧
      InferenceOrder xs want u a order ∧ ValueRuns d xs v.ty a want order rows finish ∧
      (Check.exhaustive v.ty (covered xs rows) s).run finish = .ok ((),z) ∧
      joined want (seed want none rows) rows = some raw.ty ∧
      raw.plain = ((sourceRows xs.length rows).head?.map (·.2.2.plain)).getD .none :=
  valueMatchTrace visit.body

/-- The state and expectation immediately before entering source arm i.
The prefix follows inference order, even when its first index is nonzero. -/
inductive BeforeRow (d : Nat) (xs : Arms) (t : CTy) (i : Nat) (q : St) (target : Option CTy) :
    St → Option CTy → List Nat → Prop where
  | here {rest} : BeforeRow d xs t i q target q target (i :: rest)
  | next {b w j p body sp a pat m v y nextState rest}
      (source : xs[j]? = some (.mk p body sp))
      (enter : Check.enter.run b = .ok ((),a))
      (pattern : (Check.patternAt d p t none).run a = .ok (pat,m))
      (child : (Check.exprAt d body w).run m = .ok (v,y))
      (leave : Check.leave.run y = .ok ((),nextState))
      (later : BeforeRow d xs t i q target nextState
        (w.orElse fun _ => some (Check.siblingTy v.ty)) rest) :
      BeforeRow d xs t i q target b w (j :: rest)

private theorem rowRun {pat : IPat} {v : V}
    (runs : ValueRuns d xs t b want order rows z) (mem : (i,pat,v) ∈ rows) :
    ∃ p body sp q a m w y, xs[i]? = some (.mk p body sp) ∧
      BeforeRow d xs t i q w b want order ∧
      Check.enter.run q = .ok ((),a) ∧
      (Check.patternAt d p t none).run a = .ok (pat,m) ∧
      (Check.exprAt d body w).run m = .ok (v,y) := by
  induction runs with
  | done => contradiction
  | cons hit enter pattern child leave later ih =>
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact ⟨_,_,_,_,_,_,_,_,hit,.here,enter,pattern,child⟩
    obtain ⟨p,body,sp,q,a,m,w,y,index,prior,entry,check,expr⟩ := ih mem
    exact ⟨p,body,sp,q,a,m,w,y,index,.next hit enter pattern child leave prior,entry,check,expr⟩

/-- Find the exact pattern and body which supply the restored row.
The child's expectation is the one in force at its checker visit. -/
theorem ValueRuns.source {a : St} {p : Pattern} {body : SExpr} {sp : Span}
    (picked : InferenceOrder xs want u a order)
    (runs : ValueRuns d xs t a want order rows z)
    (pos : xs[i]? = some (.mk p body sp)) :
    ∃ pat v q entry m w y, (sourceRows xs.length rows)[i]? = some (i,pat,v) ∧
      BeforeRow d xs t i q w a want order ∧ Check.enter.run q = .ok ((),entry) ∧
      (Check.patternAt d p t none).run entry = .ok (pat,m) ∧
      (Check.exprAt d body w).run m = .ok (v,y) := by
  have perm : (rows.map Prod.fst).Perm (List.range xs.length) := by
    rw [runs.indices]; exact picked.perm
  obtain ⟨⟨pat,v⟩,hit,mem⟩ := sourceRowAt perm (List.getElem?_eq_some_iff.mp pos).choose
  obtain ⟨_,_,_,q,entry,m,w,y,same,prior,enter,pattern,child⟩ := rowRun runs mem
  rw [pos] at same; cases same
  exact ⟨pat,v,q,entry,m,w,y,hit,prior,enter,pattern,child⟩

open Front (lay layAll layDepth)

/-- The sibling rule only widens Nat to Int. Traverse tuple cells
at their own layout depth, including empty and nested products. -/
private theorem siblingLayouts (st : St) (n : Nat) :
    (∀ a, lay st n (Check.siblingTy a) = lay st n a) ∧
    (∀ as_ : List CTy, layAll st n (as_.map Check.siblingTy) = layAll st n as_) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨single,many⟩ := ih
    constructor
    · intro a
      cases a <;> simp only [Check.siblingTy,lay,single,many]
    · intro as_
      cases as_ with
      | nil => rfl
      | cons a as_ => rw [List.map_cons,layAll,layAll,single,many]

private theorem expectedRows {target : CTy} (runs : ValueRuns d xs t b want order rows z)
    (known : want = some target) :
    ∀ row ∈ rows, lay st n row.2.2.ty = lay st n target := by
  induction runs with
  | done => simp
  | cons source enter pattern child leave later ih =>
    cases known
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr child
    exact List.forall_mem_cons.mpr ⟨trace.expectedLayout,ih rfl⟩

/-- Whether the checker retains the first type or widens it, every
completed branch has that same target layout. -/
theorem ValueRuns.layout {target : CTy}
    (runs : ValueRuns d xs t b want order rows z)
    (result : joined want (seed want none rows) rows = some target) :
    ∀ row ∈ rows, lay st n row.2.2.ty = lay st n target := by
  cases want with
  | some w =>
    change some w = some target at result
    exact expectedRows runs result
  | none =>
    cases rows with
    | nil => simp
    | cons row rs =>
      obtain ⟨i,pat,v⟩ := row
      change some (Check.joinSiblings v.ty (((i,pat,v)::rs).map (·.2.2.ty))) = some target at result
      have same : lay st n target = lay st n v.ty := by
        rw [← Option.some.inj result,Check.joinSiblings]
        split
        · rfl
        · exact (siblingLayouts st n).1 _
      rw [same]
      refine List.forall_mem_cons.mpr ⟨rfl,?_⟩
      intro row mem
      cases runs with
      | cons _ _ _ _ _ later =>
        exact (expectedRows (st := st) (n := n) (target := Check.siblingTy v.ty)
          later rfl row mem).trans ((siblingLayouts st n).1 _)

/-- At a source position, the scoped expression has the layout of
the recorded match, including any outer expected-value conversion. -/
theorem valueArmLayout {rs : BodyLimits.RequestRoots st} {Γ : TyEnv} {c : Cx}
    {result : V} {τ : Ty} {after : St} {p : Pattern} {body : SExpr} {sp : Span}
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after n Γ c τ)
    (pos : xs[i]? = some (.mk p body sp)) :
    ∃ v u start order rows finish q a pat m w r y, (Check.exprAt d e none).run b = .ok (v,u) ∧
      InferenceOrder xs want u start order ∧ ValueRuns d xs v.ty start want order rows finish ∧
      (Check.exhaustive v.ty (covered xs rows) s).run finish = .ok ((),z) ∧
      (sourceRows xs.length rows)[i]? = some (i,pat,r) ∧
      BeforeRow d xs v.ty i q w start want order ∧
      Check.enter.run q = .ok ((),a) ∧
      (Check.patternAt d p v.ty none).run a = .ok (pat,m) ∧
      (Check.exprAt d body w).run m = .ok (r,y) ∧ lay st layDepth r.ty = some τ := by
  obtain ⟨v,u,start,order,rows,finish,expr,picked,runs,cover,join,_⟩ := valueMatch visit
  obtain ⟨pat,r,q,a,m,w,y,found,prior,enter,pattern,child⟩ := runs.source picked pos
  obtain ⟨_,_,read⟩ := List.mem_filterMap.mp (List.mem_of_getElem? found)
  have row := List.mem_of_find?_eq_some read
  have intrinsic : lay st layDepth raw.ty = some τ := by
    obtain ⟨j,_,_,depth,trace⟩ := BodyExpr.traceExpr visit.effective
    have eq := Nat.succ.inj (Nat.succ.inj depth)
    subst j
    have same := trace.body
    rw [visit.body] at same
    cases same
    exact trace.intrinsicLayout.trans visit.layout
  exact ⟨v,u,start,order,rows,finish,q,a,pat,m,w,r,y,expr,picked,runs,cover,found,prior,enter,pattern,child,
    (runs.layout join _ row).trans intrinsic⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
