import Pipeline.Surface.Tr.Whole.Records.BodyExprPairs

/-! F0019, #440. A match may check an arm out of order. Keep its index
and the scopes in checker order, then restore source order for coverage. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V IPat)
open BodyHistory (bindRun scopeRun)

abbrev ArmRow := Nat × IPat × V

def armBody : Arm → SExpr | .mk _ e _ => e

def armPattern : Arm → _root_.Surface.Pattern | .mk p _ _ => p

def armProbe (arms : List Arm) : Check.M (Option Nat) :=
  (List.range arms.length).findM? fun i => do return !(← Check.needsContext (armBody arms[i]!))

def armOrder (arms : List Arm) (b : St) (w : Option Check.Ty) (order : List Nat) : Prop :=
  let source := List.range arms.length
  (order = source ∧ (w ≠ none ∨ (armProbe arms).run b = .ok (none,b))) ∨
  ∃ i, w = none ∧ (armProbe arms).run b = .ok (some i,b) ∧
    order = i :: source.filter (· != i)

/-- No padding from getElem! can enter the schedule, and each index
occurs once even when several bodies are syntactically identical. -/
theorem armOrder.perm {arms b w order} (h : armOrder arms b w order) :
    order.Perm (List.range arms.length) := by
  rcases h with ⟨rfl,_⟩ | ⟨i,_,pick,rfl⟩
  · exact .refl _
  have mem := (contextIndexRun (fun j => armBody arms[j]!) pick).2 i rfl
  rw [← List.nodup_range.erase_eq_filter]
  exact (List.perm_cons_erase mem).symm

/-- Each branch starts in a new checker scope. The pattern supplies
the body's input state, and leave supplies the next arm's input. -/
inductive ArmSteps (d : Nat) (arms : List Arm) (input target : Check.Ty) :
    St → List Nat → Option Check.Ty → St → List ArmRow → Prop where
  | nil {b w} : ArmSteps d arms input target b [] w b []
  | cons {b a u m n z i is w pat y rows}
      (entered : Check.enter.run b = .ok ((),a))
      (pattern : (Check.patternAt d (armPattern arms[i]!) input none).run a = .ok (pat,u))
      (checked : (Check.exprAt d (armBody arms[i]!) w).run u = .ok (y,m))
      (left : Check.leave.run m = .ok ((),n))
      (layout : LayoutEq y.ty target)
      (tail : ArmSteps d arms input target n is (some (inferred w y)) z rows) :
      ArmSteps d arms input target b (i::is) w z ((i,pat,y)::rows)

def sourceRows (arms : List Arm) (rows : List ArmRow) : List ArmRow :=
  (List.range arms.length).filterMap fun i => rows.find? (·.1 == i)

def ArmSchedule (d : Nat) (arms : List Arm) (input : Check.Ty) (sp : Span)
    (b : St) (w : Option Check.Ty) (v : V) (z : St) : Prop :=
  ∃ order rows a, armOrder arms b w order ∧ ArmSteps d arms input v.ty b order w a rows ∧
    (Check.exhaustive input ((sourceRows arms rows).map (·.2.1)) sp).run a = .ok ((),z) ∧
    v.plain = ((sourceRows arms rows).head?.map (·.2.2.plain)).getD .none

variable {d i : Nat} {arms : List Arm} {input : Check.Ty} {sp : Span} {b z : St}
  {w first : Option Check.Ty} {v : V} {indices : List Nat} {out : List ArmRow}

private def armLoop (d : Nat) (arms : List Arm) (input : Check.Ty) (sp : Span)
    (indices : List Nat) (w first : Option Check.Ty) (out : List ArmRow) : Check.M V := do
  let mut t := w
  let mut first := first
  let mut out := out
  for i in indices do
    let .mk pat body _ := arms[i]!
    let (pv, bvv) ← Check.scope do
      let pv ← Check.patternAt d pat input none
      let bvv ← Check.exprAt d body t
      return (pv, bvv)
    if t.isNone then
      first := some bvv.ty
      t := some (Check.siblingTy bvv.ty)
    out := out ++ [(i, pv, bvv)]
  if let some f := first then
    t := some (Check.joinSiblings f (out.map (·.2.2.ty)))
  let sorted := sourceRows arms out
  Check.exhaustive input (sorted.map (·.2.1)) sp
  let some rt := t | Check.err sp "a `match` needs an arm"
  return { ty := rt, plain := (sorted.head?.map (·.2.2.plain)).getD .none }

private theorem armCons
    (run : (armLoop d arms input sp (i::indices) w first out).run b = .ok (v,z)) :
    ∃ a u m n pat y, Check.enter.run b = .ok ((),a) ∧
      (Check.patternAt d (armPattern arms[i]!) input none).run a = .ok (pat,u) ∧
      (Check.exprAt d (armBody arms[i]!) w).run u = .ok (y,m) ∧
      Check.leave.run m = .ok ((),n) ∧
      (armLoop d arms input sp indices (some (inferred w y))
        (if w.isNone then some y.ty else first) (out ++ [(i,pat,y)])).run n = .ok (v,z) := by
  unfold armLoop at *
  cases eq : arms[i]! with
  | mk p e s =>
    simp only [List.forIn_cons,eq,bind_assoc] at run
    obtain ⟨⟨pat,y⟩,n,one,tail⟩ := bindRun run
    obtain ⟨a,m,entered,both,left⟩ := scopeRun one
    obtain ⟨_,u,test,body⟩ := bindRun both
    obtain ⟨_,_,checked,ret⟩ := bindRun body
    cases ret
    exact ⟨a,u,m,n,pat,y,entered,test,checked,left,by
      cases w <;> simp only [Option.isNone_none,Option.isNone_some,Bool.false_eq_true,
        ↓reduceIte,pure_bind] at tail <;> exact tail⟩

private theorem checkedArms
    (seed : ∀ f, first = some f → w = some (Check.siblingTy f))
    (run : (armLoop d arms input sp indices w first out).run b = .ok (v,z)) :
    (∀ t, w = some t → LayoutEq t v.ty) ∧
    ∃ rows a, ArmSteps d arms input v.ty b indices w a rows ∧
      (Check.exhaustive input ((sourceRows arms (out ++ rows)).map (·.2.1)) sp).run a =
        .ok ((),z) ∧
      v.plain = ((sourceRows arms (out ++ rows)).head?.map (·.2.2.plain)).getD .none := by
  induction indices generalizing b w first out with
  | nil =>
    simp only [armLoop,List.forIn_nil,pure_bind] at run
    cases first with
    | none =>
      obtain ⟨⟨⟩,_,cover,ret⟩ := bindRun run
      cases w with
      | none => contradiction
      | some t =>
        cases ret
        exact ⟨by intro t eq; cases eq; exact fun _ _ => rfl,
          [],b,.nil,by simpa using cover,by simp⟩
    | some f =>
      cases seed f rfl
      obtain ⟨⟨⟩,_,cover,ret⟩ := bindRun run
      cases ret
      refine ⟨?_,[],b,.nil,by simpa using cover,by simp⟩
      intro t eq
      cases eq
      exact fun _ _ => siblingLayout.trans joinLayout.symm
  | cons i is ih =>
    obtain ⟨a,u,m,n,p,y,entered,test,checked,left,tail⟩ := armCons run
    have next : ∀ f, (if w.isNone then some y.ty else first) = some f →
        some (inferred w y) = some (Check.siblingTy f) := by
      cases w with
      | none => intro f h; cases h; rfl
      | some t => exact fun f h => seed f h
    obtain ⟨same,rows,last,rest,cover,plain⟩ := ih next tail
    have layout := same _ rfl
    refine ⟨?_,(i,p,y)::rows,last,.cons entered test checked left
      (fun st k => (inferredLayout checked st k).trans (layout st k)) rest,?_⟩
    · intro t eq
      subst w
      exact layout
    · simpa only [List.append_assoc,List.singleton_append] using And.intro cover plain

theorem matchRun {x : SExpr}
    (run : (Check.exprBodyAt (d+1) (.mk (.match_ x arms) sp) w).run b = .ok (v,z)) :
    ∃ y a, (Check.exprAt d x none).run b = .ok (y,a) ∧ ArmSchedule d arms y.ty sp a w v z := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨y,a,scrut,rest⟩ := bindRun run
  refine ⟨y,a,scrut,?_⟩
  have schedule {indices} (order : armOrder arms a w indices)
      (loop : (armLoop d arms y.ty sp indices w none []).run a = .ok (v,z)) :
      ArmSchedule d arms y.ty sp a w v z := by
    obtain ⟨_,rows,last,steps,cover,plain⟩ := checkedArms (by simp) loop
    exact ⟨indices,rows,last,order,steps,cover,plain⟩
  cases w with
  | some t =>
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte] at rest
    exact schedule (.inl ⟨rfl,.inl (by simp)⟩) rest
  | none =>
    simp only [Option.isNone_none,↓reduceIte] at rest
    obtain ⟨choice,u,pick,loop⟩ := bindRun rest
    have same : armProbe arms = ((List.range arms.length).findM? fun i => do
        let .mk _ body _ := arms[i]!
        return !(← Check.needsContext body)) := by
      unfold armProbe
      congr 1
      funext i
      cases arms[i]! <;> rfl
    have probe : (armProbe arms).run a = .ok (choice,u) := same.symm ▸ pick
    cases (contextIndexRun (fun j => armBody arms[j]!) probe).1
    cases choice with
    | none =>
      exact schedule (.inl ⟨rfl,.inr probe⟩) loop
    | some i =>
      exact schedule (.inr ⟨i,rfl,probe,rfl⟩) loop

theorem ArmSteps.rowIndices {ty rows}
    (steps : ArmSteps d arms input ty b indices w z rows) : rows.map Prod.fst = indices := by
  induction steps with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg (_ :: ·) ih

/-- The rows handed to exhaustiveness have exactly the source indices,
regardless of which arm provided the inferred type. -/
theorem sourceRows_indices {rows ty} (order : armOrder arms b w indices)
    (steps : ArmSteps d arms input ty b indices w z rows) :
    (sourceRows arms rows).map Prod.fst = List.range arms.length := by
  have perm : (rows.map Prod.fst).Perm (List.range arms.length) := by
    rw [steps.rowIndices]
    exact order.perm
  unfold sourceRows
  suffices ∀ is : List Nat, (∀ i ∈ is, i ∈ rows.map Prod.fst) →
      (is.filterMap fun i => rows.find? (·.1 == i)).map Prod.fst = is from
    this _ (fun _ h => perm.mem_iff.mpr h)
  intro is
  induction is with
  | nil => intro; rfl
  | cons i is ih =>
    intro present
    obtain ⟨row,mem,hit⟩ := List.mem_map.mp (present i List.mem_cons_self)
    have found : (rows.find? (·.1 == i)).isSome := List.find?_isSome.mpr ⟨row,mem,by simp [hit]⟩
    obtain ⟨r,eq⟩ := Option.isSome_iff_exists.mp found
    have index : r.1 = i := by simpa using (List.find?_some eq)
    simp only [List.filterMap_cons,eq,List.map_cons,index,ih (fun j h => present j (.tail _ h))]

/-- Retrieve an actual scoped check in source order. The full schedule
retains the prefix and suffix states across which this visit occurs. -/
theorem ArmSchedule.atIndex (h : ArmSchedule d arms input sp b w v z) (bound : i < arms.length) :
    ∃ s a u m n pat y hint, Check.enter.run s = .ok ((),a) ∧
      (Check.patternAt d (armPattern arms[i]!) input none).run a = .ok (pat,u) ∧
      (Check.exprAt d (armBody arms[i]!) hint).run u = .ok (y,m) ∧
      Check.leave.run m = .ok ((),n) ∧ LayoutEq y.ty v.ty := by
  obtain ⟨order,rows,last,orderEq,steps,done⟩ := h
  have mem := orderEq.perm.mem_iff.mpr (List.mem_range.mpr bound)
  clear orderEq done
  induction steps with
  | nil => contradiction
  | cons entered test checked left layout _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,_,_,_,_,_,_,_,entered,test,checked,left,layout⟩
    · exact ih rest

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
