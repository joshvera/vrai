import Pipeline.Surface.Tr.Whole.Records.BodyArmRecorded

/-! F0019, #440. Value matches can check a later arm first to infer the
sibling type. Visit each source index in the actual inference order. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M IPat V)
open BodyHistory
open BodyHistory.Index (Good Bound)
open BodyHistory.Pass (Tables)
namespace ValueArms

variable {c : BodyLimits.ScanCx} {d : Nat} {xs : List Arm} {b z : St}
  {t : Check.Ty} {want : Option Check.Ty} {x : Expr} {s : Span} {v : V}

abbrev Inputs := List (Arm × Option Expr)
private abbrev Acc := Option Check.Ty × Option Check.Ty × List (Nat × IPat × V)

def plain (xs : List Arm) : Inputs := xs.map (·,none)

def infer (arms : Inputs) (i : Nat) : M Bool := do
  let .mk _ body _ := arms[i]!.1
  return !(← Check.needsContext body)

private def loop (d : Nat) (t : Check.Ty) (arms : Inputs) (order : List Nat) (a : Acc) : M Acc :=
  forIn order a fun i acc => do
    let (.mk pat body _,guardExpr) := arms[i]!
    let (pv,bvv) ← Check.scope do
      let pv ← Check.patternAt d pat t none
      if let some g := guardExpr then
        discard <| Check.exprAt d g (some .bool)
      let bvv ← Check.exprAt d body acc.1
      return (pv,bvv)
    let out := acc.2.2 ++ [(i,pv,bvv)]
    if acc.1.isNone then
      return .yield (some (Check.siblingTy bvv.ty),some bvv.ty,out)
    else return .yield (acc.1,acc.2.1,out)

private theorem search {armList : Inputs} {is : List Nat} {found}
    (run : (is.findM? (infer armList)).run b = .ok (found,z))
    (state : Index.State (Index.extent b) b) :
    (∀ i, found = some i → i ∈ is) ∧ Index.extent b ≤ Index.extent z ∧
      Index.State (Index.extent z) z ∧ z.cur = b.cur ∧ Tables b z := by
  induction is generalizing b with
  | nil =>
    cases run
    exact ⟨by intro _ eq; contradiction, Index.Extent.refl _, state,rfl,.refl _⟩
  | cons i is ih =>
    rw [List.findM?] at run
    obtain ⟨hit,u,head,rest⟩ := bindRun run
    unfold infer at head
    cases eq : armList[i]!.1 with
    | mk q e sp =>
      rw [eq] at head
      obtain ⟨_,_,check,last⟩ := bindRun head
      cases last
      have eff := (Pass.Safe.needsContext _).progress (b := true) check
      obtain ⟨le,next,_⟩ := Index.Safe.needsContext _ (Index.Extent.refl _) state check
      split at rest
      · cases rest
        exact ⟨by intro j eq; cases eq; exact List.mem_cons_self,le,next,eff.cur,eff.tables rfl⟩
      obtain ⟨mem,more,final,unit,later⟩ := ih rest next
      exact ⟨fun j h => List.mem_cons_of_mem _ (mem j h),Index.Extent.trans le more,
        final,unit.trans eff.cur,(eff.tables rfl).trans later⟩

/-- Record the checker's search result and the state at the start of
the loop. A seed occurs exactly once, at the front of the order. -/
inductive Schedule (xs : List Arm) (a : St) : Option Check.Ty → St → List Nat → Prop where
  | expected : Schedule xs a (some ty) a (List.range xs.length)
  | unseeded (run : ((List.range xs.length).findM? (infer (plain xs))).run a = .ok (none,u)) :
      Schedule xs a none u (List.range xs.length)
  | seed (run : ((List.range xs.length).findM? (infer (plain xs))).run a = .ok (some i,u)) :
      Schedule xs a none u (i :: (List.range xs.length).filter (· != i))

def Finish (b z : St) := ∃ t ps sp, (Check.exhaustive t ps sp).run b = .ok ((),z)

private theorem schedule (run : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) want).run b = .ok (v,z)) :
    ∃ sv u w order acc last, (Check.exprAt d x none).run b = .ok (sv,u) ∧
      Schedule xs u want w order ∧
      (loop d sv.ty (plain xs) order (want,none,[])).run w = .ok (acc,last) ∧ Finish last z := by
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [_root_.Surface.Expr.k] at run
  simp only [List.length_map] at run
  obtain ⟨sv,u,expr,rest⟩ := bindRun run
  refine ⟨sv,u,?_⟩
  cases want
  case' some ty =>
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte] at rest
    obtain ⟨acc,last,arms,final⟩ := bindRun rest
    refine ⟨u,_,acc,last,expr,.expected,arms,?_⟩
  case' none =>
    simp only [Option.isNone_none,↓reduceIte] at rest
    obtain ⟨found,w,search,rest⟩ := bindRun rest
    cases found
    case' none =>
      obtain ⟨acc,last,arms,final⟩ := bindRun rest
      refine ⟨w,_,acc,last,expr,.unseeded search,arms,?_⟩
    case' some i =>
      obtain ⟨acc,last,arms,final⟩ := bindRun rest
      refine ⟨w,_,acc,last,expr,.seed search,arms,?_⟩
  all_goals
    split at final <;> obtain ⟨_,_,finish,ret⟩ := bindRun final
    all_goals
      try split at ret
      all_goals first | contradiction | (cases ret; exact ⟨_,_,_,finish⟩)


variable {order : List Nat}

theorem Schedule.valid (plan : Schedule xs b want z order)
    (state : Index.State (Index.extent b) b) :
    Index.extent b ≤ Index.extent z ∧ Index.State (Index.extent z) z ∧
    z.cur = b.cur ∧ Tables b z ∧ order.Nodup ∧ ∀ i, i ∈ order ↔ i < xs.length := by
  cases plan with
  | expected => exact ⟨Index.Extent.refl _,state,rfl,.refl _,List.nodup_range,fun _ => List.mem_range⟩
  | unseeded run =>
    obtain ⟨_,le,mid,unit,tables⟩ := search run state
    exact ⟨le,mid,unit,tables,List.nodup_range,fun _ => List.mem_range⟩
  | seed run =>
    rename_i first
    obtain ⟨mem,le,mid,unit,tables⟩ := search run state
    have used := List.mem_range.mp (mem _ rfl)
    refine ⟨le,mid,unit,tables,List.nodup_cons.mpr ⟨by simp,List.nodup_range.filter _⟩,?_⟩
    intro i
    simp only [List.mem_cons,List.mem_filter,List.mem_range,bne_iff_ne]
    constructor
    · rintro (rfl | ⟨lt,_⟩)
      · exact used
      exact lt
    intro lt
    by_cases eq : i = first
    · exact .inl eq
    exact .inr ⟨lt,eq⟩

theorem Schedule.seeded {i : Nat} {z' : St} (plan : Schedule xs b none z order)
    (found : ((List.range xs.length).findM? (infer (plain xs))).run b = .ok (some i,z')) :
    z = z' ∧ order = i :: (List.range xs.length).filter (· != i) := by
  cases plan with
  | unseeded run => rw [found] at run; cases run
  | seed run =>
    rw [found] at run
    cases run
    exact ⟨rfl,rfl⟩

private theorem armAt {j : Nat} {a : Arm} (hit : xs[j]? = some a) :
    (plain xs)[j]! = (a,none) := by
  simp [List.getElem!_eq_getElem?_getD,plain,hit]

def Visit (c : BodyLimits.ScanCx) (d : Nat) (t : Check.Ty) (q : Pattern) (e : Expr) :=
  ∃ a pat u w result last, (Check.patternAt d q t none).run a = .ok (pat,u) ∧
    (Check.exprAt d e w).run u = .ok (result,last) ∧
    Index.State (Index.extent a) a ∧ Good (Index.extent a) t ∧
    a.cur = c.unit ∧ Tables u c.st ∧
    Index.State (Index.extent u) u ∧ Good (Index.extent u) w ∧
    u.cur = c.unit ∧ Tables last c.st

/-- One link keeps the state on both sides of a scoped arm. Retain
the actual expected type, which may come from an earlier seed. -/
inductive Scoped (c : BodyLimits.ScanCx) (d : Nat) (t : Check.Ty) : St → Arm → St → Prop where
  | arm {b a u w z q e site p expected result}
      (enter : Check.enter.run b = .ok ((),a))
      (pattern : (Check.patternAt d q t none).run a = .ok (p,u))
      (body : (Check.exprAt d e expected).run u = .ok (result,w))
      (leave : Check.leave.run w = .ok ((),z))
      (valid : Index.State (Index.extent u) u) (dest : Good (Index.extent u) expected)
      (home : u.cur = c.unit) : Scoped c d t b (.mk q e site) z

inductive Steps (c : BodyLimits.ScanCx) (d : Nat) (t : Check.Ty) : St → List Arm → St → Prop where
  | nil : Steps c d t a [] a
  | cons {b a z : St} (head : Scoped c d t b row a) (tail : Steps c d t a rows z) :
      Steps c d t b (row :: rows) z

private theorem trace {acc out : Acc}
    (run : (loop d t (plain xs) order acc).run b = .ok (out,z))
    (indices : ∀ i ∈ order, i < xs.length)
    (safe : Index.State (Index.extent b) b) (ty : Good (Index.extent b) t)
    (dest : Good (Index.extent b) acc.1)
    (unit : b.cur = c.unit) (later : Tables z c.st) :
    Steps c d t b (order.map fun i => xs[i]!) z ∧ Tables b c.st ∧
      ∀ i ∈ order, ∀ q e site, xs[i]? = some (.mk q e site) → Visit c d t q e := by
  induction order generalizing b acc with
  | nil => cases run; exact ⟨.nil,later,by intro _ h; contradiction⟩
  | cons i tail ih =>
    have lt := indices i List.mem_cons_self
    obtain ⟨q,e,sp,hit⟩ : ∃ q e sp, xs[i]? = some (.mk q e sp) := by
      rw [List.getElem?_eq_getElem lt]
      cases xs[i]
      exact ⟨_,_,_,rfl⟩
    unfold loop at run
    rw [List.forIn_cons] at run
    obtain ⟨_,_,head,rest⟩ := bindRun run
    rw [armAt hit] at head
    dsimp only at head
    obtain ⟨⟨pv,r⟩,m,inner,last⟩ := bindRun head
    obtain ⟨a,w,en,scopeRun',ex⟩ := scopeRun inner
    obtain ⟨_,u,pat,bodyRun⟩ := bindRun scopeRun'
    obtain ⟨_,_,body,finish⟩ := bindRun bodyRun
    cases finish
    have entry := Pass.Safe.enter.progress (b := true) en
    have test := ((Pass.step d).patternAt _ _ _).progress (b := true) pat
    have branch := ((Pass.step d).exprAt _ _).progress (b := true) body
    have exit := Pass.Safe.leave.progress (b := true) ex
    obtain ⟨l₁,s₁,_⟩ := Index.Safe.enter (Index.Extent.refl _) safe en
    have field := Bound.more l₁ ty
    obtain ⟨l₂,s₂,_⟩ := (Index.step d).patternAt _ _ none field Good.none
      (Index.Extent.refl _) s₁ pat
    have expected := Bound.more l₂ (Bound.more l₁ dest)
    obtain ⟨l₃,s₃,val⟩ := (Index.step d).exprAt _ _ expected (Index.Extent.refl _) s₂ body
    obtain ⟨l₄,s₄,_⟩ := Index.Safe.leave (Index.Extent.refl _) s₃ ex
    have home := entry.cur.trans unit
    have localUnit := test.cur.trans home
    have valid := Bound.more l₄ (Bound.more l₃ (Bound.more l₂ field))
    have atEnd := exit.cur.trans (branch.cur.trans localUnit)
    have shorter := fun j h => indices j (List.mem_cons_of_mem _ h)
    have next : Steps c d t m (tail.map fun i => xs[i]!) z ∧ Tables m c.st ∧
        ∀ j ∈ tail, ∀ q e site, xs[j]? = some (.mk q e site) → Visit c d t q e := by
      split at last <;> cases last
      · exact ih rest shorter s₄ valid (Good.some (Good.siblingTy (Bound.more l₄ (Good.val val)))) atEnd
      exact ih rest shorter s₄ valid (Bound.more l₄ (Bound.more l₃ expected)) atEnd
    obtain ⟨steps,after,more⟩ := next
    have post := (exit.tables rfl).trans after
    have checked := (branch.tables rfl).trans post
    rw [List.map_cons,List.getElem!_eq_getElem?_getD,hit]
    refine ⟨.cons (.arm en pat body ex s₂ expected localUnit) steps,
      (entry.tables rfl).trans ((test.tables rfl).trans checked),?_⟩
    intro j mem p y site item
    rcases List.mem_cons.mp mem with rfl | later
    · cases Option.some.inj (hit.symm.trans item)
      exact ⟨_,_,_,_,_,_,pat,body,s₁,field,home,checked,s₂,expected,localUnit,post⟩
    exact more _ later _ _ _ item


/-- Search effects precede the first arm. Each source occurrence has
its own visit, even if two arms contain identical expressions. -/
theorem ordered (run : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) want).run b = .ok (v,z))
    (safe : Index.State (Index.extent b) b) (dest : Good (Index.extent b) want)
    (unit : b.cur = c.unit) (later : Tables z c.st) :
    ∃ sv u w order, (Check.exprAt d x none).run b = .ok (sv,u) ∧ Tables u c.st ∧
      Schedule xs u want w order ∧ order.Nodup ∧ (∀ i, i ∈ order ↔ i < xs.length) ∧
      (∃ last, Steps c d sv.ty w (order.map fun i => xs[i]!) last ∧ Finish last z) ∧
      ∀ (i : Nat) q e site, xs[i]? = some (Arm.mk q e site) → Visit c d sv.ty q e := by
  obtain ⟨sv,u,w,indices,_,_,expr,plan,arms,finish⟩ := schedule run
  obtain ⟨le,mid,val⟩ := (Index.step d).exprAt _ none Good.none (Index.Extent.refl _) safe expr
  have start := (((Pass.step d).exprAt _ _).progress (b := true) expr).cur.trans unit
  obtain ⟨more,atLoop,home,tables,once,all⟩ := plan.valid mid
  obtain ⟨_,_,_,final⟩ := finish
  obtain ⟨steps,post,visits⟩ := trace arms (fun i => (all i).mp) atLoop
    (Bound.more more (Good.val val)) (Bound.more more (Bound.more le dest))
    (home.trans start) (((Pass.Safe.exhaustive _ _ _).tables final).trans later)
  refine ⟨sv,u,w,indices,expr,tables.trans post,plan,once,all,⟨_,steps,_,_,_,final⟩,?_⟩
  intro i q e site hit
  exact visits i ((all i).mpr (List.getElem?_eq_some_iff.mp hit).choose) q e site hit

theorem checked (run : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) want).run b = .ok (v,z))
    (safe : Index.State (Index.extent b) b) (dest : Good (Index.extent b) want)
    (unit : b.cur = c.unit) (later : Tables z c.st) :
    ∃ sv u w order, (Check.exprAt d x none).run b = .ok (sv,u) ∧ Tables u c.st ∧
      Schedule xs u want w order ∧ order.Nodup ∧ (∀ i, i ∈ order ↔ i < xs.length) ∧
      ∀ (i : Nat) q e site, xs[i]? = some (Arm.mk q e site) → Visit c d sv.ty q e := by
  obtain ⟨_,_,_,_,first,after,plan,once,all,_,visits⟩ := ordered run safe dest unit later
  exact ⟨_,_,_,_,first,after,plan,once,all,visits⟩

theorem scrutineeGap {p : BodyLimits.Problem} {i fuel : Nat}
    (reg : BodyStmt.Guard.Registry c.st) (ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = [])
    (run : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) want).run b = .ok (v,z))
    (safe : Index.State (Index.extent b) b) (dest : Good (Index.extent b) want)
    (unit : b.cur = c.unit) (later : Tables z c.st)
    (bad : Frontier p i (.job c fuel (.value (.mk (.match_ x xs) s)))) :
    ∃ sv u, (Check.exprAt d x none).run b = .ok (sv,u) ∧ Tables u c.st ∧
      BodyLimits.typed c x.sp ≠ some sv.ty := by
  obtain ⟨sv,u,_,_,expr,after,_,_,_,visits⟩ := checked run safe dest unit later
  refine ⟨sv,u,expr,after,fun read => ?_⟩
  apply bad.valueMatch.checked read reg ready
  intro q e site mem
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨a,pat,w,_,_,_,hit,_,start,valid,home,tables,_⟩ := visits j q e site hit
  exact ⟨d,a,pat,w,hit,start,valid,home,tables⟩

theorem selected {n m : Nat} {e : Expr}
    (run : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) want).run b = .ok (v,z))
    (safe : Index.State (Index.extent b) b) (dest : Good (Index.extent b) want)
    (unit : b.cur = c.unit) (later : Tables z c.st)
    (edge : BranchChild c n (.match_ x xs) (.expected c m e)) :
    ∃ a expected result last, (Check.exprAt d e expected).run a = .ok (result,last) ∧
      Index.State (Index.extent a) a ∧ Good (Index.extent a) expected ∧
      a.cur = c.unit ∧ Tables last c.st := by
  obtain ⟨_,_,_,_,_,_,_,_,_,visits⟩ := checked run safe dest unit later
  rcases edge.armSource with wrong | ⟨_,_,q,site,eq,mem⟩
  · cases wrong
  cases eq
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,a,w,r,last,_,body,_,_,_,_,valid⟩ := visits j q _ site hit
  exact ⟨a,w,r,last,body,valid⟩

end ValueArms
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
