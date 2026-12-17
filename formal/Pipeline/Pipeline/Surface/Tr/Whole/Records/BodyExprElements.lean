import Pipeline.Surface.Tr.Whole.Records.BodyExprCollection
import Pipeline.Surface.Tr.Whole.Records.BodyExprPairs

/-! F0019, #440. The checker can select a later sibling to type a
collection. Its result is reused at the original index in the loop. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)
open Front (lay layDepth)

def Fresh (pre : Option (Nat × V)) (i : Nat) : Prop :=
  ∀ j p, pre = some (j,p) → j ≠ i

inductive Steps (d : Nat) (xs : List SExpr) (pre : Option (Nat × V)) (ty : Check.Ty) :
    St → List Nat → Option Check.Ty → St → Prop where
  | nil {b w} : Steps d xs pre ty b [] w b
  | check {b i is w y a z} (fresh : Fresh pre i)
      (run : (Check.exprAt d xs[i]! w).run b = .ok (y,a))
      (layout : LayoutEq y.ty ty)
      (tail : Steps d xs pre ty a is (some (w.getD y.ty)) z) :
      Steps d xs pre ty b (i::is) w z
  | reuse {b i is w y z} (hit : pre = some (i,y))
      (tail : Steps d xs pre ty b is (some (w.getD y.ty)) z) :
      Steps d xs pre ty b (i::is) w z

abbrev NoSeed (xs : List SExpr) (w : Option Check.Ty) (b : St) : Prop :=
  w ≠ none ∨ (seedIndex xs (List.range xs.length)).run b = .ok (none,b)

inductive Schedule (d : Nat) (xs : List SExpr) (b : St) (ty : Check.Ty) (z : St) :
    Option Check.Ty → Prop where
  | direct {w} (order : NoSeed xs w b)
      (steps : Steps d xs none ty b (List.range xs.length) w z) :
      Schedule d xs b ty z w
  | seed {i y a} (pick : (seedIndex xs (List.range xs.length)).run b = .ok (some i,b))
      (checked : (Check.exprAt d xs[i]! none).run b = .ok (y,a))
      (layout : LayoutEq y.ty ty)
      (steps : Steps d xs (some (i,y)) ty a (List.range xs.length)
        (some (Check.siblingTy y.ty)) z) :
      Schedule d xs b ty z none

/-- Prefix of the loop up to an actual expression check. The selected
sibling has no second check when the loop reaches its index. -/
inductive StepPosition (d : Nat) (xs : List SExpr) (pre : Option (Nat × V)) :
    St → List Nat → Option Check.Ty → Nat → St → Option Check.Ty → Prop where
  | here {b i is w} (fresh : Fresh pre i) :
      StepPosition d xs pre b (i::is) w i b w
  | next {b i is w y a j s t} (fresh : Fresh pre i)
      (run : (Check.exprAt d xs[i]! w).run b = .ok (y,a))
      (pos : StepPosition d xs pre a is (some (w.getD y.ty)) j s t) :
      StepPosition d xs pre b (i::is) w j s t
  | skip {b i is w y j s t} (hit : pre = some (i,y))
      (pos : StepPosition d xs pre b is (some (w.getD y.ty)) j s t) :
      StepPosition d xs pre b (i::is) w j s t

inductive ListPosition (d : Nat) (xs : List SExpr) (b : St) :
    Option Check.Ty → Nat → St → Option Check.Ty → Prop where
  | direct {w j s t} (order : NoSeed xs w b)
      (pos : StepPosition d xs none b (List.range xs.length) w j s t) :
      ListPosition d xs b w j s t
  | first {i} (pick : (seedIndex xs (List.range xs.length)).run b = .ok (some i,b)) :
      ListPosition d xs b none i b none
  | later {i y a j s t} (pick : (seedIndex xs (List.range xs.length)).run b = .ok (some i,b))
      (checked : (Check.exprAt d xs[i]! none).run b = .ok (y,a))
      (pos : StepPosition d xs (some (i,y)) a (List.range xs.length)
        (some (Check.siblingTy y.ty)) j s t) :
      ListPosition d xs b none j s t

variable {b z : St} {d i : Nat} {xs : List SExpr} {indices : List Nat}
  {w first : Option Check.Ty} {pre : Option (Nat × V)} {t ty : Check.Ty}
  {out vs : List V} {sp : Span} {v : V}

/-- A reused entry points back to the check that selected the seed.
All other entries have an actual check in the loop. -/
private theorem Steps.element (steps : Steps d xs pre t b indices w z)
    (j : Nat) (mem : j ∈ indices) :
    (∃ y, pre = some (j,y)) ∨
      ∃ a u y m, StepPosition d xs pre b indices w j a u ∧
        (Check.exprAt d xs[j]! u).run a = .ok (y,m) ∧ LayoutEq y.ty t := by
  induction steps with
  | nil => contradiction
  | check fresh run shape _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact .inr ⟨_,_,_,_,.here fresh,run,shape⟩
    rcases ih later with hit | ⟨a,u,y,m,pos,checked,layout⟩
    · exact .inl hit
    exact .inr ⟨a,u,y,m,.next fresh run pos,checked,layout⟩
  | reuse hit _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact .inl ⟨_,hit⟩
    rcases ih later with cached | ⟨a,u,y,m,pos,checked,layout⟩
    · exact .inl cached
    exact .inr ⟨a,u,y,m,.skip hit pos,checked,layout⟩

/-- Index by source occurrence, including when equal expressions repeat. -/
theorem Schedule.element (schedule : Schedule d xs b t z w)
    (j : Nat) (lt : j < xs.length) :
    ∃ a u y m, ListPosition d xs b w j a u ∧
      (Check.exprAt d xs[j]! u).run a = .ok (y,m) ∧ LayoutEq y.ty t := by
  cases schedule with
  | direct order steps =>
    rcases steps.element j (List.mem_range.mpr lt) with ⟨_,bad⟩ | ⟨a,u,y,m,pos,run,layout⟩
    · contradiction
    exact ⟨a,u,y,m,.direct order pos,run,layout⟩
  | seed pick checked shape steps =>
    rcases steps.element j (List.mem_range.mpr lt) with ⟨_,hit⟩ | ⟨a,u,y,m,pos,run,layout⟩
    · cases hit
      exact ⟨_,_,_,_,.first pick,checked,shape⟩
    exact ⟨a,u,y,m,.later pick checked pos,run,layout⟩

private def batch (d : Nat) (xs : List SExpr) (indices : List Nat)
    (pre : Option (Nat × V)) (first want : Option Check.Ty) (out : List V) :
    Check.M (List V × Check.Ty) := do
  let mut t := want
  let mut out := out
  for i in indices do
    let v ← match pre with
      | some (j, v) => if j == i then pure v else Check.exprAt d xs[i]! t
      | none => Check.exprAt d xs[i]! t
    t := t.orElse fun _ => some v.ty
    out := out ++ [v]
  if let some f := first then
    let joined := Check.joinSiblings f (out.map (·.ty))
    return (out.map (Check.coerce · joined), joined)
  return (out, t.get!)

private theorem batchCons
    (run : (batch d xs (i::indices) pre first w out).run b = .ok ((vs,ty),z)) :
    ∃ y u, ((Fresh pre i ∧ (Check.exprAt d xs[i]! w).run b = .ok (y,u)) ∨
      (pre = some (i,y) ∧ u = b)) ∧
      (batch d xs indices pre first (some (w.getD y.ty)) (out ++ [y])).run u =
        .ok ((vs,ty),z) := by
  unfold batch at *
  simp only [List.forIn_cons,bind_assoc,pure_bind] at run
  cases pre with
  | none =>
    simp only [bind_assoc,pure_bind] at run
    obtain ⟨_,_,checked,tail⟩ := bindRun run
    exact ⟨_,_,.inl ⟨by simp [Fresh],checked⟩,by cases w <;> exact tail⟩
  | some p =>
    obtain ⟨j,p⟩ := p
    by_cases eq : j = i
    · subst j
      simp only [beq_self_eq_true,↓reduceIte,pure_bind] at run
      exact ⟨p,b,.inr ⟨rfl,rfl⟩,by cases w <;> exact run⟩
    · simp only [show (j == i) = false from by simp [eq],Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind] at run
      obtain ⟨_,_,checked,tail⟩ := bindRun run
      exact ⟨_,_,.inl ⟨by simpa [Fresh] using eq,checked⟩,by cases w <;> exact tail⟩

private theorem remainingSteps (seed : ∀ f, first = some f → t = Check.siblingTy f)
    (run : (batch d xs indices pre first (some t) out).run b = .ok ((vs,ty),z)) :
    LayoutEq t ty ∧ Steps d xs pre ty b indices (some t) z := by
  induction indices generalizing b out with
  | nil =>
    simp only [batch,List.forIn_nil,pure_bind] at run
    cases first with
    | none => cases run; exact ⟨fun _ _ => rfl,.nil⟩
    | some f =>
      cases run
      rw [seed _ rfl]
      exact ⟨fun _ _ => siblingLayout.trans joinLayout.symm,.nil⟩
  | cons i is ih =>
    obtain ⟨y,u,head,tail⟩ := batchCons run
    obtain ⟨shape,rest⟩ := ih tail
    rcases head with ⟨fresh,checked⟩ | ⟨hit,rfl⟩
    · exact ⟨shape,.check fresh checked
        (fun c n => (inferredLayout checked c n).trans (shape c n)) rest⟩
    · exact ⟨shape,.reuse hit rest⟩

private theorem withoutSeed (nonempty : xs ≠ [])
    (run : (batch d xs (List.range xs.length) none none none []).run b = .ok ((vs,ty),z)) :
    Steps d xs none ty b (List.range xs.length) none z := by
  cases indices : List.range xs.length with
  | nil =>
    have len := congrArg List.length indices
    simp [nonempty] at len
  | cons i is =>
    rw [indices] at run
    obtain ⟨y,u,head,tail⟩ := batchCons run
    obtain ⟨fresh,checked⟩ := head.resolve_right (by simp)
    obtain ⟨shape,rest⟩ := remainingSteps (fun _ h => by contradiction) tail
    exact .check fresh checked shape rest

theorem sameRun (nonempty : xs ≠ [])
    (run : (Check.sameTypeAt (d+1) xs w).run b = .ok ((vs,ty),z)) :
    Schedule d xs b ty z w := by
  rw [Check.sameTypeAt.eq_def] at run
  dsimp only at run
  cases w with
  | some t =>
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte] at run
    have pass : (batch d xs (List.range xs.length) none none (some t) []).run b =
        .ok ((vs,ty),z) := run
    exact .direct (.inl (by simp)) (remainingSteps (fun _ h => by contradiction) pass).2
  | none =>
    simp only [Option.isNone_none,↓reduceIte] at run
    obtain ⟨choice,u,pick,tail⟩ := bindRun run
    cases (seedIndexRun (xs := xs) pick).1
    cases choice with
    | none =>
      exact .direct (.inr pick) (withoutSeed nonempty tail)
    | some j =>
      simp only [pure_bind] at tail
      obtain ⟨y,a,checked,pass⟩ := bindRun tail
      have loop : (batch d xs (List.range xs.length) (some (j,y)) (some y.ty)
          (some (Check.siblingTy y.ty)) []).run a = .ok ((vs,ty),z) := pass
      obtain ⟨shape,steps⟩ := remainingSteps (by intro f eq; cases eq; rfl) loop
      exact .seed pick checked (fun c n => siblingLayout.symm.trans (shape c n)) steps

def seqWant : Option Check.Ty → Option Check.Ty
  | some (.seq t) => some t
  | _ => none

def setWant : Option Check.Ty → Option Check.Ty
  | some (.set t) => some t
  | _ => none

/-- A comprehension checks its filter first. Its writes are visible
when the checker visits the value, even though translation builds
the value term first. -/
inductive FilterRun (d : Nat) (b : St) : Option SExpr → St → Prop where
  | absent : FilterRun d b none b
  | present {f v m} (run : (Check.exprAt d f (some .bool)).run b = .ok (v,m)) :
      FilterRun d b (some f) m

theorem seqBodyRun {x bs filter}
    (run : (Check.exprBodyAt (d+1) (.mk (.seqOf x bs filter) sp) w).run b = .ok (v,z)) :
    ∃ a info h u y m, Check.enter.run b = .ok ((),a) ∧
      (Check.bindersAt d bs true).run a = .ok (info,h) ∧ FilterRun d h filter u ∧
      (Check.exprAt d x (seqWant w)).run u = .ok (y,m) ∧ v.ty = .seq y.ty ∧
      Check.leave.run m = .ok ((),z) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  obtain ⟨a,m,enter,body,leave⟩ := BodyHistory.scopeRun run
  obtain ⟨info,h,binders,rest⟩ := bindRun body
  cases filter with
  | none =>
    obtain ⟨y,t,value,ret⟩ := bindRun rest
    cases ret
    exact ⟨a,info,h,h,y,m,enter,binders,.absent,value,rfl,leave⟩
  | some f =>
    obtain ⟨_,u,guard,tail⟩ := bindRun rest
    obtain ⟨y,t,value,ret⟩ := bindRun tail
    cases ret
    exact ⟨a,info,h,u,y,m,enter,binders,.present guard,value,rfl,leave⟩

def seqDomainCheck (k : Nat) : _root_.Surface.Domain → Check.M Check.Ty
  | .in_ e => Check.valueDomainAt k e none true
  | d => Check.domainWantAt k d none

/-- Follow a prefix of single names. Each step supplies a real domain check,
pattern write and binding. The scanner must establish the pattern shape
before consuming a step. -/
def seqChecks (k : Nat) (z : St) : List Binder → St → Prop
  | [], b => z = b
  | a :: bs, b =>
    ∀ id ps p dom sp, a = .mk (.mk (.path ⟨[id],ps⟩) p) dom sp →
    ∃ t h j y, (seqDomainCheck k dom).run b = .ok (t,h) ∧
      (Check.notePat p t).run h = .ok ((),j) ∧ (Check.bind id.text t).run j = .ok ((),y) ∧
      seqChecks k z bs y

private abbrev SeqInfo := List Check.Ty × List String

private theorem seqLoopChecks {k bs tys info} {step : Binder → SeqInfo → Check.M (ForInStep SeqInfo)}
    (loop : (forIn bs (tys,[]) step).run b = .ok (info,z))
    (one : ∀ id ps p dom sp tys b next y,
      (step (.mk (.mk (.path ⟨[id],ps⟩) p) dom sp) (tys,[])).run b = .ok (next,y) →
        ∃ t h j, (seqDomainCheck k dom).run b = .ok (t,h) ∧
          (Check.notePat p t).run h = .ok ((),j) ∧ (Check.bind id.text t).run j = .ok ((),y) ∧
          next = .yield (tys ++ [t],[])) : seqChecks k z bs b := by
  induction bs generalizing b tys with
  | nil =>
    rw [List.forIn_nil] at loop
    cases loop
    rfl
  | cons a bs ih =>
    intro id ps p dom sp eq
    subst a
    rw [List.forIn_cons] at loop
    obtain ⟨next,y,first,rest⟩ := bindRun loop
    obtain ⟨t,h,j,chk,record,localRun,rfl⟩ := one _ _ _ _ _ _ _ _ _ first
    exact ⟨t,h,j,y,chk,record,localRun,ih (tys := tys ++ [t]) rest⟩

theorem seqChecksRun {bs info}
    (run : (Check.bindersAt (d+1) bs true).run b = .ok (info,z)) :
    seqChecks d z bs b := by
  rw [Check.bindersAt.eq_def] at run
  obtain ⟨_,_,loop,fin⟩ := bindRun run
  cases fin
  apply seqLoopChecks loop
  intro id ps p dom sp tys b next y first
  have none (xs : List String) : xs.any ([] : List String).contains = false := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  cases dom <;>
    simp only [none,Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,
      beq_self_eq_true] at first <;>
    obtain ⟨t,h,term,rest⟩ := bindRun first <;>
    obtain ⟨_,j,record,rest⟩ := bindRun rest <;>
    obtain ⟨_,y,bound,ret⟩ := bindRun rest <;>
    cases ret <;>
    exact ⟨t,h,j,term,record,bound,rfl⟩

theorem seqValueDomainRun {e t}
    (run : (seqDomainCheck d (.in_ e)).run b = .ok (t,z)) :
    ∃ k y, d = k+1 ∧ (Check.exprAt k e none).run b = .ok (y,z) ∧
      (y.ty = .set t ∨ y.ty = .seq t) := by
  rw [seqDomainCheck] at run
  cases d with
  | zero => rw [Check.valueDomainAt] at run; contradiction
  | succ k =>
    rw [Check.valueDomainAt.eq_def] at run
    obtain ⟨y,u,checked,rest⟩ := bindRun run
    split at rest
    · cases rest
      exact ⟨k,y,rfl,checked,.inl (by assumption)⟩
    · cases rest
      exact ⟨k,y,rfl,checked,.inr (by assumption)⟩
    · obtain ⟨_,_,_,err⟩ := bindRun rest
      contradiction

theorem seqConsRun {id ps p dom sp bs info}
    (run : (Check.bindersAt d (.mk (.mk (.path ⟨[id],ps⟩) p) dom sp :: bs) true).run b =
      .ok (info,z)) :
    ∃ k t h j y, d = k+1 ∧ (seqDomainCheck k dom).run b = .ok (t,h) ∧
      (Check.notePat p t).run h = .ok ((),j) ∧
      (Check.bind id.text t).run j = .ok ((),y) ∧ seqChecks k z bs y := by
  cases d with
  | zero => rw [Check.bindersAt] at run; contradiction
  | succ k =>
    obtain ⟨t,h,j,y,domain,record,bound,rest⟩ := seqChecksRun run id ps p dom sp rfl
    exact ⟨k,t,h,j,y,rfl,domain,record,bound,rest⟩

theorem seqLeafRun {x filter}
    (run : (Check.exprBodyAt (d+1) (.mk (.seqOf x [] filter) sp) w).run b = .ok (v,z)) :
    ∃ a u y m, Check.enter.run b = .ok ((),a) ∧ FilterRun d a filter u ∧
      (Check.exprAt d x (seqWant w)).run u = .ok (y,m) ∧ v.ty = .seq y.ty ∧
      Check.leave.run m = .ok ((),z) := by
  obtain ⟨a,_,h,u,y,m,enter,binders,guard,value,ty,leave⟩ := seqBodyRun run
  have eq : h = a := by
    cases d with
    | zero => rw [Check.bindersAt] at binders; contradiction
    | succ => rw [Check.bindersAt.eq_def] at binders; cases binders; rfl
  subst h
  exact ⟨a,u,y,m,enter,guard,value,ty,leave⟩

theorem seqRun {x : SExpr}
    (run : (Check.exprBodyAt (d+1) (.mk (.seq (x::xs)) sp) w).run b = .ok (v,z)) :
    ∃ i ty, d = i+1 ∧ v.ty = .seq ty ∧ Schedule i (x::xs) b ty z (seqWant w) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨⟨vs,ty⟩,u,checked,ret⟩ := bindRun run
  cases ret
  cases d with
  | zero => rw [Check.sameTypeAt] at checked; contradiction
  | succ i => exact ⟨i,ty,rfl,rfl,sameRun (by simp) checked⟩

/-- A literal domain has no expected type. The empty literal cannot
pass, and the inferred sequence type fixes the schedule's element type. -/
theorem seqLiteralDomainRun {p t}
    (run : (seqDomainCheck d (.in_ (.mk (.seq xs) p))).run b = .ok (t,z)) :
    ∃ x ys i v m, xs = x::ys ∧ d = i+5 ∧
      Trace (i+2) b (.mk (.seq (x::ys)) p) none v m v z ∧
      v.ty = .seq t ∧ Schedule i (x::ys) b t m none := by
  obtain ⟨k,y,rfl,checked,ty⟩ := seqValueDomainRun run
  obtain ⟨i,v,m,rfl,trace⟩ := traceExpr checked
  have body := trace.body
  have eq : y = v := trace.resultEq
  subst y
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    cases xs with
    | nil =>
      rw [Check.exprBodyAt.eq_def] at body
      simp only [_root_.Surface.Expr.k,List.isEmpty_nil,↓reduceIte] at body
      contradiction
    | cons x ys =>
      obtain ⟨j,a,rfl,shape,schedule⟩ := seqRun body
      rw [shape] at ty
      rcases ty with bad | hit
      · contradiction
      · cases hit
        exact ⟨x,ys,j,v,m,rfl,rfl,trace,shape,schedule⟩

theorem setRun {x : SExpr}
    (run : (Check.exprBodyAt (d+1) (.mk (.set (x::xs)) sp) w).run b = .ok (v,z)) :
    ∃ i ty, d = i+1 ∧ v.ty = .set ty ∧ Schedule i (x::xs) b ty z (setWant w) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨⟨vs,ty⟩,u,checked,ret⟩ := bindRun run
  cases ret
  cases d with
  | zero => rw [Check.sameTypeAt] at checked; contradiction
  | succ i => exact ⟨i,ty,rfl,rfl,sameRun (by simp) checked⟩

theorem seqLayout {st τ} (h : lay st layDepth (.seq ty) = some τ) :
    ∃ σ, τ = .seq σ ∧ lay st layDepth ty = some σ := by
  rw [show layDepth = (layDepth-1)+1 from rfl,lay] at h
  cases elem : lay st (layDepth-1) ty with
  | none => rw [elem] at h; contradiction
  | some σ =>
    rw [elem] at h
    cases h
    exact ⟨σ,rfl,layoutMore (Nat.sub_le ..) elem⟩

theorem setLayout {st τ} (h : lay st layDepth (.set ty) = some τ) :
    ∃ σ, τ = .set σ ∧ lay st layDepth ty = some σ := by
  rw [show layDepth = (layDepth-1)+1 from rfl,lay] at h
  cases elem : lay st (layDepth-1) ty with
  | none => rw [elem] at h; contradiction
  | some σ =>
    rw [elem] at h
    cases h
    exact ⟨σ,rfl,layoutMore (Nat.sub_le ..) elem⟩


end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
