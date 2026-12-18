import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueArms
import Pipeline.Surface.Tr.Whole.Records.BodyRecordAlternatives

/-! F0019, #440. Recover the value branch from its source position,
then follow the ordered translator through the visited prefix. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyStmt (Ready letEnv)
open Families.Matching (Bound Ordered)
open Front (CTy lay layDepth)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {st b z after : St} {rs : BodyLimits.RequestRoots st} {d n k pathFuel : Nat}
  {xs queue : Arms} {e : SExpr} {s : Span} {want : Option CTy} {raw result : V}
  {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {σ τ : Ty} {t : CTy} {input : Open Φ σ}

/-- Expansion changes the pattern tested. The checked body still
starts at the result of the original source pattern. -/
inductive ValueBranch (st : St) (d : Nat) (b : St) (e : SExpr) (xs : Arms)
    (want : Option CTy) (t : CTy) (τ : Ty) : _root_.Surface.Arm → Prop where
  | source {i p body pos v u start order rows finish q a pat m w r y}
      (index : xs[i]? = some (.mk p body pos))
      (scrutinee : (Check.exprAt d e none).run b = .ok (v,u))
      (sameType : v.ty = t)
      (picked : InferenceOrder xs want u start order)
      (runs : ValueRuns d xs t start want order rows finish)
      (row : (sourceRows xs.length rows)[i]? = some (i,pat,r))
      (prior : BeforeRow d xs t i q w start want order)
      (enter : Check.enter.run q = .ok ((),a))
      (pattern : (Check.patternAt d p t none).run a = .ok (pat,m))
      (child : (Check.exprAt d body w).run m = .ok (r,y))
      (layout : lay st layDepth r.ty = some τ) :
      ValueBranch st d b e xs want t τ (.mk p body pos)
  | expand {ps s body pos p}
      (parent : ValueBranch st d b e xs want t τ (.mk (.mk (.or ps) s) body pos))
      (member : p ∈ ps) : ValueBranch st d b e xs want t τ (.mk p body pos)

theorem ValueBranch.checked {arm : _root_.Surface.Arm}
    (branch : ValueBranch st d b e xs want t τ arm) : CheckedHead d t (headPattern arm) := by
  induction branch with
  | source _ _ _ _ _ _ _ enter pattern _ _ =>
    exact ⟨d,_,_,_,none,Nat.le_refl _,by cases enter; rfl,pattern⟩
  | expand parent member ih => exact CheckedHead.expand ih member

private theorem sourceBranches
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after n Γ c τ)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t) :
    ∀ arm ∈ xs, ValueBranch st d b e xs want t τ arm := by
  intro arm mem
  obtain ⟨p,body,pos⟩ := arm
  obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨v,u,start,order,rows,finish,q,a,pat,m,w,r,y,expr,picked,runs,_,row,prior,enter,pattern,child,lay⟩ :=
    valueArmLayout visit index
  have same := recorded expr
  subst t
  exact .source index expr rfl picked runs row prior enter pattern child lay

theorem ArmLeaf.valueBranch {arm : _root_.Surface.Arm} (leaf : ArmLeaf xs arm)
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after n Γ c τ)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t) :
    ValueBranch st d b e xs want t τ arm := by
  induction leaf with
  | source mem => exact sourceBranches visit recorded _ mem
  | expand _ member ih => exact .expand ih member

/-- The successful constructor probe selects a checked value branch,
even when inference visited the arm out of order. -/
theorem valueSelected {name fields fuel binds body}
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after n Γ c τ)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (hit : ctorArm name fields fuel xs = .ok (binds,body)) :
    ∃ p pos k, k ≤ fuel ∧ ValueBranch st d b e xs want t τ (.mk p body pos) ∧
      CheckedHead d t p ∧ (∀ ps sp, p ≠ Pattern.mk (.or ps) sp) ∧
      patBinds name fields k p = some (.ok binds) := by
  obtain ⟨q,pos,k,le,leaf,single,chosen⟩ := selectedLeaf hit
  have branch := leaf.valueBranch visit recorded
  exact ⟨q,pos,k,le,branch,branch.checked,single,chosen⟩

/-- Record the fuel at each queue reached from the original arms.
Only a conditional result can reach the tail. -/
inductive QueueAt (c : Cx) (t : CTy) (input : Open Φ σ) (n : Nat) (xs : Arms) :
    Nat → Arms → Prop where
  | start : QueueAt c t input n xs n xs
  | expand {k ps s body pos rest}
      (prior : QueueAt c t input n xs (k+1) (.mk (.mk (.or ps) s) body pos :: rest)) :
      QueueAt c t input n xs k (ps.map (_root_.Surface.Arm.mk · body pos) ++ rest)
  | next {k p body pos rest r}
      (prior : QueueAt c t input n xs (k+1) (.mk p body pos :: rest))
      (single : ∀ ps s, p ≠ Pattern.mk (.or ps) s)
      (hit : matchPat .testing k c p t σ input = .ok r)
      (conditional : r.isTrue = false) : QueueAt c t input n xs k rest

private theorem boundValue {ls : List (PLet Φ)} {body : Open Φ τ}
    (ready : Ready ls Γ) (child : ∃ a, body (letEnv ls Γ) = .ok a) :
    ∃ a, Bound body ls Γ a := by
  induction ls generalizing Γ with
  | nil =>
    obtain ⟨a,hit⟩ := child
    exact ⟨a,.done hit⟩
  | cons l ls ih =>
    obtain ⟨⟨x,read⟩,later⟩ := ready
    obtain ⟨a,rest⟩ := ih later child
    exact ⟨_,.bind read rest⟩

/-- Expansion retains the original source arm for replay as well as
for the value and action checker runs. -/
theorem QueueAt.leaf {cx : Cx} (path : QueueAt cx t input n xs k queue) :
    ∀ arm ∈ queue, ArmLeaf xs arm := by
  induction path with
  | start => exact fun _ mem => .source mem
  | expand prior ih =>
    intro arm member
    rcases List.mem_append.mp member with h | h
    · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp h
      exact .expand (ih _ (.head _)) mem
    exact ih arm (List.mem_cons_of_mem _ h)
  | next prior single hit conditional ih =>
    exact fun arm h => ih arm (List.mem_cons_of_mem _ h)

-- Branch provenance depends on the recorded visit. The queue can
-- start with less fuel when a let pays for an annotated destination.
theorem QueueAt.branches {cx : Cx}
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after pathFuel Γ c τ)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (path : QueueAt cx t input n xs k queue) :
    ∀ arm ∈ queue, ValueBranch st d b e xs want t τ arm :=
  fun arm mem => (path.leaf arm mem).valueBranch visit recorded

/-- At the original value visit, use the smaller checked bodies with
the exact lets and context returned for the current alternative.
No obligation arises after an unconditional pattern. -/
theorem orderedValues {Δ : TyEnv} {cx : Cx}
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after pathFuel Γ c τ)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (room : ∀ {k queue}, QueueAt cx t input n xs k queue → 0 < k)
    (plan : ∀ {k p body pos rest},
      QueueAt cx t input n xs (k+1) (.mk p body pos :: rest) →
      (∀ ps s, p ≠ Pattern.mk (.or ps) s) →
      ValueBranch st d b e xs want t τ (.mk p body pos) → CheckedHead d t p →
      Matched Δ cx k p t input)
    (child : ∀ {k p body pos rest r},
      QueueAt cx t input n xs (k+1) (.mk p body pos :: rest) →
      (∀ ps s, p ≠ Pattern.mk (.or ps) s) →
      ValueBranch st d b e xs want t τ (.mk p body pos) →
      matchPat .testing k cx p t σ input = .ok r → Ready r.lets Δ →
      ∃ a, trAt k Φ (letEnv r.lets Δ) r.cx τ body = .ok a) :
    ∃ a, Ordered cx t input Δ τ n xs a := by
  have go : ∀ k queue, QueueAt cx t input n xs k queue →
      ∃ a, Ordered cx t input Δ τ k queue a := by
    intro k
    induction k with
    | zero =>
      intro queue path
      exact False.elim (Nat.lt_irrefl 0 (room path))
    | succ k ih =>
      intro queue path
      cases queue with
      | nil => exact ⟨_,.empty⟩
      | cons arm rest =>
        obtain ⟨p,body,pos⟩ := arm
        by_cases alt : ∃ ps s, p = Pattern.mk (.or ps) s
        · obtain ⟨ps,sp,rfl⟩ := alt
          obtain ⟨a,more⟩ := ih _ (.expand path)
          exact ⟨a,.alternatives more⟩
        have single : ∀ ps s, p ≠ Pattern.mk (.or ps) s := fun ps s eq => alt ⟨ps,s,eq⟩
        have branch := path.branches visit recorded _ (.head _)
        obtain ⟨r,hit,ready,test,read⟩ := plan path single branch branch.checked
        obtain ⟨a,bound⟩ := boundValue (body := fun env => trAt k Φ env r.cx τ body)
          ready (child path single branch hit ready)
        cases yes : r.isTrue with
        | true => exact ⟨a,.stop single hit bound yes⟩
        | false =>
          obtain ⟨tail,more⟩ := ih rest (.next path single hit yes)
          exact ⟨_,.test single hit bound yes read more⟩
  exact go n xs .start

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
