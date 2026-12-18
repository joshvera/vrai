import Pipeline.Surface.Tr.Whole.Records.BodyRecordOwner
import Pipeline.Surface.Tr.Whole.Records.CheckerExpr
import Pipeline.Surface.Tr.Whole.Records.CheckerAliases

/-! F0019, #440. Path checks may fill the alias, constant type or
range bound caches. On success they preserve the enclosing lexical context. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory (bindRun bindResult)
open BodyHistory.Pass (step aliasRun uncatch inUnitEffect)

variable {α β : Type} {d : Nat} {key : String} {s : Span} {p : _root_.Surface.Path}
  {w : Option Check.Ty}

def KeepsScope (f : M α) : Prop :=
  ∀ {a x z}, f.run a = .ok (x,z) → z.body = a.body ∧ z.within = a.within

private theorem KeepsScope.bind {f : M α} {k : α → M β}
    (first : KeepsScope f) (next : ∀ x, KeepsScope (k x)) : KeepsScope (f >>= k) := by
  intro a y z run
  obtain ⟨x,m,h,t⟩ := bindRun run
  exact ⟨(next x t).1.trans (first h).1,(next x t).2.trans (first h).2⟩

/-- Recover the actual check under the declaration's substitution
and the two type tables across the scope restoration. -/
theorem declarationRun {i sub} {f : M α} {a z : St} {x : α}
    (run : (Check.inDeclaration i sub f).run a = .ok (x,z)) :
    z.body = a.body ∧ z.within = a.within ∧
      ∃ u v, f.run u = .ok (x,v) ∧ u.cur = i ∧ u.tySubst = sub ∧
        u.types = a.types ∧ v.types = z.types := by
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,_⟩,inside,last⟩ := bindResult run
  cases last
  obtain ⟨_,h,rfl⟩ := inUnitEffect (uncatch inside (fun _ => ⟨_,rfl⟩))
  simp only [Check.withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    StateT.run_pure] at h
  obtain ⟨⟨_,_⟩,subRun,last⟩ := bindResult h
  cases last
  have self := uncatch subRun (fun _ => ⟨_,rfl⟩)
  simp only [Check.withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,
    StateT.run_pure] at self
  obtain ⟨⟨_,_⟩,selfRun,last⟩ := bindResult self
  cases last
  have h := uncatch selfRun (fun _ => ⟨_,rfl⟩)
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at h
  obtain ⟨⟨_,_⟩,inner,finish⟩ := bindResult h
  cases finish
  have ok := uncatch inner (fun _ => ⟨_,rfl⟩)
  exact ⟨rfl,rfl,_,_,ok,rfl,rfl,rfl,rfl⟩

private theorem declarationScope {i sub} {f : M α} :
    KeepsScope (Check.inDeclaration i sub f) := by
  intro a x z run
  obtain ⟨body,owner,_⟩ := declarationRun run
  exact ⟨body,owner⟩

private theorem aliasScope {x} : KeepsScope (Check.typeNamedAt d key x) := by
  intro a v z run
  cases d with
  | zero => rw [Check.typeNamedAt] at run; contradiction
  | succ i =>
    obtain ⟨_,owner,body,_⟩ := aliasRun (step i).bareAliasStepAt (step i).tyAt run
    exact ⟨body,owner⟩

theorem noteScope {r} : KeepsScope (Check.noteRes s r) := by
  intro a v z h
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at h
  repeat' first | cases h | split at h
  all_goals exact ⟨rfl,rfl⟩

private theorem constantScope : KeepsScope (Check.constTyAt d key s) := by
  intro a v z run
  cases d with
  | zero => rw [Check.constTyAt] at run; contradiction
  | succ d =>
    rw [Check.constTyAt.eq_def] at run
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · cases run; exact ⟨rfl,rfl⟩
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · rw [StateT.run_bind,StateT.run_modify,pure_bind] at run
      obtain ⟨_,_,check,finish⟩ := bindRun run
      cases finish
      have restored := declarationScope check
      exact restored
    contradiction

private theorem scopeGet : KeepsScope (get : M St) := by
  intro a x z h; cases h; exact ⟨rfl,rfl⟩

private theorem scopePure {x : α} : KeepsScope (pure x) := by
  intro a v z h; cases h; exact ⟨rfl,rfl⟩

theorem scopeVariants {t} : KeepsScope (Check.variantCtors t) := by
  intro a v z h
  cases t <;> simp only [Check.variantCtors,Check.defOf,StateT.run_bind,StateT.run_get,
    StateT.run_pure,pure_bind] at h
  all_goals repeat' first | cases h | split at h
  all_goals exact ⟨rfl,rfl⟩

private theorem scopePath : KeepsScope (Check.scopedPath p) := by
  intro a x z h; cases h; exact ⟨rfl,rfl⟩

private theorem scopeIf {p : Prop} [Decidable p] {f g : M α}
    (yes : KeepsScope f) (no : KeepsScope g) : KeepsScope (if p then f else g) := by
  split <;> assumption

local macro "path_scope" : tactic => `(tactic|
  repeat' first
    | with_reducible exact scopeGet
    | with_reducible exact scopePure
    | with_reducible exact aliasScope
    | with_reducible exact constantScope
    | with_reducible exact noteScope
    | with_reducible exact scopeVariants
    | with_reducible exact scopePath
    | with_reducible apply KeepsScope.bind
      rotate_left
      intro a
    | with_reducible apply scopeIf
    | split
    | solve | intro a v z h; contradiction)

set_option maxHeartbeats 1000000 in
theorem resolverScope : KeepsScope (Check.resolveCtorAt d p w) := by
  cases d with
  | zero => intro a v z h; rw [Check.resolveCtorAt] at h; contradiction
  | succ d =>
    rw [Check.resolveCtorAt.eq_def]
    dsimp only
    path_scope

theorem qualifyScope : KeepsScope (Check.qualify p) := by
  unfold Check.qualify
  path_scope

private theorem lookupScope : KeepsScope (Check.lookup key) := by
  intro a v z h; cases h; exact ⟨rfl,rfl⟩

private theorem usedScope : KeepsScope (Check.usedCtor key) := by
  intro a v z h; cases h; exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1600000 in
/-- Includes locals, atoms, lazy constants and resolved constructors.
The input and output can differ in both type and resolution tables. -/
theorem pathScope : KeepsScope (Check.pathExprAt d p w) := by
  cases d with
  | zero => intro a v z h; rw [Check.pathExprAt] at h; contradiction
  | succ d =>
    rw [Check.pathExprAt.eq_def]
    dsimp only
    path_scope
    all_goals first | exact resolverScope | exact qualifyScope | exact lookupScope | exact usedScope

private theorem endpointScope {body e} :
    KeepsScope (Check.withBody body (Check.exprAt d e w)) := by
  intro a v z run
  simp only [Check.withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,_⟩,inside,last⟩ := bindResult run
  cases last
  have checked := uncatch inside (fun _ => ⟨_,rfl⟩)
  exact ⟨rfl,congrArg BodyHistory.Slots.Mode.within (exprMode checked)⟩

private theorem textScope (n : Nat) (e : SExpr) : KeepsScope (Check.boundText.text n e) := by
  induction n, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; path_scope; all_goals first | assumption | exact qualifyScope)
          | (simp only [Check.boundText.text]; path_scope)

private theorem boundTextScope {e dec} : KeepsScope (Check.boundText e dec) := by
  unfold Check.boundText
  path_scope
  all_goals exact textScope _ _

private theorem boundWriteScope {a z y : St} {k p name}
    (hit : (liftM (Check.recordBound a p name) : M _).run a = .ok ((k,z),y)) :
    z.body = a.body ∧ z.within = a.within := by
  cases h : Check.recordBound a p name with
  | error d => rw [h] at hit; contradiction
  | ok val =>
    obtain ⟨_,_⟩ := val
    rw [h] at hit
    cases hit
    unfold Check.recordBound at h
    dsimp only at h
    repeat' first | cases h | split at h
    all_goals exact ⟨rfl,rfl⟩

/-- Both literal and computed endpoints restore the caller's scope.
Recording an exclusive upper bound can still add a new table entry. -/
theorem boundScope {e dec} : KeepsScope (Check.boundConstAt d e dec) := by
  cases d with
  | zero => intro a v z h; rw [Check.boundConstAt] at h; contradiction
  | succ d =>
    rw [Check.boundConstAt.eq_def]
    dsimp only
    apply KeepsScope.bind endpointScope
    intro v
    split <;> apply KeepsScope.bind
    all_goals try exact scopePure
    all_goals try exact boundTextScope
    all_goals
      intro name a key t ok
      rw [StateT.run_bind,StateT.run_get,pure_bind] at ok
      dsimp only at ok
      obtain ⟨⟨k,z⟩,y,hit,rest⟩ := bindRun ok
      cases rest
      exact boundWriteScope hit

private theorem KeepsScope.map {f : α → M β} {xs : List α}
    (keep : ∀ x ∈ xs, KeepsScope (f x)) : KeepsScope (xs.mapM f) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact scopePure
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply KeepsScope.bind (keep x (by simp))
    intro y
    apply KeepsScope.bind (ih (fun z h => keep _ (List.mem_cons_of_mem _ h)))
    intro ys
    exact scopePure

theorem showScope (t : Check.Ty) : KeepsScope (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy]
  all_goals path_scope
  all_goals first
    | assumption
    | apply KeepsScope.map; assumption
    | unfold Check.defOf; path_scope

private theorem namedScope {name} : KeepsScope (Check.namedTypeAt d name) := by
  cases d with
  | zero => intro a v z h; rw [Check.namedTypeAt] at h; contradiction
  | succ d =>
    rw [Check.namedTypeAt.eq_def]
    dsimp only [Check.q,Check.unit]
    path_scope

private theorem resultScope {x y} : KeepsScope (Check.resultTy x y) := by
  unfold Check.resultTy
  dsimp only
  path_scope
  all_goals first | exact showScope _ | (intro a v z h; cases h; exact ⟨rfl,rfl⟩)

set_option maxHeartbeats 1000000 in
private theorem instanceScope {ts} : KeepsScope (Check.instTysAt d key ts s) := by
  cases d with
  | zero => intro a v z h; rw [Check.instTysAt] at h; contradiction
  | succ d =>
    rw [Check.instTysAt.eq_def]
    dsimp only
    path_scope
    all_goals first
      | exact declarationScope
      | exact KeepsScope.map (fun x _ => showScope x)
      | (intro a v z h; cases h; exact ⟨rfl,rfl⟩)

private structure TypeScope (d : Nat) : Prop where
  ty : ∀ t, KeepsScope (Check.tyAt d t)
  generic : ∀ name args sp, KeepsScope (Check.instGenericAt d name args sp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem typeScope (d : Nat) : TypeScope d := by
  induction d with
  | zero =>
    constructor
    · intro t a v z h; rw [Check.tyAt] at h; contradiction
    · intro name args sp a v z h; rw [Check.instGenericAt] at h; contradiction
  | succ d ih =>
    constructor
    · intro t
      rw [Check.tyAt.eq_def]
      dsimp only
      path_scope
      all_goals first
        | exact qualifyScope
        | exact boundScope
        | exact namedScope
        | exact resultScope
        | exact ih.ty _
        | exact ih.generic _ _ _
        | exact KeepsScope.map (fun x _ => ih.ty x)
    · intro name args sp
      rw [Check.instGenericAt.eq_def]
      dsimp only
      path_scope
      all_goals first | exact instanceScope | exact KeepsScope.map (fun x _ => ih.ty x)

theorem instGenericScope {args} : KeepsScope (Check.instGenericAt d key args s) :=
  (typeScope d).generic _ _ _

/-- A generic constructor may allocate an instance or check an alias
target. It can also check range endpoints in its type arguments. -/
theorem genericScope {args member} :
    KeepsScope (Check.exprBodyAt (d+1) (.mk (.genericPath p args member) s) w) := by
  rw [Check.exprBodyAt.eq_def]
  dsimp only [Expr.k]
  path_scope
  all_goals first | exact qualifyScope | exact instGenericScope

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
