import Pipeline.Surface.Tr.Whole.Records.BodyHistory

/-! F0019, #440. State-independent parts of let annotation replay. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory

namespace Guard

theorem scopeEq {b m : St} (units : b.units = m.units) (u : Nat) (xs : List Ident) :
    Check.scopedPath.go b u xs = Check.scopedPath.go m u xs := by
  induction u, xs using Check.scopedPath.go.induct b with
  | case1 u h a tail c hit ih =>
    rw [Check.scopedPath.go.eq_def b, Check.scopedPath.go.eq_def m, ← units]
    simp only [hit, ih]
  | case2 u h a tail miss =>
    rw [Check.scopedPath.go.eq_def b, Check.scopedPath.go.eq_def m, ← units]
    simp only [miss]
  | case3 u r h =>
    rw [Check.scopedPath.go.eq_def b, Check.scopedPath.go.eq_def m]
    split <;> first | rfl | exact False.elim (h _ _ _ rfl)

end Guard

namespace Annotation

/-- Only paths, trait selection and nonliteral endpoints can require
lookup agreement. A tuple inherits the obligations of its components. -/
inductive NeedsLookup : TypeExpr → Prop where
  | path {p args sp} : NeedsLookup (.mk (.path p args) sp)
  | anyTrait {p args sp} : NeedsLookup (.mk (.anyTrait p args) sp)
  | range {lo hi incl sp} (other : ¬ ∃ a b s t,
      lo = .mk (.int a) s ∧ hi = .mk (.int b) t) : NeedsLookup (.mk (.range lo hi incl) sp)
  | component {xs x sp} (mem : x ∈ xs) (child : NeedsLookup x) :
      NeedsLookup (.mk (.tuple xs) sp)

theorem boundIdentity {s t : St} (pay : Check.BoundPayload)
    (units : s.units = t.units) (consts : s.consts = t.consts)
    (sub : s.tySubst = t.tySubst) (self : s.selfTy? = t.selfTy?) :
    Check.boundId s pay = Check.boundId t pay := by
  simp only [Check.boundId,Check.boundScope,Guard.scopeEq units,units,consts,sub,self]

private theorem recorded {s t : St} {pay : Check.BoundPayload} {name key : String}
    (run : Check.recordBound s pay name = .ok (key,t)) :
    key = (Check.boundId t pay).key ∧ s.cur = t.cur := by
  unfold Check.recordBound at run
  dsimp only at run
  repeat' first | split at run | contradiction | (cases run; exact ⟨congrArg Check.BoundId.key
    (boundIdentity (s := s) pay rfl rfl rfl rfl),rfl⟩)

/-- A successful endpoint check returns the identity at the actual write
site, even when an earlier write supplied the cached payload. -/
theorem endpoint {d e dec key s t}
    (run : (Check.boundConstAt d e dec).run s = .ok (key,t)) :
    key = (Check.boundId t (Check.boundPayload e t.cur dec)).key := by
  cases d with
  | zero => rw [Check.boundConstAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.boundConstAt.eq_def] at run
    dsimp only at run
    obtain ⟨v,_,_,rest⟩ := bindRun run
    split at rest
    all_goals
      obtain ⟨name,u,_,last⟩ := bindRun rest
      rw [StateT.run_bind,StateT.run_get,pure_bind] at last
      obtain ⟨⟨k,z⟩,_,write,ret⟩ := bindRun last
      cases ret
      generalize payload : Check.boundPayload e u.cur _ = pay at write ⊢
      cases check : Check.recordBound u pay name with
      | error => rw [check] at write; contradiction
      | ok pair =>
        obtain ⟨_,_⟩ := pair
        rw [check] at write
        cases write
        obtain ⟨result,cur⟩ := recorded check
        rw [← cur,payload]
        exact result

/-- Includes the exclusive endpoint whose decrement cannot be folded. -/
theorem literalBound {d f n sp dec key key' s t u v}
    (left : (Check.boundConstAt d (.mk (.int n) sp) dec).run s = .ok (key,u))
    (right : (Check.boundConstAt f (.mk (.int n) sp) dec).run t = .ok (key',v)) :
    key = key' := by
  rw [endpoint left,endpoint right]
  cases dec with
  | false => rfl
  | true =>
    simp only [Check.boundPayload]
    split <;> rfl

private theorem components {xs : List TypeExpr} {d f s t u v as bs}
    (one : ∀ x ∈ xs, ∀ {a b i j l r},
      (Check.tyAt d x).run i = .ok (a,l) → (Check.tyAt f x).run j = .ok (b,r) → a = b)
    (left : (xs.mapM (Check.tyAt d)).run s = .ok (as,u))
    (right : (xs.mapM (Check.tyAt f)).run t = .ok (bs,v)) : as = bs := by
  induction xs generalizing s t u v as bs with
  | nil => cases left; cases right; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at left right
    obtain ⟨_,_,a,l⟩ := bindRun left
    obtain ⟨_,_,b,r⟩ := bindRun right
    obtain ⟨_,_,ls,lt⟩ := bindRun l
    obtain ⟨_,_,rs,rt⟩ := bindRun r
    cases lt; cases rt
    rw [one x (.head _) a b, ih (fun y m => one y (.tail _ m)) ls rs]

/-- No equality of checker states, caches or recursion budgets is needed. -/
theorem same {d f te s t u v a b} (plain : ¬ NeedsLookup te)
    (left : (Check.tyAt d te).run s = .ok (a,u))
    (right : (Check.tyAt f te).run t = .ok (b,v)) : a = b := by
  induction d generalizing f te s t u v a b with
  | zero => rw [Check.tyAt.eq_def] at left; contradiction
  | succ d ih =>
    cases f with
    | zero => rw [Check.tyAt.eq_def] at right; contradiction
    | succ f =>
      obtain ⟨k,sp⟩ := te
      cases k with
      | path => exact (plain .path).elim
      | anyTrait => exact (plain .anyTrait).elim
      | fnType => rw [Check.tyAt.eq_def] at left; contradiction
      | range lo hi incl =>
        obtain ⟨i,j,p,q,rfl,rfl⟩ := Classical.byContradiction (fun bad => plain (.range bad))
        rw [Check.tyAt.eq_def] at left right
        obtain ⟨_,_,ll,lr⟩ := bindRun left
        obtain ⟨_,_,rl,rr⟩ := bindRun right
        obtain ⟨_,_,lh,lt⟩ := bindRun lr
        obtain ⟨_,_,rh,rt⟩ := bindRun rr
        cases lt; cases rt
        rw [literalBound ll rl, literalBound lh rh]
      | tuple xs =>
        rw [Check.tyAt.eq_def] at left right
        obtain ⟨_,_,l,lt⟩ := bindRun left
        obtain ⟨_,_,r,rt⟩ := bindRun right
        cases lt; cases rt
        exact congrArg Check.Ty.tuple (components (fun _ mem =>
          ih (fun lookup => plain (.component mem lookup))) l r)

end Annotation
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
