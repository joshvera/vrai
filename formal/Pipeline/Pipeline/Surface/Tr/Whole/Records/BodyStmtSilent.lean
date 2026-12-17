import Pipeline.Surface.Tr.Whole.Records.BodyStmtValue

/-! F0019, #440. When a builtin completes without dispatch, isolate
the recursive checks that can still contribute a resolution. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Calls
open _root_.Surface
open _root_.Surface.Check (St V M)
open BodyHistory (bindRun)

variable {s t u : St} {d : Nat} {e : Expr} {args : List Arg}
  {recv : Option Expr} {w : Option Check.Ty} {v : V}

private def Query {α : Type} (f : M α) :=
  ∀ ⦃s a t⦄, f.run s = .ok (a,t) → t = s

private theorem Query.seq {α β : Type} {f : M α} {g : α → M β}
    (a : Query f) (b : ∀ x, Query (g x)) : Query (f >>= g) := by
  intro s x t run
  obtain ⟨_,_,l,r⟩ := bindRun run
  exact (b _ r).trans (a l)

private theorem Query.map {α β : Type} {xs : List α} {f : α → M β}
    (q : ∀ x ∈ xs, Query (f x)) : Query (xs.mapM f) := by
  induction xs with
  | nil => intro s x t run; cases run; rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    obtain ⟨h,r⟩ := List.forall_mem_cons.mp q
    exact h.seq fun _ => Query.seq (ih r) fun _ => by intro s a t run; cases run; rfl

private theorem Query.ret {α : Type} {x : α} : Query (pure x) := by
  intro s a t run; cases run; rfl

private theorem Query.read : Query (get : M St) := by intro s a t run; cases run; rfl

local macro "only_reads" : tactic => `(tactic|
  repeat' first
    | exact Query.ret | exact Query.read | assumption
    | apply Query.seq | apply Query.map | split | intro a)

private theorem display (ty : Check.Ty) : Query (Check.showTy ty) := by
  induction ty using Check.showTy.induct <;> rw [Check.showTy]
  all_goals try unfold Check.defOf
  all_goals only_reads
  all_goals solve_by_elim

private theorem defKey (d : Nat) (ty : Check.Ty) : Query (Check.defKey?At d ty) := by
  cases d with
  | zero => intro s a t run; rw [Check.defKey?At] at run; contradiction
  | succ n =>
    rw [Check.defKey?At.eq_def]
    dsimp only
    split
    · unfold Check.defOf; only_reads
    · exact Query.seq (display _) fun _ => Query.ret
    · exact Query.ret

private theorem positional (xs : List Arg) : Query (Check.positional xs) := by
  unfold Check.positional
  induction xs with
  | nil => intro s a t run; cases run; rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    cases x with
    | mk name e =>
      cases name with
      | none => exact ih
      | some => intro s a t run; contradiction

/-- The receiver may run twice with different depths. The probe can
also force an instance before finding that a method is not an action. -/
inductive Children (recv : Option Expr) (args : List Arg) : St → St → Prop where
  | refl (s : St) : Children recv args s s
  | receiver {x d s v t} (atRecv : recv = some x)
      (run : (Check.exprAt d x none).run s = .ok (v,t)) : Children recv args s t
  | argument {name x d w s v t} (atArg : Arg.mk name x ∈ args)
      (run : (Check.exprAt d x w).run s = .ok (v,t)) : Children recv args s t
  | ensure {d id s t} (run : (Check.ensureMonoAt d id).run s = .ok ((),t)) :
      Children recv args s t
  | trans {s u t : St} : Children recv args s u → Children recv args u t → Children recv args s t

private theorem arguments {ps name sp vs}
    (run : (Check.callArgsAt d args ps name sp).run s = .ok (vs,t)) :
    Children recv args s t := by
  cases d with
  | zero => rw [Check.callArgsAt] at run; contradiction
  | succ n =>
    rw [Check.callArgsAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,pre,calls⟩ := bindRun run
    clear run
    cases positional args pre
    clear pre
    split at calls
    · contradiction
    generalize h : args.zip ps = pairs at calls
    have members : ∀ a ∈ pairs, a.1 ∈ args := by
      subst pairs; exact fun _ mem => List.of_mem_zip mem |>.1
    clear h
    induction pairs generalizing vs s with
    | nil => rw [List.mapM_nil] at calls; cases calls; exact .refl _
    | cons pair pairs ih =>
      obtain ⟨⟨a,x⟩,ty⟩ := pair
      rw [List.mapM_cons] at calls
      obtain ⟨_,_,expr,rest⟩ := bindRun calls
      obtain ⟨_,_,next,ret⟩ := bindRun rest
      cases ret
      exact .trans (.argument (members _ (.head _)) expr)
        (ih next (fun _ h => members _ (.tail _ h)))

private theorem qualify (p : Path) : Query (Check.qualify p) := by
  unfold Check.qualify Check.scopedPath
  only_reads

private theorem method (ty name : String) (r : V) : Query (Check.methodKey ty name r) := by
  unfold Check.methodKey
  dsimp only
  only_reads

private theorem negativeDirect {p loc outer}
    (probe : (Check.actionCallAt d (.mk (.call (.mk (.path p) loc) args) outer)).run s =
      .ok (none,t)) : t = s := by
  cases d with
  | zero => rw [Check.actionCallAt] at probe; contradiction
  | succ n =>
    rw [Check.actionCallAt.eq_def] at probe
    dsimp only at probe
    obtain ⟨_,_,lookup,rest⟩ := bindRun probe
    cases qualify p lookup
    obtain ⟨_,_,get,rest⟩ := bindRun rest
    cases get
    split at rest
    · obtain ⟨_,_,_,last⟩ := bindRun rest
      obtain ⟨_,_,_,ret⟩ := bindRun last
      cases ret
    · cases rest; rfl

private theorem negativeMethod {x y outer}
    (probe : (Check.actionCallAt d (.mk (.method x y args) outer)).run s = .ok (none,t)) :
    Children (some x) args s t := by
  cases d with
  | zero => rw [Check.actionCallAt] at probe; contradiction
  | succ n =>
    rw [Check.actionCallAt.eq_def] at probe
    dsimp only at probe
    obtain ⟨r,_,receiver,rest⟩ := bindRun probe
    obtain ⟨_,_,defn,rest⟩ := bindRun rest
    cases defKey n _ defn
    have pre : Children (some x) args s _ := .receiver rfl receiver
    split at rest
    case' h_2 => cases rest; exact pre
    split at rest
    case' h_1 =>
      obtain ⟨⟨⟩,_,ensure,rest⟩ := bindRun rest
      replace pre := pre.trans (.ensure ensure)
    all_goals
      obtain ⟨_,_,lookup,rest⟩ := bindRun rest
      cases method _ _ _ lookup
      obtain ⟨_,_,get,rest⟩ := bindRun rest
      cases get
      split at rest
      · split at rest
        · obtain ⟨_,_,bad,_⟩ := bindRun rest
          contradiction
        · obtain ⟨_,_,_,endArgs⟩ := bindRun rest
          obtain ⟨_,_,_,ret⟩ := bindRun endArgs
          cases ret
      · cases rest; exact pre

theorem probeChildren {sp} (site : CallSite e sp recv args)
    (skip : MaySkip d t w e) (probe : (Check.actionCallAt d e).run s = .ok (none,t)) :
    Children recv args s t := by
  cases skip <;> cases site
  · cases negativeDirect probe; exact .refl _
  · exact negativeMethod probe

theorem builtinChildren {sp} (site : CallSite e sp recv args)
    (skip : MaySkip (d+4) s w e)
    (allowed : ∀ p loc outer, e = .mk (.call (.mk (.path p) loc) args) outer →
      ["maps","enabled","steps_to"].contains (Check.pathText p) ≠ true)
    (body : (Check.exprBodyAt (d+2) e w).run s = .ok (v,t)) :
    Children recv args s t := by
  cases skip with
  | direct builtin =>
    cases site
    rw [Check.exprBodyAt.eq_def] at body
    have ok := allowed _ _ _ rfl
    rcases builtin with mapped | enabled | steps | ⟨_,arg,a,u,rfl,expr,call⟩
    · exact (ok (by simp [mapped])).elim
    · exact (ok (by simp [enabled])).elim
    · exact (ok (by simp [steps])).elim
    · cases body.symm.trans call
      exact .argument (.head _) expr
  | method builtin =>
    cases site
    rw [Check.exprBodyAt.eq_def] at body
    obtain ⟨r,a,b,ps,vs,y,u,receiver,defn,check,methodRun,_⟩ := builtin
    cases body.symm.trans methodRun
    cases defKey _ _ defn
    exact .trans (.receiver rfl receiver) (arguments check)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Calls
