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

theorem arguments {ps name sp vs}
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

theorem Setup.directState {key p loc outer}
    (setup : Setup d s (.mk (.call (.mk (.path p) loc) args) outer) key t) :
    t = s := by
  cases setup with
  | direct lookup => exact qualify _ lookup

theorem Setup.genericCalls {key p ts mem loc outer}
    (setup : Setup d s (.mk (.call (.mk (.genericPath p ts (some mem)) loc) args) outer) key t) :
    ∃ base id u, (Check.instGenericAt d base ts loc).run s = .ok (.def_ id,u) ∧
      (Check.ensureMonoAt d id).run u = .ok ((),t) := by
  cases setup with
  | generic lookup inst ensure read =>
    cases qualify _ lookup
    cases read
    exact ⟨_,_,_,inst,ensure⟩

theorem Setup.methodCalls {key x name outer}
    (setup : Setup d s (.mk (.method x name args) outer) key t) :
    Children (some x) args s t := by
  cases setup with
  | method recv defn ensure lookup =>
    cases defKey _ _ defn
    cases Calls.method _ _ _ lookup
    split at ensure
    · exact .trans (.receiver rfl recv) (.ensure ensure)
    cases ensure
    exact .receiver rfl recv

theorem negativeDirect {p loc outer}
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

/-- A generic probe can instantiate a type and ensure its implementation
even when it never reaches an action. No argument checks survive a miss. -/
theorem negativeGeneric {p ts mem loc outer}
    (probe : (Check.actionCallAt (d+1)
      (.mk (.call (.mk (.genericPath p ts (some mem)) loc) args) outer)).run s =
      .ok (none,t)) :
    t = s ∨ ∃ base ty u, (Check.instGenericAt d base ts loc).run s = .ok (ty,u) ∧
      (t = u ∨ ∃ id, ty = .def_ id ∧ (Check.ensureMonoAt d id).run u = .ok ((),t)) := by
  rw [Check.actionCallAt.eq_def] at probe
  dsimp only at probe
  obtain ⟨base,_,lookup,rest⟩ := bindRun probe
  cases qualify p lookup
  obtain ⟨_,_,get,rest⟩ := bindRun rest
  cases get
  split at rest
  case' isFalse => cases rest; exact .inl rfl
  obtain ⟨ty,u,inst,rest⟩ := bindRun rest
  refine .inr ⟨base,ty,u,inst,?_⟩
  split at rest
  case' h_2 => cases rest; exact .inl rfl
  obtain ⟨⟨⟩,_,ensure,rest⟩ := bindRun rest
  obtain ⟨_,_,defn,rest⟩ := bindRun rest
  cases defn
  obtain ⟨_,_,get,rest⟩ := bindRun rest
  cases get
  split at rest
  · obtain ⟨_,_,_,last⟩ := bindRun rest
    obtain ⟨_,_,_,ret⟩ := bindRun last
    cases ret
  cases rest
  exact .inr ⟨_,rfl,ensure⟩

theorem negativeMethod {x y outer}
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

namespace Setup
open BodyHistory
variable {α β : Type}

/-- A declaration may resolve names in its home unit, but has no
specialized owner while the nested computation runs. -/
def Quiet (f : M α) := ∀ ⦃s t a⦄, f.run s = .ok (a,t) →
  ∀ i, t.monoRes.get? i = s.monoRes.get? i

private theorem seq {x : M α} {f : α → M β}
    (h : Quiet x) (k : ∀ a, Quiet (f a)) : Quiet (x >>= f) := by
  intro s t b run i
  obtain ⟨a,u,r,tail⟩ := bindRun run
  exact (k a tail i).trans (h r i)

private theorem loop {xs : List α} {init : β} {f : α → β → M (ForInStep β)}
    (h : ∀ a c, Quiet (f a c)) : Quiet (forIn xs init f) := by
  induction xs generalizing init with
  | nil => intro s t b run i; cases run; rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (h _ _)
    intro n; cases n
    · intro s t b run i; cases run; rfl
    · apply ih

private theorem getState : Quiet (get : M St) := by intro s t a h i; cases h; rfl
private theorem ret {a : α} : Quiet (pure a) := by intro s t a h i; cases h; rfl
private theorem change {f : St → St} (ok : ∀ s, (f s).monoRes = s.monoRes) :
    Quiet (modify f : M Unit) := by intro s t a h i; cases h; simp only [ok]

theorem declaration {f : M α} {i sub} (h : ∀ r, Log.From false r f) :
    Quiet (Check.inDeclaration i sub f) := by
  intro s t a run addr
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,z⟩,good,last⟩ := bindResult run
  cases last
  have inside : ∀ r, Log.From false r (Check.inUnit i (Check.withSubst sub (Check.withSelfTy none
      (Check.withBody (Check.freshBody .fn) f)))) :=
    fun _ => Log.Safe.inUnit fun _ => Log.Safe.withSubst fun _ => Log.Safe.withSelfTy
      fun _ => Log.Safe.withBody (h _)
  have p := inside _ (.refl _) (Pass.uncatch good (fun _ => ⟨_,rfl⟩))
  exact p.other addr.1 (by simp [Log.owner]) addr.2

private theorem atHome {i name} : Quiet (Check.inUnit i (Check.q name)) := by
  intro s t a run addr
  obtain ⟨_,h,rfl⟩ := Pass.inUnitEffect run
  cases h; rfl

private theorem branch {p : Prop} [Decidable p] {f g : M α} (l : Quiet f) (r : Quiet g) :
    Quiet (if p then f else g) := by split <;> assumption

local macro "setup_quiet" h:ident h':ident : tactic => `(tactic|
  repeat' first
    | with_reducible exact ret
    | with_reducible exact getState
    | with_reducible exact atHome
    | with_reducible apply branch
    | with_reducible apply loop
    | with_reducible apply seq
    | with_reducible apply change; intro; rfl
    | with_reducible apply $h
    | with_reducible apply $h'
    | split | intro x)

theorem matching (n : Nat) (i params pat ty sub) :
    Quiet (Check.matchPatAt n i params pat ty sub) := by
  induction n generalizing i params pat ty sub with
  | zero => intro s t a h; rw [Check.matchPatAt.eq_def] at h; contradiction
  | succ n ih =>
    have home : ∀ i sub t, Quiet (Check.inDeclaration i sub (Check.tyAt n t)) :=
      fun _ _ _ => declaration ((Log.step n).tyAt _ false)
    rw [Check.matchPatAt.eq_def]
    dsimp only
    setup_quiet ih home

theorem displayQuiet (t : Check.Ty) : Quiet (Check.showTy t) := by
  intro s u v h i
  cases display _ h
  rfl

theorem stamp (n i imp ty sub) : Quiet (Check.stampImplAt n i imp ty sub) := by
  cases n with
  | zero => intro s t a h; rw [Check.stampImplAt.eq_def] at h; contradiction
  | succ n =>
    have ih := Log.step n
    rw [Check.stampImplAt.eq_def]
    apply seq (displayQuiet _)
    intro name
    apply declaration
    check_log

theorem ensure (n id) : Quiet (Check.ensureMonoAt n id) := by
  cases n with
  | zero => intro s t a h; rw [Check.ensureMonoAt.eq_def] at h; contradiction
  | succ n =>
    rw [Check.ensureMonoAt.eq_def]
    dsimp only
    setup_quiet matching stamp

theorem pureMethod (n t name) : Quiet (Check.pureMethodAt n t name) := by
  cases n with
  | zero => intro s t a h; rw [Check.pureMethodAt.eq_def] at h; contradiction
  | succ n =>
    rw [Check.pureMethodAt.eq_def]
    apply seq (displayQuiet _)
    intro key
    dsimp only
    setup_quiet matching stamp

private theorem rangeLoop {xs : Std.Legacy.Range} {init : β} {f : Nat → β → M (ForInStep β)}
    (h : ∀ a c, Quiet (f a c)) : Quiet (forIn xs init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop h

private theorem failure {e : Check.Diag} : Quiet (throw e : M α) := by
  intro s t a h; contradiction

private theorem showAll (tys : List Check.Ty) : Quiet (tys.mapM Check.showTy) := by
  intro s t a run i
  cases Query.map (xs := tys) (fun t _ => display t) run
  rfl

theorem scopePath (p) : Quiet (Check.scopedPath p) := by
  unfold Check.scopedPath
  setup_quiet ret ret

theorem qualify (p) : Quiet (Check.qualify p) := by
  unfold Check.qualify
  setup_quiet scopePath ret

private theorem scalar (name) : Quiet (Check.scalarType? name) := by
  unfold Check.scalarType? Check.q Check.unit
  setup_quiet ret ret

theorem result (x y) : Quiet (Check.resultTy x y) := by
  unfold Check.resultTy
  setup_quiet displayQuiet ret

local macro "types_quiet" : tactic => `(tactic|
  repeat' first
    | with_reducible exact ret
    | with_reducible exact getState
    | with_reducible exact showAll _
    | with_reducible exact scalar _
    | (with_reducible apply declaration); check_log
    | with_reducible apply branch
    | with_reducible apply rangeLoop
    | with_reducible apply seq
    | with_reducible apply change; intro; rfl
    | exact failure
    | split | intro x)

theorem instantiate (d key tys sp) : Quiet (Check.instTysAt d key tys sp) := by
  cases d with
  | zero => intro s t a h; rw [Check.instTysAt.eq_def] at h; contradiction
  | succ n =>
    have ih := Log.step n
    rw [Check.instTysAt.eq_def]
    dsimp only
    types_quiet

theorem alias (d key name) : Quiet (Check.typeNamedAt d key name) := by
  cases d with
  | zero => intro s t a h; rw [Check.typeNamedAt.eq_def] at h; contradiction
  | succ n =>
    have ih := Log.step n
    rw [Check.typeNamedAt.eq_def]
    dsimp only
    unfold Check.q Check.unit
    types_quiet

theorem named (d name) : Quiet (Check.namedTypeAt d name) := by
  cases d with
  | zero => intro s t a h; rw [Check.namedTypeAt.eq_def] at h; contradiction
  | succ n =>
    rw [Check.namedTypeAt.eq_def]
    dsimp only
    unfold Check.q Check.unit
    setup_quiet alias ret

theorem receiverKey (d ty) : Quiet (Check.defKey?At d ty) := by
  intro s t a h i
  cases defKey d ty h
  rfl

theorem methodKey (ty name v) : Quiet (Check.methodKey ty name v) := by
  intro s t a h i
  cases Calls.method ty name v h
  rfl

end Setup

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Calls
