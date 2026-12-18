import Pipeline.Surface.Tr.Whole.Records.BodyMethodSlots

/-! F0019, #440. Recover the argument visits in the committed checker
state, including the parameter type in force at each argument. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V M)
open BodyHistory BodyHistory.Slots
open Operand

namespace Arguments
variable {b z : St} {args : List Arg} {ps : List Check.Ty} {n : Index.Extent}
  {d : Nat} {name : String} {s : Span}

def values (args : List Arg) := args.map fun (.mk _ e) => e

theorem positional {v} (ok : (Check.positional args).run b = .ok (v,z)) : b = z := by
  unfold Check.positional at ok
  induction args with
  | nil => cases ok; rfl
  | cons a args ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨id,e⟩ := a
    cases id
    · exact ih ok
    · contradiction

private theorem mapped {vs}
    (run : ((args.zip ps).mapM fun (Arg.mk _ e,t) => Check.exprAt d e (some t)).run b = .ok (vs,z))
    (len : args.length = ps.length)
    (valid : Index.State (Index.extent b) b)
    (types : Index.Good (Index.extent b) ps) : Order b (values args) z := by
  induction args generalizing ps b vs with
  | nil => cases run; exact .nil
  | cons a args ih =>
    cases ps with
    | nil => simp at len
    | cons t ps =>
      obtain ⟨_,e⟩ := a
      simp only [List.zip_cons_cons,List.mapM_cons] at run
      obtain ⟨v,_,first,rest⟩ := bindRun run
      obtain ⟨_,_,more,done⟩ := bindRun rest
      cases done
      have pair := Index.Good.uncons types
      have dest := Index.Good.some pair.1
      obtain ⟨le,next,_⟩ := (Index.step d).exprAt _ _ dest (Index.Extent.refl _) valid first
      exact .cons first dest (ih more (Nat.succ.inj len) next (Index.Bound.more le pair.2))

theorem order {vs}
    (run : (Check.callArgsAt d args ps name s).run b = .ok (vs,z))
    (valid : Index.State (Index.extent b) b)
    (types : Index.Good (Index.extent b) ps) : Order b (values args) z := by
  cases d with
  | zero => rw [Check.callArgsAt] at run; contradiction
  | succ d =>
    rw [Check.callArgsAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,start,rest⟩ := bindRun run
    cases positional start
    split at rest
    · contradiction
    rename_i eq
    exact mapped rest (by simpa using eq) valid types

/-- Prefix and suffix actions never visit a source expression in the
argument list. Track their effect on an arbitrary protected slot. -/
structure Frame (b z : St) : Prop where
  progress : Pass.Progress true b z
  safe : ∀ {k : Focus}, State k b → State k z

variable {α β : Type} {a : St}

theorem Frame.refl (s : St) : Frame s s := ⟨.refl _,fun h => h⟩
theorem Frame.trans (h : Frame b a) (k : Frame a z) : Frame b z :=
  ⟨h.progress.trans k.progress,fun s => k.safe (h.safe s)⟩

theorem frame [Support α] {p : M α} {v}
    (early : Pass.Safe p) (later : ∀ {k : Focus}, Slots.Safe k p)
    (run : p.run b = .ok (v,z)) : Frame b z :=
  ⟨early.progress run,fun h => (later h run).1⟩

def Trace (args : List Arg) (b z : St) :=
  ∃ a u, Frame b a ∧ Index.State (Index.extent a) a ∧ Order a (values args) u ∧ Frame u z

def Covers (n : Index.Extent) (args : List Arg) (p : M α) :=
  ∀ ⦃b : St⦄, n ≤ Index.extent b → Index.State (Index.extent b) b →
    ∀ ⦃v z⦄, p.run b = .ok (v,z) → Trace args b z

namespace Covers
variable {p : M α} {f : α → M β}

theorem before [Support α] [Index.Bound α] (index : Index.Safe n p)
    (early : Pass.Safe p) (later : ∀ {k : Focus}, Slots.Safe k p)
    (next : ∀ x m, n ≤ m → Index.Good m x → Covers m args (f x)) :
    Covers n args (p >>= f) := by
  intro b le valid v z run
  obtain ⟨x,_,pre,rest⟩ := bindRun run
  obtain ⟨big,ok,h⟩ := index le valid pre
  obtain ⟨_,_,start,tail⟩ := next x _ big h (Index.Extent.refl _) ok rest
  exact ⟨_,_,(frame early (@later) pre).trans start,tail⟩

theorem read {f : St → M α}
    (next : ∀ b, n ≤ Index.extent b → Index.State (Index.extent b) b →
      Covers (Index.extent b) args (f b)) :
    Covers n args (get >>= f) :=
  fun {b} le valid => next b le valid (Index.Extent.refl _) valid

theorem after [Support β] (hit : Covers n args p)
    (early : ∀ x, Pass.Safe (f x)) (later : ∀ {k : Focus} x, Slots.Safe k (f x)) :
    Covers n args (p >>= f) := by
  intro b le valid v z run
  obtain ⟨x,_,start,post⟩ := bindRun run
  obtain ⟨_,_,first,ready,ord,tail⟩ := hit le valid start
  exact ⟨_,_,first,ready,ord,tail.trans (frame (early x) (fun {k} => @later k x) post)⟩

theorem checked (types : Index.Good n ps) :
    Covers n args (Check.callArgsAt d args ps name s) := by
  intro b le valid vs z run
  exact ⟨_,_,.refl _,valid,order run valid (Index.Bound.more le types),.refl _⟩

theorem failure {msg} : Covers n args (Check.err (α := α) s msg) := by
  intro b le valid v z run; contradiction

theorem selfCall {v : V} {m : Ident} {key : String} {out}
    (run : (Check.selfCallAt d v m key args s).run b = .ok (some out,z))
    (valid : Index.State (Index.extent b) b) : Trace args b z := by
  cases d with
  | zero => rw [Check.selfCallAt] at run; contradiction
  | succ d =>
    rw [Check.selfCallAt.eq_def] at run
    obtain ⟨_,_,start,rest⟩ := bindRun run
    cases start
    split at rest
    case h_2 => cases rest
    rename_i ps ret hit
    split at rest
    · cases rest
    obtain ⟨_,_,argsRun,post⟩ := bindRun rest
    have types : Index.Good (Index.extent b) ps.tail := by checker_index
    refine ⟨_,_,.refl _,valid,order argsRun valid types,frame ?_ ?_ post⟩
    · checker_effect
    intro k
    checker_slots

theorem viaSelf {v : V} {m : Ident} {key : String} {f : Option V → M V}
    (none : ∀ (b z : St) (a : V), (f .none).run b ≠ .ok (a,z))
    (some : ∀ x, Pass.Safe (f (.some x))) (safe : ∀ {k : Focus} x, Slots.Safe k (f (.some x))) :
    Covers n args (Check.selfCallAt d v m key args s >>= f) := by
  intro b le valid a z run
  obtain ⟨x,_,first,last⟩ := bindRun run
  cases x with
  | none => exact False.elim (none _ _ _ last)
  | some x =>
    obtain ⟨_,_,pre,start,ord,tail⟩ := selfCall first valid
    exact ⟨_,_,pre,start,ord,tail.trans (frame (some x) (fun {k} => @safe k x) last)⟩

theorem single {e : Expr} {id : Option Ident} {w}
    (types : Index.Good n w) :
    Covers n [.mk id e] (Check.exprAt d e w) := by
  intro b le valid a z run
  exact ⟨_,_,.refl _,valid,.cons run (Index.Bound.more le types) .nil,.refl _⟩

theorem stopped {msg} : Covers n args (Check.err s msg >>= f) := by
  intro b le valid v z run
  obtain ⟨_,_,bad,_⟩ := bindRun run
  contradiction

theorem positions {f : Unit → M α} (next : Covers n args (f ())) :
    Covers n args (Check.positional args >>= f) := by
  intro b le valid v z run
  obtain ⟨⟨⟩,_,start,rest⟩ := bindRun run
  cases positional start
  exact next le valid rest

theorem branch {q : Prop} [Decidable q] {p' : M α}
    (yes : Covers n args p) (no : Covers n args p') :
    Covers n args (if q then p else p') := by split <;> assumption

/-- The maps intrinsic checks its two set arguments directly, in order. -/
theorem pair {x y : Expr} {i j} {f : V → V → M V}
    (early : ∀ a b, Pass.Safe (f a b))
    (later : ∀ {k : Focus} a b, Slots.Safe k (f a b)) :
    Covers n [.mk i x,.mk j y] (do
      let a ← Check.exprAt d x none
      let b ← Check.exprAt d y none
      f a b) := by
  intro b _ valid v z run
  obtain ⟨a,_,first,rest⟩ := bindRun run
  obtain ⟨u,_,second,last⟩ := bindRun rest
  exact ⟨_,_,.refl _,valid,.cons first Index.Good.none (.cons second Index.Good.none .nil),
    frame (early a u) (fun {k} => @later k a u) last⟩

end Covers

private theorem start {x : Expr} {g : V → M V} {v}
    (run : (Check.exprAt d x none >>= g).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b)
    (rest : ∀ r n, Index.Good n r → Covers n args (g r)) :
    ∃ a w, (Check.exprAt d x none).run b = .ok (w,a) ∧ Trace args a z := by
  obtain ⟨w,_,recv,post⟩ := bindRun run
  obtain ⟨_,ok,good⟩ := (Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) valid recv
  exact ⟨_,_,recv,rest w _ good (Index.Extent.refl _) ok post⟩

-- Choose a rule from the outer checker operation. In particular,
-- branch on the current test without simplifying both continuations.
-- The static reachable case checks its singleton with exprAt directly.
open Lean Meta Elab Tactic in
local elab "argument_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  unless t.isAppOf ``Covers do throwError "expected Covers {t.getAppFn.constName?}"
  let e := t.appArg!.consumeMData.headBeta.consumeMData
  if (← matchMatcherApp? e).isSome then
    return ← replaceMainGoal (← Split.splitMatch g e)
  if e.isAppOf ``ite then return ← replaceMainGoal (← g.applyConst ``Covers.branch)
  if e.isAppOf ``Check.err then return ← evalTactic (← `(tactic| exact Covers.failure))
  unless e.isAppOf ``Bind.bind do throwError "unsupported {e.getAppFn}"
  let x := e.appFn!.appArg!.headBeta
  match x.getAppFn.constName?.getD .anonymous with
  | ``Check.err => evalTactic (← `(tactic| exact Covers.stopped))
  | ``MonadState.get => evalTactic (← `(tactic| (apply Covers.read; intro st upper typed)))
  | ``Check.positional => evalTactic (← `(tactic| apply Covers.positions))
  | ``Check.callArgsAt => evalTactic (← `(tactic|
      (refine Covers.after (Covers.checked ?_) ?_ ?_
       · checker_index
       · intro _; checker_effect
       · intro _ _; checker_slots)))
  | ``Check.exprAt => evalTactic (← `(tactic|
      (subst_vars
       first
       | refine Covers.after (Covers.single ?_) ?_ ?_
         · checker_index
         · intro _; checker_effect
         · intro _ _; checker_slots
       | refine Covers.pair ?_ ?_
         · intro _ _; split <;> checker_effect
         · intro _ _ _
           split
           · checker_slots
           · intro _ _ _ _ run
             obtain ⟨_,_,bad,_⟩ := bindRun run
             contradiction)))
  | ``Check.selfCallAt => evalTactic (← `(tactic|
      (refine Covers.viaSelf ?_ ?_ ?_
       · intro _ _ _ h
         obtain ⟨_,_,_,bad⟩ := bindRun h
         first | contradiction | (obtain ⟨_,_,bad,_⟩ := bindRun bad; contradiction)
       · intro _; try dsimp only
         checker_effect
       · intro _ _; try dsimp only
         checker_slots)))
  | _ => evalTactic (← `(tactic|
      (refine Covers.before ?_ ?_ ?_ ?_
       · checker_index
       · checker_effect
       · intro _; checker_slots
       intro val u inc good)))

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4096 in
theorem method {x : Expr} {f : Ident} {v}
    (run : (Check.methodExprAt (d+1) x f args s).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b) :
    ∃ a w, (Check.exprAt d x none).run b = .ok (w,a) ∧ Trace args a z := by
  rw [Check.methodExprAt.eq_def] at run
  dsimp only at run
  refine start run valid ?_
  clear run valid
  intro r n good
  have _ih := Index.step d
  refine Covers.before ((Index.step d).defKey?At _ (Index.Good.val good))
    ((Pass.step d).defKey?At _) (fun {_} => (Slots.step d).defKey?At _) ?_
  intro defKey m le _
  have _eff := Pass.step d
  have _slots := Slots.step d
  repeat' argument_step
  done

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem named {p : _root_.Surface.Path} {sp w}
    (enabled : Check.pathText p ≠ "enabled") (steps : Check.pathText p ≠ "steps_to")
    (expect : Index.Good n w) :
    Covers n args (Check.callExprAt (d+1) (.mk (.path p) sp) args w s) := by
  rw [Check.callExprAt.eq_def]
  dsimp only [_root_.Surface.Expr.k]
  have _ih := Index.step d
  have _eff := Pass.step d
  have _slots := Slots.step d
  repeat' first | argument_step | contradiction
  done

/-- Instantiation visits the callee's type arguments before the value
arguments. Preserve a slot when it lies outside those type arguments. -/
def Prepared (ts : List TypeExpr) (args : List Arg) (b z : St) : Prop :=
  ∃ a, Pass.Progress true b a ∧ (∀ {k : Focus}, Good k ts → State k b → State k a) ∧ Trace args a z

private theorem instantiate {key : String} {ts : List TypeExpr} {sp : Span}
    {g : Check.Ty → M V} {u : St} {v}
    (start : Frame b u) (valid : Index.State (Index.extent u) u)
    (run : (Check.instGenericAt d key ts sp >>= g).run u = .ok (v,z))
    (rest : ∀ t n, Index.Good n t → Covers n args (g t)) : Prepared ts args b z := by
  obtain ⟨t,_,first,last⟩ := bindRun run
  obtain ⟨_,ok,good⟩ := (Index.step d).instGenericAt _ _ _ (Index.Extent.refl _) valid first
  refine ⟨_,start.progress.trans (((Pass.step d).instGenericAt _ _ _).progress first),?_,
    rest t _ good (Index.Extent.refl _) ok last⟩
  intro k clean state
  exact ((Slots.step d).instGenericAt _ _ _ clean (start.safe state) first).1

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem generic {p : _root_.Surface.Path} {ts mem sp w v}
    (run : (Check.callExprAt (d+1) (.mk (.genericPath p ts (some mem)) sp) args w s).run b =
      .ok (v,z)) (valid : Index.State (Index.extent b) b) : Prepared ts args b z := by
  rw [Check.callExprAt.eq_def] at run
  dsimp only [_root_.Surface.Expr.k, _root_.Surface.Expr.sp] at run
  obtain ⟨key,_,first,rest⟩ := bindRun run
  have start := frame (Pass.Safe.qualify p) (fun {_} => Slots.Safe.qualify p) first
  have ok := ((Index.Safe.qualify p) (Index.Extent.refl _) valid first).2.1
  have _ih := Index.step d
  have _eff := Pass.step d
  have _slots := Slots.step d
  obtain ⟨_,_,read,more⟩ := bindRun rest
  cases read
  split at more
  case' isFalse =>
    obtain ⟨_,_,read,last⟩ := bindRun more
    cases read
    split at last
    case isFalse => contradiction
    refine instantiate start ok last ?_
  case' isTrue => refine instantiate start ok more ?_
  all_goals
    intro t m good
    repeat' argument_step
    done

end Arguments

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
