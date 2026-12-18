import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryCarry
import Pipeline.Surface.Tr.Whole.Records.BodyStmtSilent

/-! F0019, #440. Keep the input to each candidate ordinary write
connected to the checker state at entry. In particular the actual
arguments can see instances forced by a negative action probe. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyLimits.Occurrence

variable {s t a : St} {n u : Nat} {sp : Span} {k : String}
  {recv : Option Expr} {args : List Arg}

/-- Keep the declaration indexes, impl sources and recording mode
available at every intermediate state of a block. -/
structure Flow (s t : St) : Prop where
  history : Log.Progress true s t
  checker : Pass.Progress true s t
  carries : Ordinary.Carries s t

theorem Flow.refl (s) : Flow s s := ⟨.refl _,.refl _,fun _ => id⟩
theorem Flow.trans (l : Flow s a) (r : Flow a t) : Flow s t :=
  ⟨l.history.trans r.history,l.checker.trans r.checker,fun k h => r.carries k (l.carries k h)⟩

theorem Flow.children (path : Calls.Children recv args s t) : Flow s t := by
  induction path with
  | refl => exact .refl _
  | @receiver x d s v t _ run | @argument _ x d _ s v t _ run =>
    exact ⟨((Log.step d).exprAt _ _).run run,((Pass.step d).exprAt _ _).progress run,
      Ordinary.carry run fun _ => (Ordinary.step d).exprAt _ _ Ordinary.mutedExpr⟩
  | @ensure d i _ _ run =>
    exact ⟨((Log.step d).ensureMonoAt _).run run,((Pass.step d).ensureMonoAt _).progress run,
      Ordinary.carry run fun _ => (Ordinary.step d).ensureMonoAt _⟩
  | trans _ _ l r => exact l.trans r

/-- Nodes reached away from the reserved resolution, including
declaration checks that need their own source lookup. -/
inductive LocalWrite (a : St) (u : Nat) (sp : Span) (k : String) : Prop where
  | value {s t : St} {d x want v n}
      (before : Flow a s) (apart : AtMost (resolution sp) (BodyLimits.Occurrence.visit n (.expr x)) 0)
      (run : (Check.exprAt d x want).run s = .ok (v,t))
      (write : Installs u sp k s t)
  | instance_ {s t : St} {d i}
      (before : Flow a s) (run : (Check.ensureMonoAt d i).run s = .ok ((),t))
      (write : Installs u sp k s t)
  | annotation {s t : St} {d x v n}
      (before : Flow a s) (apart : AtMost (resolution sp) (BodyLimits.Occurrence.visit n (.ty x)) 0)
      (run : (Check.tyAt d x).run s = .ok (v,t))
      (write : Installs u sp k s t)
  | statement {s t : St} {d x n}
      (before : Flow a s) (apart : AtMost (resolution sp) (Slots.statements n x) 0)
      (run : (Check.stepStmtAt d x).run s = .ok ((),t))
      (write : Installs u sp k s t)
  | tail {s t : St} {d x state n}
      (before : Flow a s) (apart : AtMost (resolution sp) (BodyLimits.Occurrence.visit n (.expr x)) 0)
      (run : (Check.stepAt d x state).run s = .ok ((),t))
      (write : Installs u sp k s t)

theorem Installs.children {pre ann xs tail}
    (sep : Separate sp n pre ann recv args xs tail)
    (path : Calls.Children recv args s t) (before : Flow a s)
    (change : Installs u sp k s t) : LocalWrite a u sp k := by
  induction path with
  | refl => exact (change.1 change.2).elim
  | receiver loc run => exact .value before (sep.receiver _ loc) run change
  | argument arg run => exact .value before (sep.arguments _ arg) run change
  | ensure run => exact .instance_ before run change
  | @trans b m z first _ left right =>
    by_cases mid : m.resAt.get? (u,sp.lo,sp.hi) = some (.fn k)
    · exact left before ⟨change.1,mid⟩
    · exact right (before.trans (.children first)) ⟨mid,change.2⟩

theorem Flow.prefix {ss xs d} (path : Before d s ss t xs) : Flow s t := by
  induction path with
  | here => exact .refl _
  | next _ head ih =>
    exact ih.trans ⟨((Log.step d).stepStmtAt _).run head,((Pass.step d).stepStmtAt _).progress head,
      Ordinary.carry head fun _ => (Ordinary.step d).stepStmtAt _ Ordinary.mutedStmt⟩

theorem preceding {ss xs d} (path : Before d s ss t xs) : ∃ pre, ss = pre ++ xs := by
  induction path with
  | here => exact ⟨[],rfl⟩
  | @next _ _ x _ _ _ ih =>
    obtain ⟨pre,rfl⟩ := ih
    exact ⟨pre ++ [x],by simp⟩

theorem Installs.earlier {ss xs d pre} (path : Before d s ss t xs)
    (cut : ss = pre ++ xs)
    (apart : ∀ x ∈ pre, AtMost (resolution sp) (Slots.statements n x) 0)
    (before : Flow a s) (change : Installs u sp k s t) : LocalWrite a u sp k := by
  induction path generalizing pre with
  | here => exact (change.1 change.2).elim
  | @next b z x ys prev run ih =>
    obtain ⟨front,h⟩ := preceding prev
    have eq : pre = front ++ [x] :=
      List.append_cancel_right (cut.symm.trans (by rw [h]; simp))
    subst pre
    by_cases hit : b.resAt.get? (u,sp.lo,sp.hi) = some (.fn k)
    · exact ih h (fun _ m => apart _ (List.mem_append_left _ m)) ⟨change.1,hit⟩
    · exact .statement (before.trans (.prefix prev)) (apart x (by simp)) run ⟨hit,change.2⟩

theorem Installs.later {state xs tail d} (apart : AtMost (resolution sp) (suffix n xs tail) 0)
    (run : (steps d state xs tail).run s = .ok ((),t))
    (before : Flow a s) (change : Installs u sp k s t) : LocalWrite a u sp k := by
  induction xs generalizing s with
  | nil =>
    simp only [steps,List.forIn_nil,pure_bind] at run
    exact .tail before (n := n) apart run change
  | cons x xs ih =>
    obtain ⟨m,one,rest⟩ := stepsCons run
    obtain ⟨left,right⟩ := apart.suffixCons
    by_cases mid : m.resAt.get? (u,sp.lo,sp.hi) = some (.fn k)
    · exact .statement before left one ⟨change.1,mid⟩
    · exact ih right rest (before.trans ⟨((Log.step d).stepStmtAt _).run one,
        ((Pass.step d).stepStmtAt _).progress one,
        Ordinary.carry one fun _ => (Ordinary.step d).stepStmtAt _ Ordinary.mutedStmt⟩) ⟨mid,change.2⟩


/-- At a candidate write, recover the declaration sources after the
exact prefix and switch back to watching the ordinary key. -/
theorem LocalWrite.excluded {mode : Slots.Mode} (w : LocalWrite a u sp k)
    (tables : Ordinary.Tables ⟨⟨u,sp,k,true⟩,mode,false⟩ a) : False := by
  have start : ∀ {b c}, Flow a b → Installs u sp k b c →
      Ordinary.State ⟨⟨u,sp,k,true⟩,Slots.Mode.ofState b,false⟩ b :=
    fun path write => ⟨(path.carries _ tables).change,rfl,fun _ => write.1⟩
  cases w with
  | value before apart run write =>
    have ok := (Ordinary.step _).exprAt _ _ (Ordinary.child.expr (fun _ => apart))
      (start before write) run
    exact ok.1.stored rfl write.2
  | instance_ before run write =>
    have ok := (Ordinary.step _).ensureMonoAt _ (start before write) run
    exact ok.1.stored rfl write.2
  | annotation before apart run write =>
    have ok := (Ordinary.step _).tyAt _ (Ordinary.child.ty (fun _ => apart))
      (start before write) run
    exact ok.1.stored rfl write.2
  | statement before apart run write =>
    have ok := (Ordinary.step _).stepStmtAt _ (Ordinary.child.stmt (fun _ => apart))
      (start before write) run
    exact ok.1.stored rfl write.2
  | tail before apart run write =>
    have ok := (Ordinary.step _).stepAt _ _ (Ordinary.child.expr (fun _ => apart))
      (start before write) run
    exact ok.1.stored rfl write.2

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
