import Pipeline.Surface.Tr.Whole.Records.BodyBoundLift

/-! F0019, #440. Separate formula syntax from the operands passed
back to the ordinary checker. A direct fairness reference can itself
occupy a name without using that name inside an endpoint. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

/-- Paths terminate here. The next formula after a path is obtained
from the callable table, not from the syntax of the reference. -/
inductive Child (e : Expr) : Expr → Prop where
  | seq {es x} : e.k = .seq es → x ∈ es → Child e x
  | arg {f args} {a : Arg} : e.k = .call f args → a ∈ args → Child e a.value
  | quant {q bs ss tail sp} : e.k = .quant q bs (.mk ss tail sp) → Child e tail
  | within {n ss tail sp} : e.k = .within n (.mk ss tail sp) → Child e tail
  | block {ss tail sp} : e.k = .block (.mk ss tail sp) → Child e tail
  | unary {op a} : e.k = .unary op a → Child e a
  | left {op a b} : e.k = .binary op a b → Child e a
  | right {op a b} : e.k = .binary op a b → Child e b

inductive Below : Expr → Expr → Prop where
  | here {e} : Below e e
  | next {e a b} : Child e a → Below a b → Below e b

def Operand (k : FocusAt true) : ExprKind → Prop
  | .genericPath _ ts (some _) => Good k ts
  | .closure ps body => Good k ps ∧ Good k body
  | .quant _ bs _ => Good k bs
  | _ => True

def Interior (k : FocusAt true) (e : Expr) : Prop := ∀ x, Below e x → Operand k x.k

variable {st s t : St} {k : FocusAt true} {key : String} {j u n : Nat}
  {e : Expr} {α : Type} {work : M α}

theorem Interior.child {a} (h : Interior k e) (step : Child e a) : Interior k a :=
  fun _ tail => h _ (.next step tail)

theorem Interior.atKind {kind} (h : Interior k e) (eq : e.k = kind) : Operand k kind :=
  eq ▸ h _ .here

theorem Interior.arg {f args} (h : Interior k e) (eq : e.k = .call f args) (i : Nat) :
    Interior k args[i]!.value := by
  rw [getElem!_def]
  cases lookup : args[i]? with
  | some a => exact h.child (.arg eq (List.mem_of_getElem? lookup))
  | none =>
    change Interior k (default : Arg).value
    intro x route
    cases route with
    | here => trivial
    | next step _ => cases step <;> contradiction

/-- Ordinary job completion is deliberately absent. Even skipped
fairness definitions contribute their tails through registered rows. -/
structure Context (st : St) (key : String) (k : FocusAt true) (j : Nat) (s : St) : Prop where
  frame : Frame key (k.home j) s
  index : Indexed st s
  bodies : ∀ u f, Listed st u f → Interior (k.home u) (Check.blockTail f.body)

theorem Context.body {name f fair} (h : Context st key k j s)
    (found : s.callables.get? name = some (.formula f fair u)) :
    Interior (k.home u) (Check.blockTail f.body) :=
  h.bodies _ _ (h.index.2.2.2 _ _ _ _ found)

theorem Context.switch (h : Context st key k j s) (i : Nat) :
    Context st key k i {s with cur := i} := ⟨h.frame.switch i,h.index,h.bodies⟩

local notation "Tracks" => Keeps (Context st key k j)

theorem Rule.inUnit (inside : Keeps (Context st key k u) work) :
    Tracks (Check.inUnit u work) := by
  intro s h v t run
  obtain ⟨z,ok,rfl⟩ := Pass.inUnitEffect run
  have same : s.cur = j := congrArg (fun a => a.mode.cur) h.frame.home
  rw [same]
  exact (inside (h.switch u) ok).switch j

theorem Rule.leaf (frame : Keeps (Frame key (k.home j)) work)
    (index : Keeps (Indexed st) work) : Tracks work :=
  fun _ h _ _ run => ⟨frame h.frame run,index h.index run,h.bodies⟩

theorem Rule.lift [Support α] (frame : Safe key (k.home j) work)
    (index : Keeps (Indexed st) work) : Tracks work :=
  Rule.leaf (fun _ h _ _ run => (frame h run).1) index

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
