import Pipeline.Surface.Tr.Whole.Records.BodyBoundProtect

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

open NamedDispatch.HeaderName

/-- Run the same traversal for the two possible sources of a collision.
An operand can install a bound. A direct reference can name a formula. -/
inductive Watch where
  | bound (key : String) (k : FocusAt true)
  | reference (unit : Nat) (span : Span)

def Watch.holds (w : Watch) (j : Nat) (s : St) : Prop :=
  match w with
  | .bound key k => Frame key (k.home j) s
  | .reference u sp => SignedAt u sp j s

def Watch.input {α} [Support α] (w : Watch) (j : Nat) (a : α) : Prop :=
  match w with
  | .bound _ k => Good (k.home j) a
  | .reference .. => True

def Watch.free (w : Watch) (j : Nat) (pos : Span) : Prop :=
  match w with
  | .bound .. => True
  | .reference u sp => ((ordinaryName u sp).home j).named pos

def Watch.need (w : Watch) (j : Nat) : ExprKind → Prop
  | .path p => w.free j p.span
  | .genericPath p ts (some _) => w.free j p.span ∧ w.input j ts
  | .closure ps body => w.input j ps ∧ w.input j body
  | .quant _ bs _ => w.input j bs
  | _ => True

def Region (w : Watch) (j : Nat) (e : Expr) : Prop := ∀ x, Below e x → w.need j x.k

variable {st s t : St} {w : Watch} {j u n : Nat}
  {e : Expr} {α : Type} {work : M α}

theorem Interior.region {key} {k : FocusAt true} (src : Interior (k.home j) e) :
    Region (.bound key k) j e := by
  intro x part
  have ok := src x part
  cases eq : x.k <;> rw [eq] at ok <;> try trivial
  case genericPath p ts opt =>
    cases opt
    · trivial
    exact ⟨trivial,ok⟩
  all_goals exact ok

theorem Region.child {a} (h : Region w j e) (step : Child e a) : Region w j a :=
  fun _ tail => h _ (.next step tail)

theorem Region.atKind {kind} (h : Region w j e) (eq : e.k = kind) : w.need j kind :=
  eq ▸ h _ .here

theorem Region.arg {f args} (h : Region w j e) (eq : e.k = .call f args) (i : Nat) :
    Region w j args[i]!.value := by
  rw [getElem!_def]
  cases lookup : args[i]? with
  | some a => exact h.child (.arg eq (List.mem_of_getElem? lookup))
  | none =>
    change Region w j (default : Arg).value
    intro x route
    cases route with
    | here => trivial
    | next step _ => cases step <;> contradiction

structure Context (st : St) (w : Watch) (j : Nat) (s : St) : Prop where
  frame : w.holds j s
  index : Indexed st s
  bodies : ∀ u f, Listed st u f → Region w u (Check.blockTail f.body)

theorem Context.body {name f fair} (h : Context st w j s)
    (found : s.callables.get? name = some (.formula f fair u)) :
    Region w u (Check.blockTail f.body) :=
  h.bodies _ _ (h.index.2.2.2 _ _ _ _ found)

theorem Context.switch (h : Context st w j s) (i : Nat) :
    Context st w i {s with cur := i} := by
  refine ⟨?_,h.index,h.bodies⟩
  cases w with
  | bound key k => exact Frame.switch h.frame i
  | reference u sp => exact ⟨rfl,(show SignedAt u sp j s from h.frame).2⟩

theorem Context.cur (h : Context st w j s) : s.cur = j := by
  cases w with
  | bound key k =>
    have held : Frame key (k.home j) s := h.frame
    exact congrArg (fun a => a.mode.cur) held.home
  | reference u sp => exact (show SignedAt u sp j s from h.frame).1

local notation "Tracks" => Keeps (Context st w j)

theorem Rule.inUnit (inside : Keeps (Context st w u) work) :
    Tracks (Check.inUnit u work) := by
  intro s h v t run
  obtain ⟨z,ok,rfl⟩ := Pass.inUnitEffect run
  rw [h.cur]
  exact (inside (h.switch u) ok).switch j

theorem Rule.leaf (frame : ∀ key (k : FocusAt true), Keeps (Frame key (k.home j)) work)
    (index : Keeps (Indexed st) work) (eff : Pass.Safe work)
    (signed : ∀ r, Keeps (Lookup.Frame r) work) : Tracks work := by
  intro s h _ t run
  refine ⟨?_,index h.index run,h.bodies⟩
  cases w with
  | bound key k => exact frame key k h.frame run
  | reference u sp => exact SignedAt.ordinary eff signed h.frame run

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
