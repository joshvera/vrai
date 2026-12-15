import Pipeline.Surface.Tr.FragmentFuelEntry
import Pipeline.Surface.Tr.FragmentWitness

/-! # Experimental F0019 / #248, depth, suffix length and guard position -/

namespace Pipeline.Surface.Tr.Fragment.Witness.FuelCases
open _root_.Surface

def negations (lo : Nat) : Nat → SExpr
  | 0 => .mk (.bool true) ⟨lo,lo+4⟩
  | n+1 => .mk (.unary .not (negations (lo+1) n)) ⟨lo,lo+n+5⟩

theorem depth (n lo : Nat) : Fuel.expression (negations lo n) = some (2*n+1) := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => simp [negations,Fuel.expression,ih]; congr 1

theorem length (ss : List SStmt)
    (lit : ∀ st ∈ ss, ∃ b p sp, st = .require (.mk (.bool b) p) sp) :
    Fuel.guards 3 ss = some (ss.length + 3) := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    obtain ⟨b,p,sp,rfl⟩ := lit st List.mem_cons_self
    have rest := ih (fun x m => lit x (List.mem_cons_of_mem _ m))
    simp [Fuel.guards,Fuel.expression,rest]

def checkAt (lo n : Nat) : SStmt :=
  .require (negations (lo+8) n) ⟨lo,lo+n+13⟩

def series (n : Nat) := (List.range n).map fun j => checkAt (120+16*j) 0

theorem shallow (n : Nat) : Fuel.guards 3 (series n) = some (n+3) := by
  have h : ∀ st ∈ series n, ∃ b p sp, st = .require (.mk (.bool b) p) sp := by
    intro st mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨true,_,_,rfl⟩
  rw [length _ h]
  simp [series]

theorem deep (n : Nat) :
    Fuel.predicate (.mk [] (negations 22000 n) ⟨21999,22005+n⟩) = some (2*n+3) := by
  rw [Fuel.predicate,depth]
  rfl

/-- These are costs only. The large inputs exceed independent limits. -/
theorem cutoffs :
    Fuel.guards 3 (series 997) = some 1000 ∧ Fuel.guards 3 (series 998) = some 1001 ∧
    Fuel.predicate (.mk [] (negations 22000 498) ⟨21999,22503⟩) = some 999 ∧
    Fuel.predicate (.mk [] (negations 22000 499) ⟨21999,22504⟩) = some 1001 := by
  exact ⟨shallow _,shallow _,deep _,deep _⟩

/-- Move the same negation from first to last without changing
expression depth, statement count or total source size. -/
def graph (late : Bool) : Graph :=
  let i := methods "val"
  let ss := [checkAt 120 (if late then 0 else 1),checkAt 140 0,checkAt 160 (if late then 1 else 0)]
  let group : SExpr := .mk (.block (.mk [] (negations 302 1) ⟨300,309⟩)) ⟨300,309⟩
  withMethods { i with items := i.items.map fun f =>
    if f.name.text == "step" then
      { f with body := .mk ss (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ }
    else if f.name.text == "safe" then { f with body := .mk [] group ⟨298,312⟩ }
    else f }

theorem inputs (late : Bool) :
    ∃ src, Valid (graph late) "demo" src ∧ src.size = ⟨53,8⟩ ∧
      Fuel.step src.next.decl.body = some (if late then 7 else 6) ∧
      Fuel.predicate src.constraint.decl.body = some 3 ∧
      Fuel.predicate src.invariant.decl.body = some 7 := by
  have h : (bounded (graph late) "demo").map (fun s =>
      (s.size, Fuel.step s.next.decl.body, Fuel.predicate s.constraint.decl.body,
        Fuel.predicate s.invariant.decl.body)) =
      some (⟨53,8⟩, some (if late then 7 else 6), some 3, some 7) := by
    cases late <;> decide +kernel
  obtain ⟨src,v,eq⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at eq
  exact ⟨src,bounded_iff.mp v,eq⟩

theorem boundaries (late : Bool) {st} (plain : NamedLt.Plain st) :
    ∃ src, Valid (graph late) "demo" src ∧
      ∃ x y z, Fuel.stepAt st .int src.next 6 =
          (if late then .error "translator: out of fuel" else .ok x) ∧
        Fuel.stepAt st .int src.next 7 = .ok x ∧
        Fuel.predAt st .int src.constraint 3 = .ok y ∧
        Fuel.predAt st .int src.invariant 6 = .error "translator: out of fuel" ∧
        Fuel.predAt st .int src.invariant 7 = .ok z := by
  obtain ⟨src,v,_,a,c,i⟩ := inputs late
  obtain ⟨_,_,_,x,y,z,step,allow,safe,_⟩ := Fuel.selected v plain .int a c i
  refine ⟨src,v,x,y,z,?_,step.enough ?_,allow.enough (by decide),safe.short (by decide),
    safe.enough (by decide)⟩
  · rw [step 6]
    cases late <;> rfl
  · cases late <;> decide

end Pipeline.Surface.Tr.Fragment.Witness.FuelCases
