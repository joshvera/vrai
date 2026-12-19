import Constant
import CallableControls

namespace F0029.Raw.Provider.Controls
open Surface

def literal (z : Int) : Expr := .mk (.int z) default
def flag (p : Bool) : Expr := .mk (.bool p) default
def letHere (x : String) (a b : Expr) :=
  binding (ident x) default default default a b default default

-- Reuse the callable's exact tree under four local bindings. The names
-- in the declaration refer only to these bindings, never to the function.
def close (p q : Bool) (e : Expr) : Expr :=
  letHere "p" (flag p) (letHere "q" (flag q)
    (letHere "n" (literal 5) (letHere "x" (literal (-1)) e)))

def target : Constant := { unit := 1, file := "lib", item := 1, name := "limit" }
def values (result : String) (value : Option Expr) :=
  assignment (graph [associated "A" choose,
    .const ⟨ident "limit", ty result, value, default⟩])

#guard execute (values "Nat" (some (close false true rows))) target [] ==
  some (.scalar .nat, .err)
#guard execute (values "Nat" (some (close false false rows))) target [] ==
  some (.scalar .nat, .ok (.int 5))
#guard execute (values "Nat" (some (close true true rows))) target [] ==
  some (.scalar .nat, .ok (.int 5))
#guard execute (values "Int" (some (close false true rows))) target [] ==
  some (.scalar .int, .ok (.int (-1)))
#guard (provide (values "Nat" (some rows)) target).isNone
#guard (provide (values "Nat" none) target).isNone
#guard (provide (values "Nat" (some (literal (-1)))) target).isNone
#guard (provide (values "Bool" (some (close true false rows))) target).isNone
#guard (provide (values "Nat" (some (literal 7))) {target with name := "other"}).isNone
#guard (provide (values "Nat" (some (literal 7))) {target with item := 0}).isNone
#guard (provide (values "Nat" (some (literal 7))) {target with file := "main"}).isNone

#print axioms assignment_origin
#print axioms assigned
end F0029.Raw.Provider.Controls
