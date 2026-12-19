import Callable

namespace F0029.Raw.Provider.Controls
open Surface

def ident (x : String) : Ident := ⟨x, default⟩
def ty (name : String) : TypeExpr := .mk (.path ⟨[ident name], default⟩ []) default
def formal (x t : String) : Param := .mk (ident x) (ty t) default
def read (x : String) := path (ident x) default default
def rows := branch (read "p") (read "n")
  (branch (read "q") (read "x") (read "n") default default) default default

def choose : FnItem :=
  { isSpec := false, kind := .fn, name := ident "choose", selfParam := none,
    params := [formal "p" "Bool", formal "q" "Bool", formal "n" "Nat", formal "x" "Int"],
    ret := ty "Nat", body := .mk [] rows default, span := default }

def associated (owner : String) (f : FnItem) : Item :=
  .impl { typeParams := [], traitPath := none, traitArgs := [], ty := ident owner,
          tyArgs := [], items := [f], span := default }

def graph (items : List Item) : Graph :=
  ⟨"main", ".", [], [], [⟨"main", none, ⟨[]⟩⟩, ⟨"lib", some "lib", ⟨items⟩⟩]⟩

def key : Callable :=
  { unit := 1, file := "lib", item := 0, owner := "A", member := 0, name := "choose" }

def library (f : FnItem) := graph [associated "A" f, associated "B" { choose with ret := ty "Int" }]

-- Test driver only. Supply positional values to the actual source formals.
-- The preservation theorem quantifies over all value environments.
def arguments : List Param → List Value → Option (Scope Value)
  | [], [] => some empty
  | .mk x _ _ :: ps, v :: vs => do return put (← arguments ps vs) x.text v
  | _, _ => none

def execute (s : Select K) (q : K) (args : List Value) : Option (Ty × TypedTLA.EvalRes) := do
  let b ← s q
  let ρ ← arguments b.params args
  let (t, code) ← provide s q
  return (t, TypedTLA.evalM cfg TypedTLA.FnEnv.empty (liftScope encode ρ) code)

def members := callable (library choose)
def args (p q : Bool) : List Value := [.bool p, .bool q, .int 5, .int (-1)]
def second : Callable := { key with owner := "B", item := 1 }

-- Identical member names, raw expressions and spans. Only the declared
-- owner and signature select narrowing versus an unconverted mixed join.
#guard execute members key (args false true) == some (.scalar .nat, .err)
#guard execute members key (args false false) == some (.scalar .nat, .ok (.int 5))
#guard execute members key (args true true) == some (.scalar .nat, .ok (.int 5))
#guard execute members second (args false true) == some (.scalar .int, .ok (.int (-1)))
#guard (provide members { key with owner := "B" }).isNone
#guard (provide members { key with item := 1 }).isNone
#guard (provide members { key with name := "other" }).isNone
#guard (provide members { key with file := "main" }).isNone
#guard (provide members { key with unit := 0 }).isNone
#guard (provide members { key with member := 1 }).isNone

def refused (f : FnItem) := (provide (callable (library f)) key).isNone
#guard refused { choose with params := formal "x" "Int" :: choose.params }
#guard refused { choose with params := choose.params.dropLast }
#guard refused { choose with params := formal "p" "Int" :: choose.params.tail }
#guard refused { choose with ret := ty "Bool" }
#guard refused { choose with kind := .action }

#print axioms scope_iff
#print axioms prepare_iff
#print axioms provide_iff
#print axioms fits_shape
#print axioms declared_shape
#print axioms provided
#print axioms callable_origin

end F0029.Raw.Provider.Controls
