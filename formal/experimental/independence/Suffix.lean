import Pipeline.Surface.Tr.Expr
import Surface.Check.Model

/-! #550. Exercise the recording checker and translator on the same generic
body in isolation and in both queue orders. The path and expression spans
are distinct. The suffix starts at 4, and only the Nat instance needs a
conversion on the second arm (6). No tables are repaired for this test. -/
namespace Independence.Suffix
open Surface Pipeline.Surface.Tr

def ident (x : String) : Ident := ⟨x, default⟩
def ty (x : String) : TypeExpr := .mk (.path ⟨[ident x], default⟩ []) default
def param (x t : String) : Param := .mk (ident x) (ty t) default
def site (i : Nat) : Span := ⟨i, i+1⟩
def ref (x : String) (i : Nat) : Expr :=
  .mk (.path ⟨[ident x], site (i+100)⟩) (site i)

-- if p { n } else if q { x } else { n }
def body : Expr :=
  let tail := Expr.mk (.if_ (ref "q" 5) (.mk [] (ref "x" 6) default)
    (some (ref "n" 7))) (site 4)
  .mk (.if_ (ref "p" 2) (.mk [] (ref "n" 3) default) (some tail)) (site 1)

def items : List Item :=
  let f : FnItem := {
    isSpec := false, kind := .fn, name := ident "pick_value", selfParam := none
    params := [param "p" "Bool", param "q" "Bool", param "n" "Nat", param "x" "Int"]
    ret := ty "T", body := .mk [] body default, span := default }
  [.struct ⟨ident "Box", [ident "T"], [⟨ident "value", ty "T", default⟩], [], default⟩,
   .impl { typeParams := [ident "T"], traitPath := none, traitArgs := [], ty := ident "Box",
           tyArgs := [ty "T"], span := default, items := [f] }]

def check (order : List String) : Check.M (List Check.Diag) := do
  Check.declareTypes
  Check.declareCallables
  for t in order do
    let .def_ id ← Check.inUnit 1 (Check.instGeneric "lib::Box" [ty t] default)
      | Check.err default "expected a struct instance"
    Check.ensureMono id
  Check.drainPending

def observe (order : List String) (target : String) : Option (List TypedTLA.EvalRes) := do
  let initial : Check.St :=
    { model := default, record := true, units := #[default, ⟨⟨items⟩, "lib", "lib::", none, []⟩] }
  let .ok ([], st) := (check order).run initial | none
  let key := s!"lib::Box<{target}>::pick_value"
  guard (st.pending.isEmpty && st.callables.contains key)
  let cx : Cx := { st, unit := 1, key, fn := "pick_value",
                   locals := ["p","q","n","x"].map fun x => (x,x) }
  let Γ : TypedTLA.TyEnv := fun x => match x with
    | "p" | "q" => some .bool
    | "n" | "x" => some .int
    | _ => none
  let code ← (trBlockAt 1000 .empty Γ cx .int [] body).toOption
  let inputs : List (Bool × Bool × Int) :=
    [(false,true,-1), (false,true,0), (false,true,9), (true,true,-1), (false,false,-1)]
  return inputs.map fun (p,q,x) =>
    let ρ : TypedTLA.ValEnv := fun v => match v with
      | "p" => some (.bool p)
      | "q" => some (.bool q)
      | "n" => some (.int 5)
      | "x" => some (.int x)
      | _ => none
    TypedTLA.evalM Pipeline.Surface.elabCfg .empty ρ code.e

def independent (target : String) (negative : TypedTLA.EvalRes) : Bool :=
  let alone := observe [target] target
  alone == some [negative, .ok (.int 0), .ok (.int 9), .ok (.int 5), .ok (.int 5)] &&
    observe ["Nat","Int"] target == alone && observe ["Int","Nat"] target == alone

#guard independent "Nat" .err
#guard independent "Int" (.ok (.int (-1)))

end Independence.Suffix
