import Specialization
import RowControls
import Surface.Check.Model

namespace F0029.Raw.Provider.Controls
open Surface Pipeline.Surface.Tr

def generic : ImplItem :=
  { typeParams := [ident "T"], traitPath := none, traitArgs := [], ty := ident "Box",
    tyArgs := [ty "T"], span := default,
    items := [{ choose with ret := ty "T", body := .mk [] deep default }] }

def itemsFor (d : ImplItem) : List Item :=
  [.impl d, .struct ⟨ident "Box", [ident "T"], [⟨ident "value", ty "T", default⟩], [], default⟩]

def instances (d : ImplItem) := specialize (graph (itemsFor d))

def request (t : String) : Instance :=
  { toCallable := { key with owner := "Box" }, argument := ty t }

#guard execute (instances generic) (request "Nat") (args false true) == some (.scalar .nat, .err)
#guard execute (instances generic) (request "Int") (args false true) == some (.scalar .int, .ok (.int (-1)))
#guard (provide (instances generic) (request "Bool")).isNone
#guard (provide (instances generic) (request "Missing")).isNone
#guard (provide (instances generic) { request "Nat" with owner := "Other" }).isNone
#guard (provide (instances { generic with tyArgs := [ty "U"] }) (request "Nat")).isNone
#guard (provide (instances { generic with items := [choose] }) (request "Nat")).isNone
#guard (provide (callable (graph (itemsFor generic))) { key with owner := "Box" }).isNone

-- The reference receives the same source items. It builds its own
-- generic declarations, instance ids, substitutions, signatures and queue.
def forImpl (d : ImplItem) (record := true) : Check.St :=
  { model := default, record, units := #[default, ⟨⟨itemsFor d⟩, "lib", "lib::", none, []⟩] }

def checkBoth (first other : String) : Check.M (List Check.Diag) := do
  Check.declareTypes
  Check.declareCallables
  for t in [first, other] do
    let .def_ id ← Check.inUnit 1 (Check.instGeneric "lib::Box" [(request t).argument] default)
      | Check.err default "expected a struct instance"
    Check.ensureMono id
  Check.drainPending

def natKey := "lib::Box<Nat>::choose"
def intKey := "lib::Box<Int>::choose"

def instanceTr (s : Check.St) (k : String) (fuel : Nat) :=
  trBlockAt fuel .empty fnEnv { caller s with key := k, unit := 1 } .int [] deep

def onNegative (s : Check.St) (k : String) (fuel : Nat) : Option TypedTLA.EvalRes := do
  let code ← (instanceTr s k fuel).toOption
  let ρ ← arguments choose.params (args false true)
  return TypedTLA.evalM cfg TypedTLA.FnEnv.empty (liftScope encode ρ) code.e

-- The real recorder writes the suffix to the ordinary table even inside
-- an instance. Keep the order dependence visible alongside the keyed roots.
def compareBoth (a b : String) (last : Check.Ty) : Bool :=
  match (checkBoth a b).run (forImpl generic), declaration (instances generic) (request "Nat"),
      declaration (instances generic) (request "Int") with
  | .ok ([], s), some ⟨_, n⟩, some ⟨_, i⟩ =>
    s.pending.isEmpty && s.monoClash.isEmpty && s.resClash.isEmpty &&
    s.monoTy.get? (natKey,1,1,2) == some .nat && s.monoTy.get? (intKey,1,1,2) == some .int &&
    s.monoTy.get? (natKey,1,4,5) == none && s.monoTy.get? (intKey,1,4,5) == none &&
    s.tyAt.get? (1,4,5) == some last &&
    s.monoRes.get? (natKey,1,106,107) == some (.local_ "x") &&
    s.monoRes.get? (intKey,1,106,107) == some (.local_ "x") &&
    s.wantAt.isEmpty && s.monoWant.size == 1 &&
    s.monoWant.get? (natKey,1,6,7) == some .nat && s.monoWant.get? (intKey,1,6,7) == none &&
    n.conversions == [atPos 6] && i.conversions.isEmpty && n.tr == 8 && i.tr == 7 &&
    Account.stamps n == [(atPos 1, .scalar .nat, .scalar .nat), (atPos 4, .scalar .nat, .scalar .nat)] &&
    Account.stamps i == [(atPos 1, .scalar .int, .scalar .int), (atPos 4, .scalar .int, .scalar .int)] &&
    n.check.order == i.check.order &&
    visits s == ((n.check.order ++ i.check.order).map (·.lo)).toArray &&
    onNegative s natKey (n.tr+2) == some .err &&
    onNegative s intKey (i.tr+2) == some (.ok (.int (-1))) &&
    [instanceTr s natKey (n.tr+1), instanceTr s intKey (i.tr+1)].all
      (fun r => match r with | .error msg => msg == exhausted | _ => false)
  | _, _, _ => false

#guard compareBoth "Nat" "Int" .int
#guard compareBoth "Int" "Nat" .nat

-- Transfer the conversion to the wrong instance. Both outcomes flip.
#guard match (checkBoth "Nat" "Int").run (forImpl generic) with
  | .ok ([], s) =>
    let bad := { s with monoWant := (s.monoWant.erase (natKey,1,6,7)).insert (intKey,1,6,7) .nat }
    onNegative bad natKey 1000 == some (.ok (.int (-1))) && onNegative bad intKey 1000 == some .err
  | _ => false

#print axioms specialization_origin
end F0029.Raw.Provider.Controls
