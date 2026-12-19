import ModelMeaning
import ModelResolveControls

namespace F0029.Machine.Controls
open Surface

def transform (g : Graph) (edit : ModelEntry → ModelEntry) : Graph :=
  editItems g (·.map fun
    | .model m => .model {m with entries := m.entries.map edit}
    | x => x)

def invariants (g : Graph) (f : Expr → List Expr) := transform g fun
  | .set key (.mk (.seq [e]) s) span => .set key (.mk (.seq (f e)) s) span
  | e => e

def replaceKey (e : Expr) (owner name : String) : Expr :=
  match Frame.ref? e with
  | some r => Frame.Ref.expr {r with
      owner := {r.owner with text := owner}
      member := {r.member with text := name}}
  | none => e

def result (g : Graph) (name := "two_procs") := (produce g name).map Checked.model

#guard graph?.any fun g => ["one_proc","two_procs"].all fun name =>
  (produce g name).any fun c =>
    c.model.invs.length == 1 && !c.model.deadlock && c.model.plain &&
    c.source.initial.1.length == 1 && !c.source.initial.2

#guard graph?.any fun g => (result (invariants g fun _ => [])).isNone
#guard graph?.any fun g =>
  (result (invariants g fun e => [e,replaceKey e "Unknown" "terminated"])).isNone
#guard graph?.any fun g =>
  (result (invariants g fun e => [e,replaceKey e "State" "read"])).isNone
#guard graph?.any fun g =>
  (result (invariants g fun e => [e,replaceKey e "State" "terminated",e])).any fun m =>
    match m.invs with
    | [a,b,c] => decide (a = c ∧ a ≠ b)
    | _ => false

def badPredicate (g : Graph) : Graph :=
  change g "terminated" fun f => { f with body := .mk [] (.mk (.int 1) f.span) f.span }

-- The unrequested body resolves, but cannot be typed as declared.
#guard graph?.any fun g =>
  (readSource (badPredicate g) "two_procs").isSome && (result (badPredicate g)).isNone

def badGuard (g : Graph) : Graph := change g "write" fun f =>
  match f.body with
  | .mk _ tail s => {f with body := .mk [.require (.mk (.int 1) s) s] tail s}

#guard graph?.any fun g =>
  (readSource (badGuard g) "one_proc").isSome && (result (badGuard g) "one_proc").isNone

def relabel (g : Graph) (f : List Ident → List Ident) := transform g fun
  | .atoms a xs s => .atoms a (f xs) s
  | e => e

#guard graph?.any fun g => (result (relabel g fun _ => [])).isNone
#guard graph?.any fun g => (result (relabel g fun xs => xs ++ xs)).isNone

-- Rename only the formal. A body accidentally checked under next's
-- binder would capture the now free p.
#guard graph?.any fun g =>
  (result (change g "read" fun f => { f with params := f.params.map fun
    | .mk x t s => .mk {x with text := "q"} t s })).isNone

-- Reorder declarations. Field projection and reconstruction must both follow.
def reversed (g : Graph) := editItems g (·.map fun
  | .struct s => .struct {s with fields := s.fields.reverse}
  | x => x)

#guard graph?.any fun g =>
  (produce (reversed g) "one_proc").any fun c =>
    match c.source.initial with
    | ([.pair (.map [(.atom 0,.int 0)]) (.pair _ (.int 0))],false) => true
    | _ => false

#print axioms Program.position
#print axioms read_complete
#print axioms Evidence.complete
#print axioms derive_complete
#print axioms produce_complete
#print axioms produce_iff
#print axioms Checked.typed
#print axioms Source.position
#print axioms Checked.generated
#print axioms Checked.request
#print axioms Checked.safe_iff
end F0029.Machine.Controls
