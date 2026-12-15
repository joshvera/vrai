import Agreement
import Graph

open Probe273

def main : IO Unit := do
  let text ← IO.FS.readFile "graph.json"
  let .ok _ := decode text | throw (IO.userError "saved graph")
  for changed in [text.replace "S::safe" "S::allowed",
                  text.replace "\"lo\":453},\"text\":\"safe\"" "\"lo\":453},\"text\":\"fake\""] do
    let .error "graph bytes" := decode changed | throw (IO.userError "expected graph mismatch")
  let .ok () := validate expected "S::safe" | throw (IO.userError "baseline")
  for (r,q,reason) in [(expected,"S::allowed","request"),
      ({expected with key := "S::allowed"},"S::allowed","key"),
      ({expected with pred := .boolLit false},"S::safe","predicate"),
      ({expected with model := {expected.model with invs := []}},"S::safe","index"),
      ({expected with model := {expected.model with deadlock := false}},"S::safe","model")] do
    let .error e := validate r q | throw (IO.userError s!"accepted {reason}")
    unless e == reason do throw (IO.userError s!"expected {reason}, got {e}")
  let yes : Except String Row := .ok expected
  let no : Except String Row := .error "refused"
  let ident := fun (r : Row) => Except.ok (ε := String) (r.key,r.pred)
  let .error "accept failed refused" := combine no ident Row.model
    | throw (IO.userError "lost acceptance error")
  let .error "identity failed absent" := combine yes (fun _ => .error "absent") Row.model
    | throw (IO.userError "lost identification error")
  let .ok r := combine yes ident (fun x => {x.model with deadlock := false})
    | throw (IO.userError "projection failed")
  let .error "model" := validate r "S::safe" | throw (IO.userError "lost model substitution")
  IO.println "CONTROL PASS graph round-trip, inventory, AST, baseline, request, key, predicate, index, model, acceptance and identity errors, projected model"
