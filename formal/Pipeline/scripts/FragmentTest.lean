import Lean
import Surface.Json
import Pipeline.Surface.Tr.FragmentComplete

/-! Experimental #248. Keep executable observations separate from the kernel proofs. -/

open Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment
open Surface

#eval show Lean.CoreM Unit from do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``bounded_iff, ``Witness.capture_valid, ``Witness.named_valid, ``capture_required,
            ``local_bytes, ``capture_path, ``named_refused, ``incomplete] do
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless std.contains a do throwError "{n} depends on {a}"
    IO.println s!"{n}: {axs.toList}"

private def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def parsed (exporter file : String) : IO Graph := do
  let out ← IO.Process.output { cmd := exporter, args := #[file] }
  ensure (out.exitCode == 0) out.stderr
  IO.ofExcept (Lean.Json.parse out.stdout >>= decodeGraph)

private def edit (g : Graph) (change : Item → Item) : Graph :=
  { g with files := g.files.map fun f => { f with ast := ⟨f.ast.items.map change⟩ } }

private def body (g : Graph) (name : String) (change : Expr → Expr) : Graph :=
  edit g fun
    | .impl i => .impl { i with items := i.items.map fun f =>
        let .mk stmts e sp := f.body
        if f.name.text == name then { f with body := .mk stmts (change e) sp } else f }
    | i => i

private def neg (e : Expr) : Expr := .mk (.unary .not e) default

private def request (g : Graph) (key : String) (inSpec : Bool := false)
    (values : List Expr := []) : Graph :=
  let extra := ModelEntry.set (Witness.ident key 0) (.mk (.seq values) default) default
  edit g fun
    | .spec s => .spec { s with entries := if inSpec then extra :: s.entries else s.entries }
    | .model m => .model { m with entries := if inSpec then m.entries else extra :: m.entries }
    | i => i

private def invalid (name : String) (g : Graph) : IO Unit := do
  ensure (bounded g "demo").isNone s!"accepted {name}"
  IO.println s!"rejected {name}"

private def controls (g limit : Graph) : IO Unit := do
  let extra := body limit "allowed" neg
  let deep := body g "safe" fun e => Nat.repeat neg 10 e
  ensure ((read extra "demo").map (·.size) == some ⟨257,16⟩) "wrong node neighbor"
  ensure ((read deep "demo").map (·.size) == some ⟨69,17⟩) "wrong depth neighbor"
  invalid "257 nodes" extra
  invalid "depth 17" deep
  invalid "33 bytes" (Witness.graph (String.ofList (List.replicate 33 'x')))
  invalid "non-ASCII" (Witness.graph "é")
  let tag := fun (n : Nat) => CtorDecl.mk (Witness.ident s!"More{n}" 0) .none default
  let tags : List CtorDecl := ⟨Witness.ident "A" 0, .none, default⟩ :: (List.range 8).map tag
  invalid "9 tags" (edit g fun
    | .type t => .type { t with def_ := .variant tags }
    | i => i)
  let enums := (List.range 8).map fun n =>
    Item.type ⟨Witness.ident s!"T{n}" 0, [], .variant [tag n], default⟩
  invalid "9 enum types" { g with files := g.files.map fun f =>
    { f with ast := ⟨enums ++ f.ast.items⟩ } }
  let names := "n" :: (List.range 8).map fun n => s!"field{n}"
  let nine := edit g fun
    | .struct r => .struct { r with fields := names.map fun x =>
        ⟨Witness.ident x 0, Witness.ty "Int" 0, default⟩ }
    | i => i
  let ret : Expr → Expr := fun _ => .mk (.struct (Witness.path "S" 0) []
    (names.map fun x => (Witness.ident x 0, some (.mk (.int 0) default))) none) default
  invalid "9 fields" (body (body nine "start" ret) "step" ret)
  for n in [0, 9] do
    invalid s!"{n} alternatives" (body g "start" fun e =>
      .mk (.any [] (.arms (List.replicate n e))) default)
  for n in [(-9223372036854775809 : Int), 9223372036854775808] do
    invalid s!"literal {n}" (body g "start" fun _ => Witness.ret 72 82 (.mk (.int n) default))
  invalid "unresolved variable" (body g "safe" fun _ => Witness.ref "missing" 0)
  invalid "open init" (body g "start" fun _ => .mk .selfValue default)
  invalid "non-Boolean predicate" (body g "safe" fun _ => Witness.field 0)
  invalid "missing field" (body g "start" fun _ =>
    .mk (.struct (Witness.path "S" 0) [] [] none) default)
  invalid "wrong field type" (body g "start" fun _ => Witness.ret 72 82 (.mk (.bool true) default))
  invalid "missing wildcard" (body g "step" fun
    | .mk (.match_ e arms) sp => .mk (.match_ e arms.dropLast) sp
    | e => e)
  invalid "deadlock off" (edit g fun
    | .model m => .model { m with entries := m.entries.map fun
        | .set k (.mk (.bool _) s) sp => .set k (.mk (.bool false) s) sp
        | e => e }
    | i => i)
  for key in ["fairness", "properties", "view", "terminal", "symmetry", "invariants",
              "step_properties", "step_constraints", "constraints", "contracts"] do
    invalid key (request g key)
  invalid "spec fairness" (request g "fairness" true)
  invalid "spec properties" (request g "properties" true)
  for fair in ["weakly_fair", "strongly_fair"] do
    let condition := Expr.mk (.call (Witness.ref fair 0)
      [.mk none (Witness.methodRef "step" 0 7)]) default
    invalid fair (request g "fairness" true [condition])
  invalid "extra property" (request g "properties" false [Witness.methodRef "safe" 0 7])
  invalid "missing invariant" (edit g fun
    | .model m => .model { m with entries := m.entries.filter fun
        | .set k _ _ => k.text != "invariants"
        | _ => true }
    | i => i)
  invalid "multiple invariants" (edit g fun
    | .model m => .model { m with entries := m.entries.map fun
        | .set k v sp => if k.text == "invariants" then
            .set k (.mk (.seq [Witness.methodRef "safe" 0 7, Witness.methodRef "allowed" 8 18])
              default) sp
          else .set k v sp
        | e => e }
    | i => i)

private def verify (label : String) (g : Graph) (size : Size) : IO Bool := do
  let some src := bounded g "demo" | throw (IO.userError s!"invalid source {label}")
  ensure (src.size == size) s!"{label} size {repr src.size}"
  IO.println s!"{label} valid {repr src.size}"
  let st ← IO.ofExcept (Pipeline.Surface.Front.run g "demo")
  match accept g "demo" with
  | .error e =>
    IO.println s!"{label} Front.run ok, accept refused: {e}"
    return false
  | .ok t =>
    let S := t.model.S
    let i ← IO.ofExcept (stepActOf st S src.init.resolved (fun _ => none) false)
    let n ← IO.ofExcept (stepActOf st S src.next.resolved (Pipeline.Model.selfTy S) true)
    let c ← IO.ofExcept (statePredFn st S (fun _ => none) src.constraint.resolved)
    let v ← IO.ofExcept (statePredFn st S (fun _ => none) src.invariant.resolved)
    let expected : Pipeline.Model :=
      { init := i.a, next := n.a, constraints := [c.e], invs := [v.e]
        deadlock := true, cfg := Pipeline.Surface.elabCfg }
    ensure (decide (t.model.M = expected) && !t.assumptionsOnly && t.state == "S" &&
      t.invNames == ["safe"] && t.constraintNames == ["allowed"] &&
      t.stepConstraintNames.isEmpty && t.stepPropNames.isEmpty && t.terminalName.isNone &&
      t.props.isEmpty && t.propErrs.isEmpty && t.ignored.isEmpty && t.stabs.isEmpty &&
      t.leads.isEmpty && (t.inductiveInv matches some []) && (t.rankings matches .ok []))
      s!"{label} did not retain exactly the requested model"
    IO.println s!"{label} accept ok, all four bodies and settings retained"
    return true

private def namedStep : Graph :=
  let i := Witness.methods "val"
  let field := Expr.mk (.field (Witness.ref "s" 135) (Witness.ident "n" 137)) ⟨135,138⟩
  Witness.withMethods { i with items := i.items.map fun f =>
    if f.name.text != "step" then f else
      let .mk stmts e sp := f.body
      let body := Block.mk (stmts.map fun
        | .let_ pat t _ loc => .let_ pat t field loc
        | other => other) e sp
      { f with selfParam := none, params := [.mk (Witness.ident "s" 101)
          (Witness.ty "S" 104) ⟨101,105⟩], body } }

def main (args : List String) : IO Unit := do
  let ["--experimental-fragment", exporter, mode] := args
    | throw (IO.userError "expected --experimental-fragment EXPORTER complete|controls")
  ensure (["controls", "complete"].contains mode) "expected controls or complete"
  let capture ← parsed exporter "scripts/fragment-capture.spock"
  let limit ← parsed exporter "scripts/fragment-bounds.spock"
  let [f] := capture.files | throw (IO.userError "missing entry")
  let [w] := (Witness.graph "__s").files | throw (IO.userError "missing witness")
  ensure (encFile f.ast == encFile w.ast) "exported tree differs from kernel witness"
  let control := Witness.graph "val"
  controls control limit
  ensure (← verify "renamed" control ⟨59,8⟩) "renamed control refused"
  ensure (← verify "bounds" limit ⟨256,16⟩) "boundary control refused"
  if mode == "complete" then
    let a ← verify "capture" capture ⟨59,8⟩
    let b ← verify "named" Witness.named ⟨60,8⟩
    let c ← verify "named step" namedStep ⟨60,8⟩
    ensure (a && b && c) "translation completeness counterexample"
