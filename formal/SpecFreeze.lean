import Lean

/-! F0024. Extract the kernel statements in a fresh import environment. The
driver runs a private copy of this file beside its input and output files.
Never use pretty printing, source positions or a machine hash as identity. -/

namespace SpecFreeze
open Lean

/-- Preserve numeric name components and dots inside quoted components. -/
private def name (n : Name) : Json :=
  toJson (n.components.map fun
    | .num _ k => toJson k
    | .str _ s => toJson s
    | .anonymous => Json.null)

private def level : Level → Json
  | .zero => .str "zero"
  | .succ u => .arr #[.str "succ", level u]
  | .max u v => .arr #[.str "max", level u, level v]
  | .imax u v => .arr #[.str "imax", level u, level v]
  | .param n => .arr #[.str "param", name n]
  | .mvar m => .arr #[.str "mvar", name m.name]

/-- Number nodes in first postorder. Structural memoization keeps shared
kernel terms small without depending on pointer identity or table order. -/
private structure Nodes where
  seen : Std.HashMap ExprStructEq Nat := {}
  rows : Array Json := #[]

private partial def node (e : Expr) : StateM Nodes Nat := do
  if let some i := (← get).seen[(⟨e⟩ : ExprStructEq)]? then return i
  let row : Array Json ← match e with
    | .bvar i => pure #[.str "bound", toJson i]
    | .fvar v => pure #[.str "free", name v.name]
    | .mvar v => pure #[.str "meta", name v.name]
    | .sort u => pure #[.str "sort", level u]
    | .const n us => pure #[.str "const", name n, toJson (us.map level)]
    | .app f a => pure #[.str "app", toJson (← node f), toJson (← node a)]
    | .lam n t b bi => pure #[.str "lam", name n, .str (reprStr bi), toJson (← node t), toJson (← node b)]
    | .forallE n t b bi => pure #[.str "forall", name n, .str (reprStr bi), toJson (← node t), toJson (← node b)]
    | .letE n t v b d => pure #[.str "let", name n, toJson d, toJson (← node t), toJson (← node v), toJson (← node b)]
    | .lit (.natVal n) => pure #[.str "nat", toJson n]
    | .lit (.strVal s) => pure #[.str "str", .str s]
    | .mdata _ b => return ← node b
    | .proj n i b => pure #[.str "proj", name n, toJson i, toJson (← node b)]
  let i := (← get).rows.size
  modify fun s => ⟨s.seen.insert ⟨e⟩ i, s.rows.push (.arr row)⟩
  return i

private def term (e : Expr) : Json :=
  .arr (((node e).run {}).2.rows)

private def payload (c : ConstantInfo) : Json :=
  match c with
  | .thmInfo _ => .str "theorem"
  | .defnInfo d => .arr #[.str "definition", .str (reprStr d.safety), term d.value]
  | .opaqueInfo d => .arr #[.str "opaque", term d.value]
  | .axiomInfo _ => .str "axiom"
  | .quotInfo q => .arr #[.str "quot", .str (match q.kind with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind")]
  | .inductInfo d => .arr #[.str "inductive", toJson (d.all.map name), toJson (d.ctors.map name),
      toJson d.numParams, toJson d.numIndices, toJson d.numNested, toJson d.isRec, toJson d.isReflexive]
  | .ctorInfo d => .arr #[.str "constructor", name d.induct, toJson d.cidx, toJson d.numParams, toJson d.numFields]
  | .recInfo d => .arr #[.str "recursor", toJson (d.all.map name), toJson d.numParams, toJson d.numIndices,
      toJson d.numMotives, toJson d.numMinors, toJson d.k,
      toJson (d.rules.map fun r => Json.arr #[name r.ctor, toJson r.nfields, term r.rhs])]

/-- Follow types, definitions (including opaque bodies), constructors and
reduction rules. Only the separate axiom audit descends into theorem proofs. -/
private def closure (env : Environment) (roots : List Name) (proofs : Bool) : IO (Array Name) := do
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut names := #[]
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"missing declaration {n}"
    if !proofs || c matches .axiomInfo _ then names := names.push n
    let deps := if !proofs && c.isTheorem then c.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet
    todo := deps.toList ++ todo
    if let .recInfo d := c then
      for r in d.rules do todo := r.ctor :: r.rhs.getUsedConstants.toList ++ todo
    if let .inductInfo d := c then todo := d.all ++ todo
  return names.qsort Name.lt

private def extract (dir : System.FilePath) : IO Unit := do
  let input ← IO.FS.readFile (dir / "targets")
  let mod :: targets := input.trimAscii.toString.splitOn "\n"
    | throw <| IO.userError "missing module"
  let env ← importModules #[{ module := mod.toName }] {}
  let roots := targets.map String.toName
  for n in roots do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"expected theorem {n}"
  let deps ← closure env roots false
  let axioms ← closure env roots true
  for ax in axioms do
    unless [``propext, ``Quot.sound, ``Classical.choice, ``sorryAx].contains ax do
      IO.FS.writeFile (dir / "audit") s!"unapproved axiom: {ax}"
      return
  IO.FS.withFile (dir / "records") .write fun out => do
    out.putStrLn versionString
    for m in env.header.moduleNames, data in env.header.moduleData do
      -- Even an unused axiom or a changed import edge must invalidate the pin.
      let axs := data.constants.filterMap fun c => if c.isAxiom then some c.name else none
      let edges := data.imports.map fun i =>
        Json.arr #[name i.module, toJson i.importAll, toJson i.isExported, toJson i.isMeta]
      out.putStrLn (Json.arr #[name m, toJson data.isModule, .arr edges,
        toJson ((axs.qsort Name.lt).map name)]).compress
    for n in deps do
      let some c := env.find? n | throw <| IO.userError s!"missing declaration {n}"
      let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
      out.putStrLn (Json.arr #[name env.header.moduleNames[idx.toNat]!, name n,
        toJson (c.levelParams.map name), toJson c.isUnsafe, term c.type, payload c]).compress
  IO.FS.writeFile (dir / "audit") (if axioms.contains ``sorryAx then "sorryAx" else "ok")
  IO.println s!"Read {deps.size} declarations across {env.header.moduleNames.size} modules"

#eval show Lean.CoreM Unit from do
  let file : System.FilePath := (← read).fileName
  extract (file.parent.getD ".")

end SpecFreeze
