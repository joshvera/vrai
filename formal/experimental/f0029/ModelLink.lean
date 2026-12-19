import ModelBlocks

/- One direct parameterized import, used only as the result type of
entry-unit record projections. The selected model cannot request a
refinement, a foreign action or a temporal property. Resolve imported
constants and aliases in their own layout, before qualifying their
evidence roots. A qualified type is never an unqualified local type. -/
namespace F0029.Machine
open Surface

def importBindings (h : Frame.Input) (root : Layout) (items : List Item)
    (u : UseItem) : Option (List Frame.Binding) :=
  u.givens.mapM fun
    | .const id (.mk (.path ⟨[actual],_⟩) _) sp => do
      let [f] := root.constants.filter (·.key == actual.text) | none
      let [b] := h.given.filter (·.id.text == actual.text) | none
      let [c] := items.filterMap (fun
        | .const c => if c.name.text == id.text then some c else none
        | _ => none) | none
      guard (f.result == .int && bare c.ty == some "Int" && c.value.isNone)
      -- Only closed integer overrides may cross this boundary. No
      -- expression is reinterpreted in a different lexical scope.
      let .mk (.int _) _ := b.expr | none
      return ⟨id,b.expr,sp⟩
    | _ => none

def projection (l dep : Layout) (unit : String) (f : FnItem) : Option Function := do
  guard (f.kind == .fn && f.selfParam.map (·.mode) == some .move && !f.isSpec &&
    f.params.isEmpty && f.typeParams.isEmpty && variableName l f.name.text)
  let .mk (.path ⟨[m,s],_⟩ []) _ := f.ret | none
  let .mk [] (.mk (.struct ⟨[u,r],_⟩ [] fs none) _) _ := f.body | none
  guard (m.text == unit && u.text == unit && s.text == dep.owner && r.text == dep.owner &&
    fs.length == dep.columns.length && distinct (fs.map (·.1.text)))
  let values ← dep.columns.mapM fun (k,t) => do
    let some (_,some e) := fs.find? (·.1.text == k) | none
    return Term.ascribe t (← expression l true [] (some t) e)
  let repr ← pack Shape.pair (dep.columns.map Prod.snd)
  let key := unit ++ "::" ++ dep.owner
  return ⟨f.name.text,[],.named key repr,.brand key (← pack Term.join values)⟩

def resolveLinked (g : Graph) (f d : SourceFile) (h : Frame.Input) : Except Stop Program := do
  let [u] := f.ast.items.filterMap (fun | .use u => some u | _ => none) | throw .units
  let some main := f.module | throw .units
  let .path := u.imports | throw .units
  let unit := u.module.file.text
  unless h.domains.isEmpty && u.module.dirs.isEmpty && u.alias.isNone &&
      distinct [main,unit] && d.module == some unit &&
      f.path == g.entry && f.path == g.root ++ "/" ++ main ++ ".spock" &&
      d.path == g.root ++ "/" ++ unit ++ ".spock" do throw .units
  let items := f.ast.items.filter fun | .use _ => false | _ => true
  let p ← resolveInline items h
  let [s] := items.filterMap (fun | .struct s => some s | _ => none) | throw .declarations
  let [impl] := items.filterMap (fun | .impl i => some i | _ => none) | throw .declarations
  let base ← environment h items s
  let l := {base with functions := p.functions,methods := p.methods}
  let foreignItems := d.ast.items
  let [dst] := foreignItems.filterMap (fun | .struct t => some t | _ => none) | throw .units
  let args ← need .units (importBindings h l foreignItems u)
  let dep ← environment {h with given := args} foreignItems dst
  -- The imported data interface consists of a monomorphic record,
  -- integer range aliases and constants. Keep both owners distinct.
  unless dst.typeParams.isEmpty && dst.derived.isEmpty && dep.variants.isEmpty do throw .units
  let mut projections := []
  for fn in impl.items do
    if fn.kind == .fn && fn.selfParam.isSome && !p.methods.any (·.key == fn.name.text) then
      let decl ← need (.function fn.name.text) (projection l dep unit fn)
      projections := projections ++ [decl]
  if projections.isEmpty then throw .units
  let qualified := fun x => unit ++ "::" ++ x
  let cs := dep.constants.map fun c => {c with key := qualified c.key}
  let rs := dep.ranges.map fun (k,t) => (qualified k,t)
  unless distinct ((p.constants ++ cs).map Function.key) && distinct ((p.ranges ++ rs).map Prod.fst)
    do throw .declarations
  return {p with
    constants := p.constants ++ cs, ranges := p.ranges ++ rs,
    methods := p.methods ++ projections}

def resolveInput (g : Graph) (name : String) (h : Frame.Input) : Except Stop Program :=
  match g.files with
  | [f,d] => resolveLinked g f d h
  | _ => resolveSingle g name h

end F0029.Machine
