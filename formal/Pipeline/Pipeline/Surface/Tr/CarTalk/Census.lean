import Pipeline.Surface.Tr.CarTalk.Model
import Pipeline.Surface.Tr.SumsEven.Census

/-! Observe the premises on the exporter's whole graph, including model_2.
Mutation graphs are never inventory rows. -/

namespace Pipeline.Surface.Tr.CarTalk
open _root_.Surface TypedTLA

private def restOf (g : _root_.Surface.Graph) : Except String Rest := do
  let [f] := g.files | throw "car_talk_puzzle files"
  let [_,_,.type a,.fn f1,.fn f2,.fn f3,.fn f4,.fn f5,.fn f6,.fn f7,
       _,_,.fn other,_,.model sibling] := f.ast.items | throw "car_talk_puzzle declarations"
  return ⟨a,[f1,f2,f3,f4,f5,f6,f7],other,sibling⟩

private def recordings (st : Check.St) : Except String Unit := do
  unless st.model.entries.map encModelEntry == entries.map encModelEntry &&
      st.effects.isEmpty && st.wantAt.isEmpty && st.monoWant.isEmpty &&
      st.monoTy.isEmpty && st.monoRes.isEmpty do throw "model_1 effective entries or context"
  for (name,decl,value) in [("N",nDecl,lit 40 ⟨2387,2389⟩),("P",pDecl,lit 4 ⟨2405,2406⟩)] do
    let some ⟨c,0,some v,0,true⟩ := st.consts.get? name | throw s!"missing {name}"
    unless encItem (.const c) == encItem (.const decl) && encExpr v == encExpr value do
      throw s!"wrong declaration or effective binding for {name}"
  unless ints.all (fun s => st.tyAt.get? (0,s) == some .int) &&
      [(1886,1917),(1921,1931)].all
        (fun s => st.tyAt.get? (0,s) == some (.tuple [.int,.int])) do throw "integer or tuple type"
  for (s,key) in [((1758,1761),"exp"),((1780,1784),"base"),((1791,1795),"base"),((1797,1800),"exp")] do
    let some (.local_ x) := st.resAt.get? (0,s) | throw "missing pow local"
    unless x == key do throw "misresolved pow local"
  for s in sites do
    let some (.fn "pow") := st.resAt.get? (0,s) | throw "pow call resolution"
  let some (.fn [.int,.int] .int) := st.callables.get? "pow" | throw "pow signature"
  let some (.fn "model_1_prints") := st.resAt.get? (0,2427,2441) | throw "assumption resolution"
  for fn in [original.power.fn,original.predicate] do
    let some (f,0) := st.fnDefs.get? fn.name.text | throw "missing declaration"
    unless encFnItem f == encFnItem fn do throw "wrong function body"

open SumsEven (retained)

private def controls (r : Rest) : Except String Unit := do
  let p := original
  let expected := [p.expected.e]
  let mutants := [
    ("base case", { p with power := { p.power with initial := 2 } }),
    ("recursive argument", { p with power := { p.power with decrement := 2 } }),
    ("multiply to add", { p with power := { p.power with multiply := false } }),
    ("first call only", { p with first := 6 }),
    ("tuple order", { p with left := p.right, right := p.left })]
  for (label,q) in mutants do
    let t ← accept (q.job r).graph "model_1"
    unless retained t [q.expected.e] do throw s!"{label}: wrong translation"
    if retained t expected then throw s!"{label}: retained original"
  -- Point the sibling at a different well-typed predicate. Check both selections.
  let other := { r.other with body := .mk [] (.mk (.bool false) ⟨1980,1985⟩) ⟨1978,1987⟩ }
  let g := (p.job { r with other }).graph
  unless retained (← accept g "model_1") expected do throw "sibling affected model_1"
  let t ← accept g "model_2"
  unless retained t [.boolLit false] && !retained t expected do throw "model selection"
  -- The literal 40 in the expression is independent of the model's N.
  let f := p.file r
  let n := _root_.Surface.ModelEntry.const ⟨"N",⟨2383,2384⟩⟩ (lit 41 ⟨2387,2389⟩) ⟨2377,2390⟩
  let changed := { model with entries := entries.set 0 n }
  let graph := { (p.job r).graph with files := [{ f with ast := ⟨f.ast.items.set 13 (.model changed)⟩ }] }
  let st ← Front.run graph "model_1"
  if (recordings st).isOk then throw "changed N matched original recordings"
  unless retained (← accept graph "model_1") expected do throw "N changed a literal"

def observe (g : _root_.Surface.Graph) : Except String String := do
  let r ← restOf g
  unless encGraph g == encGraph (original.job r).graph do throw "car_talk_puzzle graph mismatch"
  recordings (← Front.run g "model_1")
  unless retained (← accept g "model_1") [original.expected.e] do throw "model_1 retention"
  controls r
  return g.entry ++ " model_1"

end Pipeline.Surface.Tr.CarTalk
