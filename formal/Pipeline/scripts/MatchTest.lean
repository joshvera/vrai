import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Preservation.MatchPreservation
import Pipeline.Surface.Tr.Preservation.Cases

/-! Experimental #249. Synthetic parsed trees through both independent
request selection and the recording checker. No edited checker states. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.FirstMatch.Controls
open _root_.Surface TypedTLA
open Witness (ident path ref)
open Cases (disabled)

def named : List _root_.Surface.Arm := [
  .mk (.mk (.path (path "A" 125)) ⟨125,126⟩) disabled ⟨125,183⟩,
  .mk (.mk (.path (path "B" 184)) ⟨184,185⟩) (Cases.result 188 2) ⟨184,198⟩]

def extended := named ++ [.mk (.mk .wild ⟨201,202⟩) (Cases.result 208 1) ⟨201,218⟩]

def schema (tags : List String) : Schema := ⟨"S",[("E",tags)],[("n",.int)]⟩

theorem two {P : SExpr → Prop} (a : P disabled) (b : P (Cases.result 188 2)) :
    Arms (schema ["A","B"]) "E" P ["A","B"] named :=
  .named (x := ident "A" 125) rfl rfl a
    (.named (x := ident "B" 184) rfl rfl b .done)

theorem three {P : SExpr → Prop} (a : P disabled) (b : P (Cases.result 188 2))
    (c : P (Cases.result 208 1)) :
    Arms (schema ["C","A","B"]) "E" P ["C","A","B"] extended :=
  .named (x := ident "A" 125) rfl rfl a
    (.named (x := ident "B" 184) rfl rfl b (.wild c))

/-- Move the wildcard's constructor to the first position in the declaration.
The first written arm now tests the middle injection of a nested sum. -/
def graph (tag : String) : _root_.Surface.Graph :=
  let g := Cases.graph [] (.mk (.match_ (ref tag 121) extended) ⟨115,225⟩)
  let variant := _root_.Surface.Item.type ⟨ident "E" 5, [], .variant [
    ⟨ident "C" 11, .none, ⟨11,12⟩⟩, ⟨ident "A" 13, .none, ⟨13,14⟩⟩,
    ⟨ident "B" 15, .none, ⟨15,16⟩⟩], ⟨0,16⟩⟩
  { g with files := g.files.map fun f =>
    { f with ast := ⟨variant :: f.ast.items.drop 1⟩ } }

private def check (g : _root_.Surface.Graph) (tag : String) (tags : List String) (expected : List Int) :
    Except String Unit := do
  let some src := bounded g "demo" | throw s!"{tag}: outside the source fragment"
  let st ← Front.run g "demo"
  let cx := Capture.stepCx st
  let sp := (path tag 121).span
  let some (.ctor (.def_ id) j) := cx.resAtRec 0 sp | throw s!"{tag}: no constructor"
  let some (.def_ ty) := cx.tyAtRec 0 sp | throw s!"{tag}: missing type"
  let some ⟨owner,.variant cs⟩ := st.types[id]? | throw s!"{tag}: missing variant"
  unless owner == "E" && ty == id && (cx.wantAtRec 0 sp).isNone &&
      cs.all (·.fields.isEmpty) && cs.map (·.name) == tags && tags[j]? == some tag do
    throw s!"{tag}: incorrect recording"
  let a ← stepActOf st .int src.next.resolved Γ true
  let raw := successors src (row "n" 0)
  let (vs,err) := evalActionM elabCfg (targetEnv 0) a.a
  let ns ← vs.mapM fun v => match v with
    | .int n => pure n
    | _ => throw s!"{tag}: non-integer result"
  unless decide (raw = (expected.map (row "n"),false)) && ns == expected && !err do
    throw s!"{tag}: expected {expected}, got source {repr raw} and target {ns} (error {err})"

private def controls : Except String Unit := do
  check (Cases.graph [] (Cases.matching "A")) "A" ["A","B"] []
  check (Cases.graph [] (Cases.matching "B")) "B" ["A","B"] [1]
  check (graph "A") "A" ["C","A","B"] []
  check (graph "B") "B" ["C","A","B"] [2]
  check (graph "C") "C" ["C","A","B"] [1]

#eval show Lean.CoreM Unit from do
  for name in [``Arms.select, ``Arms.imp, ``Arms.ofBodies, ``FirstMatch.inject, ``guardAt, ``dispatch,
      ``recordedMatch, ``preserves, ``two, ``three] do
    let axs ← Lean.collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    IO.println s!"{name}: {axs.toList}"
  if let .error msg := controls then throwError "{msg}"
  IO.println "Verified first-match dispatch and 5 checked steps"

end Pipeline.Surface.Tr.Fragment.Preservation.FirstMatch.Controls
