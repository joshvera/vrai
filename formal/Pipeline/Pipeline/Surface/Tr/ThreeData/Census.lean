import Pipeline.Surface.Tr.ThreeData.Model
import Surface.Json

/-! Observations on the real inventory, separate from the conditional proof. -/

namespace Pipeline.Surface.Tr.ThreeData
open _root_.Surface TypedTLA
open Fragment.Witness (ident path ref ty receiver)

open Fragment.Whole2

private def bound (st : Check.St) (n : Int) (i : Nat) : Bool := Id.run do
  let some (e,0,false) := st.boundExprs.get? (toString n) | return false
  return encExpr e == encExpr (RangeState.lit n ⟨i,i+1⟩)

private def found (st : Check.St) (key : String) (f : SFn) : Bool := Id.run do
  let some (d,0) := st.fnDefs.get? key | return false
  return encFnItem d == encFnItem f

private def sameRef : Option Check.Res → Check.Res → Bool
  | some (.fn x),.fn y | some (.local_ x),.local_ y => x == y
  | _,_ => false

/-- Check each component of Tables on the recording for this exact graph. -/
def tables (p : Protocol) (st : Check.St) : Except String Unit := do
  unless st.model.entries.map encModelEntry == p.source.model.entries.map encModelEntry &&
      st.effects.isEmpty && st.fxOps.isEmpty && st.opaqueTys.isEmpty && st.atomBases.isEmpty &&
      st.monoTy.isEmpty && st.monoPat.isEmpty && st.monoRes.isEmpty &&
      st.monoWant.isEmpty && st.wantAt.isEmpty do throw "unexpected model settings or context"
  let some ⟨"Data",.atoms xs⟩ := (st.types[0]? : Option Check.TypeDef) | throw "expected atoms"
  unless xs == p.atoms do throw "atom domain"
  let some ⟨owner,.struct fields⟩ := (st.types[1]? : Option Check.TypeDef) | throw "record schema"
  unless owner == p.owner && fields.map (fun f => (f.name,f.ty)) ==
      p.fields.map (fun f => (f.name,f.ty)) && st.stateTy == some (.def_ p.id) &&
      st.typeUnits[1]? == some 0 do throw "record layout"
  if let .channel := p then
    let some ⟨"State",.struct [⟨"chan",.def_ 1⟩]⟩ := (st.types[2]? : Option Check.TypeDef) | throw "channel wrapper"
    unless st.typeUnits[2]? == some 0 do throw "channel unit"
  unless bound st 0 p.lower && bound st 1 (p.lower+4) do throw "bit bounds"
  for (i,j,x) in p.tySites do
    unless st.tyAt.get? (0,i,j) == some x do throw s!"type at {i}:{j}"
  for (i,j,x) in p.patSites do
    unless st.patTy.get? (0,i,j) == some x do throw s!"binder at {i}:{j}"
  for (i,j,x) in p.resSites do
    unless sameRef (st.resAt.get? (0,i,j)) x do throw s!"resolution at {i}:{j}"
  unless found st "State::init" p.source.start && found st "State::next" p.source.step do
    throw "selected actions"
  for f in p.source.helpers do
    let k := "State::" ++ f.name.text
    unless found st k f do throw s!"helper body {k}"
    let some (.action args ret) := st.callables.get? k | throw s!"helper {k}"
    unless args == (.def_ p.id :: f.params.map fun _ => .def_ 0) && ret == .def_ p.id do
      throw s!"helper signature {k}"
  if let .alternating := p then
    let .ok ((s,0),_) := (Check.findSpec (path "main" 1482)).run { st with cur := 0 }
      | throw "spec lookup"
    unless encItem (.spec s) == encItem (.spec AB.main) do throw "wrong spec"

private def matchesResult (p : Protocol) (t : TFull) (m : Pipeline.Model)
    (inductiveBody : TypedTLA.Expr) (names := [typesName]) : Bool := Id.run do
  let some [inv] := t.inductiveInv | return false
  let .ok [] := t.rankings | return false
  return t.model.S == p.state && t.model.M == m && inv.e == inductiveBody &&
    !t.assumptionsOnly && t.state == "State" && t.invNames == names &&
    t.stabs.isEmpty && t.props.isEmpty && t.propErrs.isEmpty && t.ignored.isEmpty &&
    t.leads.isEmpty && t.constraintNames.isEmpty && t.stepConstraintNames.isEmpty &&
    t.stepPropNames.isEmpty && t.terminalName.isNone

def retained (p : Protocol) (t : TFull) := matchesResult p t p.target p.invariant

def observe (p : Protocol) (g : _root_.Surface.Graph) : Except String String := do
  unless encGraph g == encGraph p.job.graph do throw s!"source mismatch {g.entry}"
  let st ← Front.run g p.job.name
  tables p st
  unless retained p (← accept g p.job.name) do throw s!"retention {g.entry}"
  return g.entry ++ " " ++ p.job.name

-- All mutants must still check and translate. Compare to the changed
-- target first so an unrelated rejection cannot count as a killed mutant.
private def reject (p : Protocol) (label : String) (s : Source) (m : Pipeline.Model)
    (inv := p.invariant) (names := [typesName]) : Except String Unit := do
  let t ← accept s.graph p.job.name
  unless matchesResult p t m inv names do throw s!"unexpected result for {label}"
  if retained p t then throw s!"retained {label}"

private def wireControls : Except String Unit := do
  let p := Protocol.wire
  let s := Wire.source
  let m := p.target
  let es := s.model.entries
  let .oneOf x _ rest := m.init | throw "wire initializer"
  let .oneOf y domain ret := rest | throw "wire bit choice"
  let .any [.req guard (.oneOf v _ body),rcv] := m.next | throw "wire alternatives"
  let changed := es.set 0 (.atoms (ident "Data" 920) [ident "d1" 928,ident "d2" 932] ⟨915,940⟩)
  reject p "smaller atom set" {s with model.entries := changed}
    {m with init := .oneOf x two rest, next := .any [.req guard (.oneOf v two body),rcv]}
  let alt := es.set 2 (.set (ident "next" 969) (qualified "rcv" 976 986) ⟨969,987⟩)
  reject p "inline next" {s with model.entries := alt} {m with next := rcv}
  let off := _root_.Surface.ModelEntry.set (ident "deadlock" 990)
    (.mk (.bool false) ⟨1001,1006⟩) ⟨990,1007⟩
  reject p "changed default" {s with model.entries := es ++ [off]} {m with deadlock := false}
  let extra : SFn :=
    { Wire.rcv with
      kind := .fn, name := ident "extra" 1100,
      ret := ty "Bool" 1115, body := .mk [] (.mk (.bool true) ⟨1122,1126⟩) ⟨1120,1128⟩ }
  let inv := _root_.Surface.ModelEntry.set (ident "invariants" 1140)
    (.mk (.seq [qualified "extra" 1154 1166]) ⟨1153,1167⟩) ⟨1140,1168⟩
  reject p "extra invariant"
    {s with helpers := s.helpers ++ [extra], model.entries := es ++ [inv]}
    {m with invs := [p.invariant,.boolLit true]} p.invariant [typesName,"extra"]

  let [d,.struct state] := s.declarations | throw "wire declarations"
  let [a,b,c] := state.fields | throw "wire fields"
  let wide := {b with ty := .mk (.range (RangeState.lit 0 ⟨402,403⟩)
    (RangeState.lit 2 ⟨406,407⟩) true) ⟨402,407⟩}
  let wideInv := TypedTLA.Expr.and (.mem ready (.rangeSet (.intLit 0) (.intLit 2)))
    (.mem ack p.bitDomain)
  let altered := {s with declarations := [d,.struct {state with fields := [a,wide,c]}]}
  let out ← accept altered.graph p.job.name
  let wider := {m with invs := [wideInv]}
  unless matchesResult p out wider wideInv do throw "changed field range"
  if matchesResult p out wider p.invariant || matchesResult p out m wideInv || retained p out then
    throw "retained original model or inductive bound"

  let .mk [] (.mk (.any [val,bit] block) span) whole := s.start.body | throw "wire choices"
  let swapped := {s.start with body := .mk [] (.mk (.any [bit,val] block) span) whole}
  reject p "swapped binders" {s with start := swapped} {m with init := .oneOf y domain (.oneOf x three ret)}
  let .block (.mk [] (.mk (.struct name args fields base) sp) site) := block | throw "wire record"
  let fs := fields.set 2 (ident "ack" 526,some (RangeState.lit 0 ⟨531,534⟩))
  let init := draw [val,bit] span.lo site.lo site.hi (.mk (.struct name args fs base) sp)
  reject p "changed initializer" {s with start.body := .mk [] init whole}
    {m with init := .oneOf x three (.oneOf y domain (write (.var x) (.var y) (.intLit 0)))}

  let .mk [.require (.mk (.binary _ l r) cond) pos] tail blockSpan := Wire.rcv.body
    | throw "receive guard"
  let eq := {Wire.rcv with body := .mk [.require (.mk (.binary .eq l r) cond) pos] tail blockSpan}
  let .req _ update := rcv | throw "receive action"
  let first := Action.req guard (.oneOf v three body)
  reject p "equality in receive" {s with helpers := [Wire.send,eq]}
    {m with next := .any [first,.req guard update]}
  let .mk ss (.mk (.any bs (.block (.mk [] (.mk (.struct n ts given base) q) bq))) aq) fq :=
    Wire.send.body | throw "send shorthand"
  let change := fun fields =>
    let record := _root_.Surface.Expr.mk (.struct n ts fields base) q
    let draw := _root_.Surface.Expr.mk (.any bs (.block (.mk [] record bq))) aq
    {s with helpers := [{Wire.send with body := .mk ss draw fq}, Wire.rcv]}
  let old := given.set 0 (ident "val" 656,some (get (selfAt 1200) "val" 1205 1208))
  reject p "shorthand replaced with old value" (change old)
    {m with next := .any [.req guard (.oneOf v three
      (write (.fst (.var "self")) (flipBit ready) ack)),rcv]}
  let copy := given ++ [(ident "ack" 1210,some (get (selfAt 1215) "rdy" 1220 1223))]
  reject p "overwritten spread field" (change copy)
    {m with next := .any [.req guard (.oneOf v three
      (write (.var v) (flipBit ready) ready)),rcv]}

private def otherControls : Except String Unit := do
  let p := Protocol.channel
  let m := p.target
  let s := Channel.source
  let .any [.oneOf x dom (.letAct v arg (.req guard sendAct)),rcv] := m.next
    | throw "channel choice"
  let old := get (get (selfAt 1150) "chan" 1155 1159) "val" 1160 1163
  let branch := draw [dataB "d" 939 942] 935 947 963 (invoke 949 "send" 961 [.mk none old])
  let step := _root_.Surface.Expr.mk (.any [] (.arms [branch,invoke 977 "rcv" 987 []])) ⟨917,998⟩
  reject p "different helper argument" {s with step.body := .mk [] step ⟨907,1004⟩}
    {m with next := .any [.oneOf x dom (.letAct v (.fst (.var "self")) (.req guard sendAct)),rcv]}
  let .mk ss (.mk (.struct name args [(key,some (.mk (.struct n ts fs b) q))] base) sp) pos :=
    Channel.send.body | throw "nested update"
  let chan := _root_.Surface.Expr.mk (.struct n ts (fs.take 1) b) q
  let edit := _root_.Surface.Expr.mk (.struct name args [(key,some chan)] base) sp
  let sendFn := {Channel.send with body := .mk ss edit pos}
  let changed := Action.oneOf x dom (.letAct v arg (.req guard (write (.var v) ready ack)))
  reject p "lost inner write" {s with helpers := [sendFn,Channel.rcv]}
    {m with next := .any [changed,rcv]}

  let p := Protocol.alternating
  let s := AB.source
  let m := p.target
  let noFair := { AB.main with entries := AB.main.entries.take 2 }
  reject p "dropped spec fairness" {s with spec := some noFair} {m with fairness := []}
  let strong := _root_.Surface.Expr.mk (.call (ref "strongly_fair" 1362)
    [.mk none (qualified "c_rcv_msg" 1376 1392)]) ⟨1362,1393⟩
  let seq := _root_.Surface.Expr.mk (.seq [strong,weak "c_rcv_ack" 1395 1424]) ⟨1361,1425⟩
  let spec := { AB.main with
    entries := noFair.entries ++ [.set (ident "fairness" 1350) seq ⟨1350,1426⟩] }
  reject p "strengthened message fairness" {s with spec := some spec}
    {m with fairness := [⟨true,AB.message⟩,⟨false,AB.acknowledge⟩]}
  let .mk [] (.mk (.any bs (.block (.mk [] (.mk (.struct n ts fs b) q) site))) aq) fq :=
    s.start.body | throw "mixed initializer"
  let swapped := (fs.take 3) ++ [(ident "sent" 593,some (ref "rcvd" 1550)),
    (ident "rcvd" 599,some (ref "sent" 1560))]
  let init := draw bs aq.lo site.lo site.hi (.mk (.struct n ts swapped b) q)
  let bit := TypedTLA.Expr.var "init.s_bit"
  let result := AB.write bit bit bit (.var "init.rcvd") (.var "init.sent")
  reject p "swapped Data fields" {s with start.body := .mk [] init fq}
    {m with init := .oneOf "init.s_bit" p.bitDomain (.oneOf "init.sent" two
      (.oneOf "init.rcvd" two result))}

/-- The range census checks all 264 recordings in this recipe. Check the
same inventory keys here and count only exact, distinct batch jobs. -/
def census (input inventory : String) : IO Unit := do
  let mut pending : Std.HashSet String := {}
  for line in (← IO.FS.lines inventory).drop 1 do
    let k ← IO.ofExcept (Lean.Json.parse line >>= (·.getObjValAs? String "model"))
    if pending.contains k then throw <| IO.userError s!"duplicate inventory row {k}"
    pending := pending.insert k
  let total := pending.size
  unless total == 264 do throw <| IO.userError s!"expected 264 models, got {total}"
  let mut admitted := []
  for line in ← IO.FS.lines input do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      let k := g.entry ++ " " ++ m
      unless pending.contains k do throw <| IO.userError s!"unexpected model {k}"
      pending := pending.erase k
    for j in trio do
      if g.entry == j.graph.entry then
        admitted := (← IO.ofExcept (observe j.source g)) :: admitted
  unless pending.isEmpty do throw <| IO.userError s!"missing models {pending.toList}"
  unless admitted.length == 3 do throw <| IO.userError "three-data count"
  for k in admitted.reverse do IO.println s!"Admitted {k}"
  IO.ofExcept wireControls
  IO.ofExcept otherControls
  IO.println "Rejected 15 translated mutations across the three protocols"
  IO.println s!"Three-data admissions {admitted.length}/{total}"

end Pipeline.Surface.Tr.ThreeData
