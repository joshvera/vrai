import Pipeline.Surface.Tr.Preservation.ScalarReport

/-! Private #249/#273 controls shared by the embedded tests and receipt replay.
Compile these separately to keep the combined harness within its memory budget. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReportControl
open Pipeline.Surface.Tr

private structure ScalarInputs where
  graph : ByteArray
  ir : ByteArray
  report : ByteArray

private def scalarSample (primary : Bool) : ScalarInputs :=
  ⟨Fragment.ScalarExport.bytes primary, ScalarDemo.IRCapture.bytes primary,
   ScalarDemo.Report.sample primary⟩

/-- The private recipe pipes the six verified files in fixed order. Use the
reviewed samples for framing and exact comparison, then keep the input slices. -/
private def takePinned (expected : ByteArray) : StateT ByteArray Option ByteArray := do
  let bytes ← get
  let actual := bytes.extract 0 expected.size
  guard (actual == expected)
  set (bytes.extract expected.size bytes.size)
  return actual

private def takeScalar (primary : Bool) : StateT ByteArray Option ScalarInputs := do
  let expected := scalarSample primary
  return ⟨← takePinned expected.graph, ← takePinned expected.ir, ← takePinned expected.report⟩

/-- Compare the restricted report against an independently checked pair.
A well-spelled report with the opposite verdict must also be refused. -/
private def scalarReports (inputs : Bool → ScalarInputs) (hosted : Bool) : IO Unit := do
  let read := ScalarDemo.Report.read
  let run := ScalarDemo.Report.check
  let sample := fun primary => (inputs primary).report
  for (primary,q) in [(false,(1 : Int)),(true,2)] do
    let ⟨g,ir,report⟩ := inputs primary
    unless read report == some (!primary) && read (sample (!primary)) == some primary do
      throw (IO.userError "scalar report polarity changed")
    for other in [false,true] do
      for claim in [false,true] do
        let expected := if primary == other && primary == claim then
          some (ScalarDemo.BytePair.Verdict.mk q (!primary)) else none
        let actual := run g (inputs other).ir (sample claim)
        unless actual == expected do
          throw (IO.userError s!"wrong scalar comparison for {primary}/{other}/{claim}")
        if hosted then
          let result := match actual with
            | none => "refused"
            | some v => s!"q={v.q} safe={v.safe}"
          let label := Fragment.ScalarExport.literal
          IO.println s!"hosted scalar {q}/{label other}/{label claim} {result}"
    let some text := String.fromUTF8? report | throw (IO.userError "invalid sample encoding")
    for (label,bad) in [
        ("wrong model",text.replace "demo" "other"),
        ("ignored property",text.replace "[]" "[\"S::safe\"]"),
        ("duplicate model",text.replace "\"demo\"" "\"other\",\"model\":\"demo\""),
        ("conflicting verdict",text.replace "\"verdict\"" (if primary then
          "\"verdict\":\"safe\",\"verdict\"" else "\"verdict\":\"unsafe\",\"verdict\"")),
        ("unknown key",text.replace "{" "{\"extra\":0,"),
        ("unknown verdict",text.replace "safe" "certain"),
        ("truncated",(text.dropEnd 1).toString),("second report",text ++ text)] do
      unless (read bad.toUTF8).isNone && (run g ir bad.toUTF8).isNone do
        throw (IO.userError s!"accepted {label}")
    unless (read (report.push 255)).isNone && (run g ir (report.push 255)).isNone do
      throw (IO.userError "accepted invalid report UTF-8")
  let some good := String.fromUTF8? (sample false) | throw (IO.userError "missing safe report")
  for ds in ["","-1","02","1.0","1e2","null","2,\"depth\":2"] do
    unless (read (good.replace "\"depth\":2" ("\"depth\":" ++ ds)).toUTF8).isNone do
      throw (IO.userError s!"accepted malformed count {ds}")
  -- Changing ancillary numbers cannot change the checked verdict.
  let changed := ((good.replace ":2" ":0").replace ":3" ":1042").toUTF8
  let one := inputs false
  unless changed != one.report && run one.graph one.ir changed == some ⟨1,true⟩ do
    throw (IO.userError "comparison depended on ancillary count values")
  if hosted then
    unless ((takePinned one.report).run changed).isNone do
      throw (IO.userError "altered report passed the byte binding")
    IO.println "hosted scalar altered counts still safe, byte binding refused"

def samples : IO Unit := scalarReports scalarSample false

/-- Private replay for the experimental recipe. Read the full verified
stream before running the same comparisons as the embedded tests. -/
def replay (args : List String) : IO Unit := do
  -- The recipe validates identity and the receipt. Echo the explicit
  -- selection only after checking the same six byte sequences as before.
  let selection ← match args with
    | ["--experimental-scalar-report", "49228528088"] => pure none
    | ["--experimental-scalar-report", subject, run, attempt, digest] =>
      pure (some s!"{subject}-{run}-{attempt} {digest}")
    | _ => throw (IO.userError "expected the pinned replay or a full scalar selection")
  let bytes ← (← IO.getStdin).readBinToEnd
  let some (one,rest) := (takeScalar false).run bytes
    | throw (IO.userError "hosted scalar one differs from sample")
  let some (two,tail) := (takeScalar true).run rest
    | throw (IO.userError "hosted scalar two differs from sample")
  unless tail.isEmpty do throw (IO.userError "trailing hosted scalar bytes")
  if let some label := selection then IO.println s!"hosted scalar selection {label}"
  scalarReports (fun primary => if primary then two else one) true

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReportControl
