import Pipeline.Surface.Tr.Preservation.ScalarIRReader
import Pipeline.Surface.Tr.Preservation.ScalarPinned

/-! # Experimental #249/#273, constrained scalar IR captures

The two compact 2476-byte capture__demo.json files at 35d1704b
differ only at offset 457. SHA-256 digests of the external inputs
2612bb6e3a9781eebb7112658e7bd6c9496a7238786b921f96f7b4dd86db8c0e (two)
4ab5ac96953d7f897eb46c7ed52f78a791424e2a0379f406408f3b1c65e5c1b8 (one)

The proofs start with the embedded bytes. They do not authenticate the
capture process or use the partial production decoder.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.IRCapture
open ScalarExport (Chunk literal)
open scoped ScalarExport

private def before : List Chunk := [
  chunk% "{\"actions\":[{\"body\":{\"Yield\":{\"kind\":{\"Struct\":[1,[{\"kind\":{\"Int\":0},\"span\":{\"",
  chunk% "file\":0,\"hi\":80,\"lo\":79},\"ty\":1}]]},\"span\":{\"file\":0,\"hi\":82,\"lo\":72},\"ty\":2}}",
  chunk% ",\"locals\":[],\"name\":\"S::start\",\"params\":0,\"span\":{\"file\":0,\"hi\":84,\"lo\":50}},{",
  chunk% "\"body\":{\"Let\":{\"local\":1,\"then\":{\"Let\":{\"local\":2,\"then\":{\"Yield\":{\"kind\":{\"St",
  chunk% "ruct\":[1,[{\"kind\":{\"Local\":2},\"span\":{\"file\":0,\"hi\":176,\"lo\":175},\"ty\":1}]]},\"",
  chunk% "span\":{\"file\":0,\"hi\":178,\"lo\":168},\"ty\":2}},\"value\":{\"kind\":{\"Int\":"]

private def after : List Chunk := [
  chunk% "},\"span\":{\"file\":0,\"hi\":154,\"lo\":153},\"ty\":1}}},\"value\":{\"kind\":{\"Binary\":[\"Ad",
  chunk% "d\",{\"kind\":{\"Binary\":[\"Add\",{\"kind\":{\"Field\":[{\"kind\":{\"Local\":0},\"span\":{\"fil",
  chunk% "e\":0,\"hi\":132,\"lo\":128},\"ty\":2},0]},\"span\":{\"file\":0,\"hi\":134,\"lo\":128},\"ty\":1",
  chunk% "},{\"kind\":{\"Int\":1},\"span\":{\"file\":0,\"hi\":138,\"lo\":137},\"ty\":1}]},\"span\":{\"fil",
  chunk% "e\":0,\"hi\":138,\"lo\":128},\"ty\":1},{\"kind\":{\"Int\":1},\"span\":{\"file\":0,\"hi\":142,\"l",
  chunk% "o\":141},\"ty\":1}]},\"span\":{\"file\":0,\"hi\":142,\"lo\":128},\"ty\":1}}},\"locals\":[{\"na",
  chunk% "me\":\"self\",\"span\":{\"file\":0,\"hi\":105,\"lo\":101},\"ty\":2},{\"name\":\"x\",\"span\":{\"fi",
  chunk% "le\":0,\"hi\":123,\"lo\":122},\"ty\":1},{\"name\":\"x\",\"span\":{\"file\":0,\"hi\":150,\"lo\":14",
  chunk% "9},\"ty\":1}],\"name\":\"S::step\",\"params\":1,\"span\":{\"file\":0,\"hi\":233,\"lo\":89}}],\"",
  chunk% "consts\":[],\"files\":[\"capture.spock\"],\"fns\":[{\"body\":{\"kind\":{\"Bool\":true},\"spa",
  chunk% "n\":{\"file\":0,\"hi\":269,\"lo\":265},\"ty\":0},\"locals\":[{\"name\":\"self\",\"span\":{\"file",
  chunk% "\":0,\"hi\":253,\"lo\":249},\"ty\":2}],\"name\":\"S::allowed\",\"params\":1,\"recursive\":fal",
  chunk% "se,\"ret\":0,\"span\":{\"file\":0,\"hi\":271,\"lo\":238}},{\"body\":{\"kind\":{\"Binary\":[\"Lt",
  chunk% "\",{\"kind\":{\"Field\":[{\"kind\":{\"Local\":0},\"span\":{\"file\":0,\"hi\":304,\"lo\":300},\"t",
  chunk% "y\":2},0]},\"span\":{\"file\":0,\"hi\":306,\"lo\":300},\"ty\":1},{\"kind\":{\"Int\":2},\"span\"",
  chunk% ":{\"file\":0,\"hi\":310,\"lo\":309},\"ty\":1}]},\"span\":{\"file\":0,\"hi\":310,\"lo\":300},\"t",
  chunk% "y\":0},\"locals\":[{\"name\":\"self\",\"span\":{\"file\":0,\"hi\":288,\"lo\":284},\"ty\":2}],\"n",
  chunk% "ame\":\"S::safe\",\"params\":1,\"recursive\":false,\"ret\":0,\"span\":{\"file\":0,\"hi\":312,",
  chunk% "\"lo\":276}}],\"model\":{\"assumptions\":[],\"constraints\":[0],\"deadlock\":true,\"fairn",
  chunk% "ess\":[],\"init\":0,\"invariants\":[1],\"name\":\"demo\",\"next\":1,\"properties\":[],\"span",
  chunk% "\":{\"file\":0,\"hi\":482,\"lo\":366},\"step_constraints\":[],\"step_properties\":[],\"sym",
  chunk% "metry\":[],\"view\":null},\"state\":1,\"types\":[{\"kind\":{\"Variant\":[{\"fields\":[],\"na",
  chunk% "me\":\"A\",\"span\":{\"file\":0,\"hi\":12,\"lo\":11}},{\"fields\":[],\"name\":\"B\",\"span\":{\"fi",
  chunk% "le\":0,\"hi\":16,\"lo\":15}}]},\"name\":\"E\",\"span\":{\"file\":0,\"hi\":16,\"lo\":0}},{\"kind\"",
  chunk% ":{\"Struct\":[{\"name\":\"n\",\"span\":{\"file\":0,\"hi\":34,\"lo\":28},\"ty\":1}]},\"name\":\"S\"",
  chunk% ",\"span\":{\"file\":0,\"hi\":36,\"lo\":17}}],\"tys\":[\"Bool\",\"Int\",{\"Def\":1}]}"]

def chunks (primary : Bool) :=
  before ++ (if primary then chunk% "2" else chunk% "1") :: after

def bytes (primary : Bool) := (ScalarExport.text (chunks primary)).toUTF8

theorem primary_read : IRReader.read.run ((chunks true).flatMap Chunk.chars) =
    some (Export.fixture 2,[]) := by rfl

theorem control_read : IRReader.read.run ((chunks false).flatMap Chunk.chars) =
    some (Export.fixture 1,[]) := by rfl

theorem exact_bytes (primary : Bool) :
    IRReader.decode (bytes primary) = some (Export.fixture (literal primary)) := by
  cases primary
  · exact IRReader.decode_of_read control_read
  · exact IRReader.decode_of_read primary_read

/-- Full program recognition by the total reader. The existing fixture
pattern checks every Program field, including the constraint list. -/
theorem recognized (primary : Bool) (q : Int) :
    (IRReader.decode (bytes primary)).bind Export.literal = some q ↔
      q = literal primary := by
  rw [exact_bytes]
  change some (literal primary) = some q ↔ _
  rw [Option.some.injEq,eq_comm]

/-- No recognition hypothesis. Both inputs are bytes and the same
decoded program witnesses the source, typed and IR verdicts. -/
theorem both (primary : Bool) :
    ∃ p src t, IRReader.decode (bytes primary) = some p ∧ Pinned.Result primary p src t := by
  obtain ⟨src,t,h⟩ := Pinned.both primary
  exact ⟨_,src,t,exact_bytes primary,h⟩

/-- Swapping just the IR breaks the admitted edge at the common reset. -/
theorem paired_iff (primary other : Bool) :
    (∃ p src t, IRReader.decode (bytes other) = some p ∧ Pinned.Result primary p src t) ↔
      primary = other := by
  constructor
  · rintro ⟨p,_,_,read,a⟩
    obtain ⟨p',_,_,read',b⟩ := both other
    have eq := Option.some.inj (read.symm.trans read')
    subst p'
    exact a.unique b
  · rintro rfl
    exact both primary

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.IRCapture
