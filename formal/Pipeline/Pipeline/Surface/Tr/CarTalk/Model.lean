import Pipeline.Surface.Tr.CarTalk.Expression
import Pipeline.Surface.Tr.SumsEven.Model

/-! Keep both models and the rest of the file. Only model_1 is claimed.
The assumption contains literal arguments, not reads of N or P. -/

namespace Pipeline.Surface.Tr.CarTalk
open _root_.Surface TypedTLA
open Fragment.Preservation.Extension Fragment.Whole2

def nDecl : ConstItem := ⟨⟨"N",⟨534,535⟩⟩,ty "Int" ⟨537,540⟩,none,⟨528,541⟩⟩
def pDecl : ConstItem := ⟨⟨"P",⟨549,550⟩⟩,ty "Int" ⟨552,555⟩,none,⟨543,556⟩⟩
def selected := ref "model_1_prints" ⟨2427,2441⟩
def entries : List _root_.Surface.ModelEntry :=
  [.const ⟨"N",⟨2383,2384⟩⟩ (lit 40 ⟨2387,2389⟩) ⟨2377,2390⟩,
   .const ⟨"P",⟨2401,2402⟩⟩ (lit 4 ⟨2405,2406⟩) ⟨2395,2407⟩,
   .set ⟨"assumptions",⟨2412,2423⟩⟩ (.mk (.seq [selected]) ⟨2426,2442⟩) ⟨2412,2443⟩]
def model : ModelItem := ⟨⟨"model_1",⟨2363,2370⟩⟩,none,entries,⟨2357,2445⟩⟩

structure Rest where
  abbrevDecl : _root_.Surface.TypeItem
  helpers : List SFn
  other : SFn
  sibling : ModelItem

def entry := "specs/car_talk_puzzle.spock"
def Puzzle.file (p : Puzzle) (r : Rest) : SourceFile :=
  ⟨entry,some "car_talk_puzzle",
    ⟨[.const nDecl,.const pDecl,.type r.abbrevDecl] ++ r.helpers.map _root_.Surface.Item.fn ++
      [.fn p.power.fn,.fn p.predicate,.fn r.other,.model model,.model r.sibling]⟩⟩

def Puzzle.job (p : Puzzle) (r : Rest) : Job Puzzle :=
  ⟨⟨entry,"specs",["model_1","model_2"],[("model_1",none),("model_2",none)],[p.file r]⟩,"model_1",p⟩

structure Tables (p : Puzzle) (st : Check.St) : Prop extends Reads p.power st where
  effective : st.model.entries = entries
  effects : st.effects = []
  nValue : st.consts.get? "N" = some ⟨nDecl,0,some (lit 40 ⟨2387,2389⟩),0,true⟩
  pValue : st.consts.get? "P" = some ⟨pDecl,0,some (lit 4 ⟨2405,2406⟩),0,true⟩
  name : st.resAt.get? (0,2427,2441) = some (.fn "model_1_prints")
  predicate : st.fnDefs.get? "model_1_prints" = some (p.predicate,0)

variable {st : Check.St} {p : Puzzle} {r : Rest}

theorem Tables.hit (h : Tables p st) : assumption st selected = .ok p.expected := by
  refine SumsEven.closedAssumption (f := p.predicate) (sp := ⟨1880,1933⟩)
    (name := "model_1_prints") ?_ rfl rfl rfl rfl h.toReads.expression
  have key : pathKey st 0 (path "model_1_prints" ⟨2427,2441⟩) = "model_1_prints" := by
    unfold pathKey
    erw [h.name]
  unfold refFn
  rw [show refPath selected = .ok (path "model_1_prints" ⟨2427,2441⟩) from rfl,bindOk]
  dsimp only
  rw [key,h.predicate]
  rfl

theorem Tables.full (h : Tables p st) :
    ∃ ok, trFull st = .ok (SumsEven.result [p.expected] ok) := by
  have effective : setting st = settingIn entries := by
    have expanded : entriesIn st = .ok (entries,0) := by rw [entriesIn,h.effective]; rfl
    funext k
    rw [setting,entriesOf,expanded]; rfl
  apply SumsEven.assembleStateless
  · rw [stateless,h.effective]; rfl
  · rw [effective]; rfl
  · rw [effective]; rfl
  rw [effective]
  change [selected].mapM (assumption st) = .ok [p.expected]
  simp only [List.mapM_cons,h.hit]
  rfl

def Kept (p : Puzzle) (_ : Check.St) (t : TFull) : Prop :=
  ∃ ok, t = SumsEven.result [p.expected] ok

/-- The recording checker and its tables are premises. Translation of the
selected graph at the real entry point, typing and retention are conclusions. -/
theorem complete (run : Check.checkModel (p.job r).graph "model_1" true = .ok st) (h : Tables p st) :
    ∃ t, Job.Exact Kept (p.job r) t := by
  have front : Front.run (p.job r).graph "model_1" = .ok st := by rw [Front.run,run]; rfl
  obtain ⟨ok,full⟩ := h.full
  have accepted := accept_iff.mpr ⟨p.file r,st,rfl,front,full,by
    unfold disciplineOf boundOf
    rw [h.effects]; rfl⟩
  exact ⟨_,st,front,full,accepted,accept_typed accepted,ok,rfl⟩

theorem carTalk (run : Check.checkModel (original.job r).graph "model_1" true = .ok st)
    (h : Tables original st) : ∃ t, Job.Exact Kept (original.job r) t := complete run h

theorem rejectChanged {t : TFull} (changed : t.model.M ≠ SumsEven.target [p.expected]) :
    ¬Kept p st t := by
  rintro ⟨_,rfl⟩
  exact changed rfl

end Pipeline.Surface.Tr.CarTalk
