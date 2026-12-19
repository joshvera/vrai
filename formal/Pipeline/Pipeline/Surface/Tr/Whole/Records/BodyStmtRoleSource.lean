import Pipeline.Surface.Tr.Whole.Records.BodyStmtWindowEntry
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleWalk
import Pipeline.Surface.Tr.Whole.Records.BodyConstantOrigin

/-! F0019, #440. Locate a charged pattern in the file of the
committed visit. File budgets distinguish pattern and expression sites. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory hiding visit
open BodyHistory.Slots BodyLimits.Occurrence
open BodyLayout.ConstantRows (assignmentItem separateAt)

variable {st b u : St} {c : Cx} {sp s loc : Span} {n d : Nat} {act : Bool}
  {x e tail : SExpr} {p : _root_.Surface.Pattern} {arms : List _root_.Surface.Arm}
  {xs : List SStmt} {rs : BodyLimits.RequestRoots st}

/-- Charge a nested site to the selected match, including depths
too small to visit the pattern successfully. -/
theorem matchCharge (mem : _root_.Surface.Arm.mk p e loc ∈ arms) (cost : Charged sp p) :
    ByRole.Cost sp (visit d (.expr (.mk (.match_ x arms) s))) 1 .pattern := by
  cases d with
  | zero => intro _ _ h; rw [visit] at h; contradiction
  | succ d =>
    rw [BodyLimits.Occurrence.visit.eq_def]
    dsimp only
    apply ByRole.Cost.seq (j := 1) ByRole.growsAdd
    apply ByRole.Cost.seq (j := 1) ByRole.growsVisit
    apply chargeAt mem (fun _ => ByRole.growsVisit)
    cases d with
    | zero => intro _ _ h; rw [visit] at h; contradiction
    | succ d =>
      rw [BodyLimits.Occurrence.visit.eq_def]
      exact ByRole.Cost.seq (cost d) ByRole.growsVisit

theorem suffixCharge {ret} (slot : SlotInSuffix e u ret tail act d b xs)
    (cost : ByRole.Cost sp (visit n (.expr e)) 1 .pattern) :
    ByRole.Cost sp (suffixSites n xs tail) 1 .pattern := by
  have grow {ys : List SStmt} : ByRole.Grows sp (suffixSites n ys tail) .pattern :=
    ByRole.Grows.seq (ByRole.growsList fun _ => ByRole.growsStmt) ByRole.growsVisit
  induction slot with
  | value | step =>
    rw [suffixCons, statements]
    exact ByRole.Cost.seq (ByRole.Cost.seq ByRole.growsVisit
      (ByRole.Cost.seq (ByRole.growsOpt fun _ => ByRole.growsVisit) cost)) grow
  | matching =>
    rw [suffixCons, statements]
    exact ByRole.Cost.seq (ByRole.Cost.seq ByRole.growsVisit cost) grow
  | result eq _ => rw [suffixNil,eq]; exact cost
  | next _ _ ih => rw [suffixCons]; exact ByRole.Cost.seq ByRole.growsStmt ih

def BodyCharge (st : St) (unit : Nat) (sp : Span) : Prop :=
  unit < st.units.size ∧ ∃ f ∈ sourceFns st unit, ByRole.Cost sp (bodySites f) 1 .pattern

theorem selectedCharge {Γ} (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act d b xs tail n Γ c)
    (slot : SlotInSuffix e u (if act then rs.state else .bool) tail act d b xs)
    (cost : ByRole.Cost sp (visit (checkDepth-1) (.expr e)) 1 .pattern) :
    BodyCharge c.st c.unit sp := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨w⟩ := checkedHistory hc
  have path := here.path
  clear here
  induction path with
  | suffix _ head move ih =>
    have same := moveCaller move
    have unit := congrArg Cx.unit same
    have state := congrArg Cx.st same
    simp only [caller] at unit state
    rw [state,unit]
    exact ih (.next head slot)
  | root entry body =>
    obtain ⟨_,q,atJob,item,action,_,_,state,unit,_⟩ := RhsSlots.selectedEntry w selected entry
    obtain ⟨job,pos,hit⟩ := Option.bind_eq_some_iff.mp atJob.position
    have mem := List.mem_of_getElem? pos
    have home := ((Log.visitLog (w.completed job mem)).block _ hit).1
    obtain ⟨ph⟩ := phases w
    have row := lines ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
    rw [state,unit,home]
    refine ⟨row.unit,_,row.source,?_⟩
    rw [← (row.block _ hit).2.1,item,bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,
      blockSites]
    exact suffixCharge slot cost

theorem BodyCharge.other {unit : Nat} {i : _root_.Surface.Item} (charge : BodyCharge st unit sp)
    (inj : BodyLimits.SpanInjective st) (mem : i ∈ st.units[unit]!.file.items)
    (empty : functions i = []) : ByRole.Room sp (itemSites i) 0 .pattern := by
  obtain ⟨lt,f,src,cost⟩ := charge
  obtain ⟨j,decl,owns⟩ := List.mem_flatMap.mp src
  refine separateAt (fun _ => ByRole.growsItem) (ByRole.fileRoom inj lt sp) decl ?_ mem ?_
  · exact fun zero => Nat.not_succ_le_zero _ ((ByRole.itemRoom zero _ owns).bound cost)
  · rintro rfl
    rw [empty] at owns
    contradiction

theorem BodyCharge.assignment {g model} {w : History g model c.st} {name row value}
    (charge : BodyCharge c.st c.unit sp) (ph : Phases w)
    (inj : BodyLimits.SpanInjective c.st) (found : c.st.consts.get? name = some row)
    (hit : row.value = some value) : Good ((site c sp).home row.valueUnit) value := by
  obtain ⟨_,i,mem,src⟩ := assignmentItem ph found hit
  apply child.expr (d := checkDepth)
  intro live
  have same : row.valueUnit = c.unit := live.1
  rw [same] at mem src
  have room := charge.other inj mem (by cases src <;> simp [functions])
  exact (src.roomAt room).none ByRole.growsVisit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
