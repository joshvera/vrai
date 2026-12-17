import Pipeline.Surface.Tr.Whole.Records.JointTrace
import Pipeline.Surface.Tr.Whole.Records.AssumptionModel
import Pipeline.Surface.Tr.Whole.Records.TemporalRequests

/-! F0019 / #449. Project one mixed recording to local rules. The
open-environment obligation is deliberately a hypothesis of the temporal
corollary only. No isolated FromConstants/FromAssumptions/FromTemporal
frame or translated model is a premise. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
open _root_.Surface
open Preservation.Extension (refs)

def modelReads (group : String) (xs : List Use) := xs.filter fun x =>
  x.pos.group == group && match x.payload with
    | .constant _ (some _) _ => true
    | _ => false

/-- Match occurrences, never sets of names. Site.fuel is the destination
fuel after tr and trPath have each consumed one unit. -/
inductive Corresponds : List Use → List Constants.Site → Prop where
  | nil : Corresponds [] []
  | cons {x : Use} {s : Constants.Site} {xs ss n}
      (binding : x.payload = .constant s.binding.key (some s.binding.pos) n)
      (loc : x.span = s.sp) (unit : x.unit = s.cx.unit)
      (caller : x.caller = s.cx.key)
      (key : x.lookupKey = some (effective s.cx.st (some s.cx.key) s.cx.unit s.sp))
      (fuel : x.fuel = s.fuel + 2)
      (rest : Corresponds xs ss) : Corresponds (x::xs) (s::ss)

theorem Corresponds.length {xs ss} (h : Corresponds xs ss) : xs.length = ss.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ ih => simp only [List.length_cons,ih]

structure LocalRoots (g : Graph) (m : String) (p : Input) (j : Inventory)
    (uses : List Use) : Prop where
  checked : Check.checkModel g m true = .ok p.st
  base : Projects p j
  trace : TraceCovered g p.st j uses
  plain : NamedLt.Plain p.st
  tables : Atoms.Tables p.st j.ds
  slots : ∀ b ∈ j.cs, Constants.Slot p.st b
  recorded : Assumptions.Recorded g m p.st j.assumptions
  installed : ∃ f, g.files.head? = some f ∧
    ∀ r ∈ j.assumptions.roots, Assumptions.Installed f p.st r

variable {g : Graph} {m : String} {p : Input} {j : Inventory}
  {xs : List Use}

theorem LocalRoots.bindings (h : LocalRoots g m p j xs)
    (sites : Constants.Binding → List Constants.Site)
    (values : ∀ b ∈ j.cs, Constants.Bound p j.ds j.cs b (sites b))
    (matchReads : Corresponds (modelReads "binding" xs) (j.cs.flatMap sites)) :
    ConstantReads p.st j.cs (j.cs.flatMap sites) ∧
    (modelReads "binding" xs).length = (j.cs.flatMap sites).length := by
  refine ⟨?_,matchReads.length⟩
  intro s mem
  obtain ⟨b,hb,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,_,src⟩ := values b hb
  exact (src.sound h.plain h.tables h.slots).2 s hit

theorem LocalRoots.closed {A : ClosedGrammar} (rules : ClosedSound A)
    (h : LocalRoots g m p j xs)
    (sites : Assumptions.Occurrence → List Constants.Site)
    (covered : ∀ r ∈ j.assumptions.roots,
      Assumptions.CheckedBlock A j.ds j.cs p.st r (sites r))
    (matchReads : Corresponds (modelReads "assumptions" xs)
      (j.assumptions.roots.flatMap sites)) :
    ConstantReads p.st j.cs (j.assumptions.roots.flatMap sites) ∧
    (modelReads "assumptions" xs).length = (j.assumptions.roots.flatMap sites).length ∧
    ∃ ts, Assumptions.AlignedA p.st j.assumptions.roots ts ∧
      (refs j.read "assumptions").mapM (assumption p.st) = .ok ts := by
  obtain ⟨_,_,installed⟩ := h.installed
  obtain ⟨reads,terms⟩ :=
    Assumptions.ordered rules h.plain h.tables h.slots installed covered
  rw [h.base.split.assumptionItems]
  exact ⟨reads,matchReads.length,terms⟩

/-- The instance of the open-Γ theorem needed at a fair clause. This
also quantifies over inner clauses under a fresh binder, including when
the binder expands to zero target actions. -/
abbrev OpenClause := Graph → (p : Input) → Nat → TypedTLA.TyEnv → Cx → SExpr → Prop

def OpenBodySound (rule : OpenClause) : Prop :=
  ∀ {g p n Γ cx e}, rule g p n Γ cx e → ∃ fs, Temporal.Clause g p n Γ cx e fs

theorem LocalRoots.fairness {rule : OpenClause} (body : OpenBodySound rule)
    (h : LocalRoots g m p j xs)
    (clauses : ∀ f, j.fair = some f → ∀ e ∈ f.clauses,
      rule g p 999 (Model.selfTy p.S) (Temporal.fairCx p) e) :
    j.read "fairness" = j.fair.map FairList.expr ∧
    ∃ fs, Temporal.FairExpansion g p j.fair fs := by
  refine ⟨h.base.split.fairValue,?_⟩
  cases eq : j.fair with
  | none => exact ⟨[],.absent⟩
  | some f =>
    have go (es : List SExpr) (sub : ∀ e ∈ es, e ∈ f.clauses) :
        ∃ groups, Temporal.Intervals g p es groups := by
      induction es with
      | nil => exact ⟨[],.nil⟩
      | cons e es ih =>
        obtain ⟨fs,one⟩ := body (clauses f eq e (sub e (.head _)))
        obtain ⟨gs,more⟩ := ih (fun x hx => sub x (.tail _ hx))
        exact ⟨fs::gs,.cons one more⟩
    obtain ⟨gs,all⟩ := go _ (fun _ hi => hi)
    exact ⟨gs.flatten,.present all⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.Joint
