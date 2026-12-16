import Pipeline.Surface.Tr.Whole.Records.AssumptionModel
import Pipeline.Witness

/-! The observation uses the original file and model entries. Unsupported
source syntax has no observation. A runtime error is an observed result. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface TypedTLA

namespace Assumptions
abbrev Observer := SourceFile → Whole2.Entries → SBlock → Option EvalRes

def sourceAt (observe : Observer) (file : SourceFile) (es : Whole2.Entries)
    (x : SExpr) : Option EvalRes := do
  let .mk (.path ⟨[id],_⟩) _ := x | none
  let [f] := functions file id.text | none
  observe file es f.body

def sourceResults (observe : Observer) (g : Graph) (m : String) : Option (List EvalRes) := do
  let some file := g.files.head? | none
  let [mo] := modelsNamed file m | none
  let xs := Preservation.Extension.refs (settingIn mo.entries) "assumptions"
  xs.mapM (sourceAt observe file mo.entries)

def outcomes (M : Pipeline.Model) := M.assumes.map (M.ev (fun _ => none))

def Verdicts (M : Pipeline.Model) (rs : List EvalRes) : Prop :=
  (SafeC M ↔ rs.all isTrue = true ∧ SafeC { M with assumes := [] }) ∧
  (∀ tree, checkGlobalC M tree =
    (rs.all isTrue && checkGlobalC { M with assumes := [] } tree)) ∧
  (∀ tr, Witness.clean M tr =
    (rs.all isTrue && Witness.clean { M with assumes := [] } tr))

theorem factor (M : Pipeline.Model) : Verdicts M (outcomes M) := by
  have same (ρ : ValEnv) (es : List TypedTLA.Expr) :
      { M with assumes := [] }.allOf ρ es = M.allOf ρ es := by
    induction es with
    | nil => rfl
    | cons e es ih => rw [Model.allOf,Model.allOf,ih]; rfl
  have states : { M with assumes := [] }.stateIn = M.stateIn := by
    funext s
    exact same _ _
  have steps : { M with assumes := [] }.inModel = M.inModel := by
    funext s s'
    simp only [Model.inModel,states,Model.stepIn,same]
  have initial : { M with assumes := [] }.InitC = M.InitC := by
    funext s
    rw [Model.InitC,states]; rfl
  have next : { M with assumes := [] }.NextC = M.NextC := by
    funext s s'
    rw [Model.NextC,steps]; rfl
  unfold Verdicts outcomes
  refine ⟨?_,fun tree => ?_,fun tr => ?_⟩
  · simp only [SafeC,Model.GlobalC,Model.Global,List.all_map,List.all_eq_true,
      Function.comp_def,isTrue_iff,List.not_mem_nil,false_implies,show (∀ _ : TypedTLA.Expr, True) ↔ True from iff_true_intro (fun _ => trivial),
      true_and,and_assoc,initial,next,Model.InitOk,Model.LocalC,Model.StepOk,states,steps]
    <;> rfl
  · dsimp only [checkGlobalC]
    simp only [states,List.all_map,Function.comp_def,List.all_nil,Bool.true_and,Bool.and_assoc]
    <;> rfl
  · simp only [Witness.clean,List.all_map,Function.comp_def,List.all_nil,Bool.true_and,Bool.and_assoc]
    <;> rfl

def Preserved (observe : Observer) (g : Graph) (m : String) (M : Pipeline.Model) :=
  ∃ rs, sourceResults observe g m = some rs ∧ rs = outcomes M ∧ Verdicts M rs

structure ClosedPreserves (A : ClosedGrammar) (observe : Observer) : Prop where
  block : ∀ {ds cs st r xs}, A ds cs st r xs → NamedLt.Plain st →
    Atoms.Tables st ds → (∀ b ∈ cs, Constants.Slot st b) →
    ConstantReads st cs xs ∧ ∃ t : ClosedTest,
      (let .mk ss tail _ := r.decl.body
       trBlockAt 1000 .empty (fun _ => none) (r.cx st) .bool ss tail) = .ok t ∧
      ∀ file, Installed file st r →
        observe file st.model.entries r.decl.body =
          some (evalM elabCfg .empty (fun _ => none) t.e)

variable {A : ClosedGrammar} {observe : Observer} {ds : List Atoms.Binding}
  {cs : List Constants.Binding} {st : Check.St} {file : SourceFile}

theorem ClosedPreserves.sound (h : ClosedPreserves A observe) : ClosedSound A := by
  constructor
  intro ds cs st r xs ha plain tables slots
  obtain ⟨uses,t,eq,_⟩ := h.block ha plain tables slots
  exact ⟨uses,t,eq⟩

theorem observations (h : ClosedPreserves A observe)
    (plain : NamedLt.Plain st) (tables : Atoms.Tables st ds)
    (slots : ∀ b ∈ cs, Constants.Slot st b) {sites : Occurrence → List Constants.Site}
    {rs ts} (pairs : AlignedA st rs ts) (installed : ∀ r ∈ rs, Installed file st r)
    (covered : ∀ r ∈ rs, CheckedBlock A ds cs st r (sites r)) :
    (rs.map Occurrence.expr).mapM (sourceAt observe file st.model.entries) =
      some (ts.map fun t => evalM elabCfg .empty (fun _ => none) t.e) := by
  induction pairs with
  | nil => rfl
  | @cons r t rs ts hit term _ ih =>
    have i := installed r (.head _)
    obtain ⟨_,u,body,ev⟩ := h.block (covered r (.head _)).2 plain tables slots
    have same : assumption st r.expr = .ok u := by
      rw [assumption,hit]
      simp only [Bind.bind,Except.bind,i.free,i.args,Option.isSome_none,List.isEmpty_nil,
        Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte]
      exact body
    have eq := Except.ok.inj (same.symm.trans term)
    subst u
    have head : sourceAt observe file st.model.entries r.expr =
        some (evalM elabCfg .empty (fun _ => none) t.e) := by
      have src := i.source
      unfold Occurrence.key at src
      simp only [sourceAt,Occurrence.expr,src]
      exact ev file i
    rw [List.map_cons,List.mapM_cons,head,ih (fun x hx => installed x (.tail _ hx))
      (fun x hx => covered x (.tail _ hx))]
    rfl

end Assumptions

open Assumptions

theorem assumptionsPreserved {G A observe ds cs a g m p uses}
    (rules : Sound G) (closed : ClosedPreserves A observe)
    (v : Valid (FromAssumptions ds cs a) g m p) (signatures : Signatures p)
    (h : Covered G p) (reads : ValueCoverageA A p ds cs a uses) :
    ∃ t ts, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
      t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧
      RetainsA p a ts t ∧ t.model.M.assumes = ts.map (·.e) ∧
      AtomDomains p.st ds ∧ ConstantReads p.st cs uses ∧ Preserved observe g m t.model.M := by
  obtain ⟨t,ts,front,tr,ok,ty,typed,keep,terms,atoms,sites⟩ :=
    assumptionsComplete rules closed.sound v signatures h reads
  refine ⟨t,ts,front,tr,ok,ty,typed,keep,terms,atoms,sites,_,?_,rfl,factor _⟩
  have f := v.frameEvidence
  obtain ⟨file,mo,head,_,named,_,_,_,es,_,_,inst⟩ := f.source
  obtain ⟨_,_,_,_,_,_,_,_,covered,_,_⟩ := reads
  have obs := observations closed v.plain f.tables f.slots keep.2.1 inst covered
  have cfg : t.model.M.cfg = elabCfg := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := keep.2.2
    rfl
  have paths := requested p a
  unfold Preservation.Extension.refs at paths
  simp only [sourceResults,head,named,← es,outcomes,terms,List.map_map,Function.comp_def,
    Model.ev,cfg,Preservation.Extension.refs,Constants.lookup (interleave f),paths]
  exact obs

end Pipeline.Surface.Tr.Fragment.Whole.Records
