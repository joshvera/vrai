import Pipeline.Surface.Tr.Whole.Records.AssumptionReads

/-! Ordered closed roots. A body rule is independent of the containing
frame. Its read list is indexed by the source walk, including nested reads. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface TypedTLA
open Constants (Site Slot receiverCx)
open Assumptions (Occurrence Request)

abbrev ClosedGrammar :=
  List Atoms.Binding → List Constants.Binding → Check.St → Occurrence → List Site → Prop

structure ClosedSound (A : ClosedGrammar) : Prop where
  block : ∀ {ds cs st r xs}, A ds cs st r xs → NamedLt.Plain st →
    Atoms.Tables st ds → (∀ b ∈ cs, Slot st b) →
    ConstantReads st cs xs ∧ ∃ t : ClosedTest,
      (let .mk ss tail _ := r.decl.body
       trBlockAt 1000 .empty (fun _ => none) (r.cx st) .bool ss tail) = .ok t

/-- The grammar proves the translation and verifies the reads, but cannot
choose their number, order, binding, context or fuel. -/
def Assumptions.CheckedBlock (A : ClosedGrammar) : ClosedGrammar := fun ds cs st r xs =>
  Assumptions.sourceSites cs st r = some xs ∧ A ds cs st r xs

def ValueCoverageA (A : ClosedGrammar) (p : Input) (ds : List Atoms.Binding)
    (cs : List Constants.Binding) (a : Request) (uses : List Site) :=
  ∃ (defs : Constants.Binding → List Site) (first later : List Site)
    (closed : Occurrence → List Site) (tests : Whole2.Ref → List Site),
    (∀ b ∈ cs, Constants.Bound p ds cs b (defs b)) ∧
    Constants.Action ds cs (p.init.cx p.st) p.init first ∧
    Constants.Action ds cs (receiverCx p p.next) p.next later ∧
    (∀ r ∈ a.roots, Assumptions.CheckedBlock A ds cs p.st r (closed r)) ∧
    (∀ r ∈ p.predicates, Constants.Predicate ds cs (receiverCx p r) r.decl.body (tests r)) ∧
    uses = cs.flatMap defs ++ first ++ later ++ a.roots.flatMap closed ++ p.predicates.flatMap tests

/-- Every occurrence's source walk appears contiguously in the complete
read list. The equation in ValueCoverageA also fixes their relative order. -/
theorem ValueCoverageA.segment {A p ds cs a uses r}
    (v : ValueCoverageA A p ds cs a uses) (mem : r ∈ a.roots) :
    ∃ xs, Assumptions.sourceSites cs p.st r = some xs ∧ A ds cs p.st r xs ∧
      ∃ pre post, uses = pre ++ xs ++ post := by
  obtain ⟨defs,i,n,closed,tests,_,_,_,cov,_,rfl⟩ := v
  obtain ⟨src,rule⟩ := cov r mem
  obtain ⟨l,u,parts⟩ := List.append_of_mem mem
  refine ⟨_,src,rule,cs.flatMap defs ++ i ++ n ++ l.flatMap closed,
    u.flatMap closed ++ p.predicates.flatMap tests,?_⟩
  rw [parts]
  simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc]

namespace Assumptions

inductive AlignedA (st : Check.St) : List Occurrence → List ClosedTest → Prop where
  | nil : AlignedA st [] []
  | cons {r : Occurrence} {t rs ts}
      (lookup : refFn st r.expr = .ok (r.decl,0,r.key))
      (term : assumption st r.expr = .ok t)
      (tail : AlignedA st rs ts) : AlignedA st (r::rs) (t::ts)

variable {ds : List Atoms.Binding} {cs : List Constants.Binding} {st : Check.St}
  {A : ClosedGrammar} {rs : List Occurrence} {file : SourceFile} {ts : List ClosedTest}

theorem Installed.lookup {r} (h : Installed file st r) :
    refFn st r.expr = .ok (r.decl,0,r.key) := by
  simp only [refFn,Occurrence.expr,refPath,Bind.bind,Except.bind,pure,Except.pure,
    pathKey,h.site,h.table]

theorem ordered (rules : ClosedSound A) (plain : NamedLt.Plain st)
    (tables : Atoms.Tables st ds) (slots : ∀ b ∈ cs, Slot st b)
    (installed : ∀ r ∈ rs, Installed file st r) {sites : Occurrence → List Site}
    (covered : ∀ r ∈ rs, CheckedBlock A ds cs st r (sites r)) :
    ConstantReads st cs (rs.flatMap sites) ∧ ∃ ts, AlignedA st rs ts ∧
      (rs.map Occurrence.expr).mapM (assumption st) = .ok ts := by
  induction rs with
  | nil => exact ⟨by simp [ConstantReads],[],.nil,rfl⟩
  | cons r rs ih =>
    obtain ⟨reads,ts,pairs,eq⟩ := ih (fun x hx => installed x (.tail _ hx))
      (fun x hx => covered x (.tail _ hx))
    obtain ⟨uses,t,body⟩ := rules.block (covered r (.head _)).2 plain tables slots
    have h := installed r (.head _)
    have term : assumption st r.expr = .ok t := by
      rw [assumption,h.lookup]
      simp only [Bind.bind,Except.bind,h.free,h.args,Option.isSome_none,List.isEmpty_nil,
        Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte]
      exact body
    refine ⟨Constants.append uses reads,t::ts,.cons h.lookup term pairs,?_⟩
    rw [List.map_cons,List.mapM_cons,term,eq]; rfl

variable {g : Graph} {m : String} {p : Input} {a : Request} {uses : List Site}

def RetainsA (p : Input) (a : Request) (ts : List ClosedTest) (t : TFull) :=
  Signatures p ∧ AlignedA p.st a.roots ts ∧ RetainsWith ts p t

theorem empty {t} (sig : Signatures p) :
    RetainsA p .absent [] t ↔ Retains p t :=
  ⟨fun h => h.2.2, fun h => ⟨sig,.nil,h⟩⟩

theorem collect (rules : ClosedSound A) (v : Valid (FromAssumptions ds cs a) g m p)
    (coverage : ValueCoverageA A p ds cs a uses) :
    ConstantReads p.st cs uses ∧ ∃ ts, AlignedA p.st a.roots ts ∧
      (Preservation.Extension.refs (settingIn (entries p a)) "assumptions").mapM
        (assumption p.st) = .ok ts := by
  obtain ⟨defs,first,later,closed,tests,values,⟨_,_,_,i⟩,⟨_,_,_,n⟩,assms,preds,rfl⟩ := coverage
  have f := v.frameEvidence
  obtain ⟨file,_,_,_,_,_,_,_,_,_,_,installed⟩ := f.source
  obtain ⟨reads,terms⟩ := ordered rules v.plain f.tables f.slots installed assms
  rw [requested]
  refine ⟨?_,terms⟩
  have scope (r : Whole2.Ref) : (receiverCx p r).st = p.st := by
    unfold receiverCx Cx.bindState
    split <;> rfl
  have atSite (r : Whole2.Ref) : NamedLt.Plain (receiverCx p r).st ∧
      Atoms.Tables (receiverCx p r).st ds ∧ ∀ b ∈ cs, Slot (receiverCx p r).st b := by
    rw [scope]; exact ⟨v.plain,f.tables,f.slots⟩
  refine Constants.append (Constants.append (Constants.append (Constants.append ?_
    (i.reads v.plain f.tables f.slots)) ?_) reads) ?_
  · intro s mem
    obtain ⟨b,hb,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,_,_,src⟩ := values b hb
    exact (src.sound v.plain f.tables f.slots).2 s hit
  · obtain ⟨x,y,z⟩ := atSite p.next
    simpa only [scope] using n.reads x y z
  · intro s mem
    obtain ⟨r,hr,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨x,y,z⟩ := atSite r
    simpa only [scope] using (preds r hr).reads x y z s hit

end Assumptions

open Assumptions (RetainsA)

theorem assumptionsComplete {G A ds cs a g m p uses}
    (rules : Sound G) (closed : ClosedSound A)
    (v : Valid (FromAssumptions ds cs a) g m p) (signatures : Signatures p)
    (h : Covered G p) (reads : ValueCoverageA A p ds cs a uses) :
    ∃ t ts, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
      t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧
      RetainsA p a ts t ∧ t.model.M.assumes = ts.map (·.e) ∧
      AtomDomains p.st ds ∧ ConstantReads p.st cs uses := by
  have f := v.frameEvidence
  obtain ⟨usesOK,ts,pairs,terms⟩ := Assumptions.collect closed v reads
  obtain ⟨t,front,tr,ok,ty,typed,kept⟩ :=
    completeWithAssumptions rules v h (Assumptions.readings f)
      (Assumptions.otherwise p a) terms (Assumptions.ignored f)
  refine ⟨t,ts,front,tr,ok,ty,typed,⟨signatures,pairs,kept⟩,?_,
    ⟨f.tables,fun _ mem => f.tables.meaning v.plain mem⟩,usesOK⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := kept
  rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records
