import Pipeline.Surface.Tr.ThreeData.Bodies

namespace Pipeline.Surface.Tr.ThreeData
open _root_.Surface TypedTLA
open Fragment.Witness (ident path ref ty receiver)

open Fragment.Preservation.Extension

open Fragment.Whole2
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Effective settings after expansion. The direct models have no spec. -/
def Protocol.entries : Protocol → List _root_.Surface.ModelEntry
  | .alternating =>
    .atoms (ident "Data" 1454) [ident "d1" 1462,ident "d2" 1466] ⟨1449,1470⟩ :: AB.main.entries
  | .wire => Wire.source.model.entries
  | .channel => Channel.source.model.entries

def Protocol.firstPos : Protocol → Nat
  | .alternating => 1309
  | .wire => 952
  | .channel => 1068

def Protocol.lastPos : Protocol → Nat
  | .alternating => 1333
  | .wire => 976
  | .channel => 1092

variable {p : Protocol} {st : Check.St}

theorem Tables.expanded (h : Tables p st) : entriesIn st = .ok (p.entries,0) := by
  rw [entriesIn,h.entries]
  cases p
  · obtain ⟨_,hit⟩ := h.lookup rfl
    simp only [Protocol.source,AB.source,List.forIn_cons,List.forIn_nil,Bind.bind,Except.bind,
      hit,pure,Except.pure]
    rfl
  · rfl
  · rfl

theorem Tables.reads (h : Tables p st) : Readings st (settingIn p.entries) 0 := by
  refine ⟨⟨_,h.expanded,fun _ => rfl⟩,fun _ => ?_⟩
  rw [stateless,h.entries]
  cases p <;> rfl

theorem Tables.layout (h : Tables p st) : stateOf st = .ok (.def_ p.id,p.state) := by
  rw [stateOf,h.state]
  have data := h.data
  have record := h.record
  cases p
  all_goals
    try obtain ⟨slot,_⟩ := h.outer rfl
    simp only [Protocol.atoms,Protocol.fields,Protocol.owner] at data record
    simp only [Protocol.id,Front.layDepth,Front.lay,Front.layAll,h.clear, *,
      List.contains_nil,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,bind,Option.bind,pure]
    rfl

theorem Tables.paths (h : Tables p st) :
    st.resAt.get? (0,p.firstPos,p.firstPos+11) = some (.fn "State::init") ∧
    st.resAt.get? (0,p.lastPos,p.lastPos+11) = some (.fn "State::next") := by
  have r := h.refs
  cases p <;> simp only [Protocol.resSites,Hits] at r <;>
    simp only [Protocol.firstPos,Protocol.lastPos,Nat.reduceAdd] <;> grind

theorem firstRef (p : Protocol) :
    settingIn p.entries "init" = some (qualified "init" p.firstPos (p.firstPos+11)) := by
  cases p <;> rfl

theorem lastRef (p : Protocol) :
    settingIn p.entries "next" = some (qualified "next" p.lastPos (p.lastPos+11)) := by
  cases p <;> rfl

theorem Tables.behavior (h : Tables p st) :
    behaviorOf st = .ok ⟨0,"State",(p.source.start,0,"State::init"),(p.source.step,0,"State::next")⟩ := by
  simp only [behaviorOf,h.expanded,Bind.bind,Except.bind,firstRef,lastRef,qualified,refPath,
    pure,Except.pure,h.paths.1,h.first,h.paths.2,h.later,h.effects]
  rfl

abbrev FairList (p : Protocol) := List (TFair .empty (Pipeline.Model.selfTy p.state) p.state)

def checks (v : Pred p.state) (fs : FairList p) : Checks p.state :=
  { assumes := [], typeOk := some v, invs := [], fair := fs, constraints := [],
    stepConstraints := [], stepProps := [], terminal := none, deadlock := true }

theorem Tables.built (h : Tables p st) (v : Pred p.state)
    (gen : typeOkOf st (.def_ p.id) p.state 0 = .ok (some v)) :
    ∃ fs : FairList p, Built st (settingIn p.entries) 0 0 (.def_ p.id) (checks v fs) ∧
      fs.map (fun f => (⟨f.strong,f.act.a⟩ : Pipeline.Fair)) = p.target.fairness := by
  cases p
  · obtain ⟨fs,success,eq⟩ := h.fair
    refine ⟨fs,⟨rfl,gen,rfl,success,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
    have congr := congrArg (List.map fun x => (⟨x.1,x.2⟩ : Pipeline.Fair)) eq
    rw [List.map_map] at congr
    exact congr
  all_goals exact ⟨[],⟨rfl,gen,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem Tables.model (h : Tables p st) (v : Pred p.state) (fs : FairList p)
    (built : Built st (settingIn p.entries) 0 0 (.def_ p.id) (checks v fs))
    (inv : v.e = p.invariant)
    (fair : fs.map (fun f => (⟨f.strong,f.act.a⟩ : Pipeline.Fair)) = p.target.fairness) :
    ∃ ok, trModel st = .ok ⟨p.target,p.state,ok⟩ := by
  have i : Points st (settingIn p.entries) 0 "init" (p.source.start,0,"State::init") :=
    ⟨_,_,firstRef p,h.paths.1,h.first⟩
  have n : Points st (settingIn p.entries) 0 "next" (p.source.step,0,"State::next") :=
    ⟨_,_,lastRef p,h.paths.2,h.later⟩
  obtain ⟨a,start,ea⟩ := h.init
  obtain ⟨b,step,eb⟩ := h.step
  obtain ⟨⟨m,s,ok⟩,tr,ty,target⟩ := assemble h.reads h.effects i n h.layout built start step
  have eq : (checks v fs).model a b = p.target := by
    simp only [checks,Checks.model,ea,eb,fair,Option.toList_some,List.append_nil,List.map_cons,
      List.map_nil,inv]
    rfl
  rw [eq] at target
  change m = p.target at target
  change s = p.state at ty
  subst s m
  exact ⟨ok,tr⟩

theorem Tables.full (h : Tables p st) : ∃ t, trFull st = .ok t ∧ Kept p t := by
  obtain ⟨v,gen,inv⟩ := h.generated
  obtain ⟨fs,built,fair⟩ := h.built v gen
  obtain ⟨ok,tr⟩ := h.model v fs built inv fair
  have active : stateless st = false := h.reads.active (by rw [firstRef]; simp)
  have ignored : ignoredOf st true [] = [] := by
    rw [ignoredOf,entriesOf,h.expanded]
    cases p <;> rfl
  have success := built.fair
  refine ⟨_,?_,ok,v,inv,rfl⟩
  simp only [trFull,tr,Bind.bind,Except.bind,active,Bool.false_eq_true,↓reduceIte,
    h.behavior,h.layout,gen,propsOf,trRankings,h.reads.setting]
  cases p
  · change trFair _ _ _ _ fairness = .ok fs at success
    simp only [show settingIn Protocol.alternating.entries "fairness" = some fairness from rfl,
      success,Except.toOption,Option.isSome]
    erw [ignored]
    rfl
  all_goals erw [ignored]; rfl

def Protocol.job (p : Protocol) : Job Protocol :=
  ⟨p.source.graph,p.source.model.name.text,p⟩

def Covered (j : Job Protocol) : Prop :=
  j = j.source.job ∧ ∃ st, Check.checkModel j.graph j.name true = .ok st ∧ Tables j.source st

def Retains (p : Protocol) (_ : Check.St) (t : TFull) := Kept p t

/-- One theorem for all three recordings. No premise about translation,
fairness success, the fuel budget, or verification of any property. -/
theorem complete : Job.Sound Covered Retains := by
  rintro ⟨g,name,p⟩ ⟨sel,st,run,h⟩
  change Job.mk g name p = p.job at sel
  unfold Protocol.job at sel
  cases sel
  obtain ⟨t,full,kept⟩ := h.full
  have front : Front.run p.source.graph p.source.model.name.text = .ok st := by
    rw [Front.run,run]; rfl
  have accepted := accept_iff.mpr ⟨_,st,by rfl,front,full,by
    simp only [disciplineOf,boundOf,h.effects]; rfl⟩
  exact ⟨t,st,front,full,accepted,accept_typed accepted,kept⟩

def trio := [Protocol.alternating.job,Protocol.wire.job,Protocol.channel.job]

theorem batch (a : Covered Protocol.alternating.job) (b : Covered Protocol.wire.job)
    (c : Covered Protocol.channel.job) :
    ∃ ts, trio.mapM Job.run = .ok ts ∧ Job.Paired (Job.Exact Retains) trio ts := by
  apply Job.batch complete
  intro j mem
  simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> assumption

end Pipeline.Surface.Tr.ThreeData
