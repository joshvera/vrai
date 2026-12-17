import Pipeline.Surface.Tr.Whole.Records.TemporalRequests

/-! F0019 / #248. Retention at the original checked state. This statement
ends at typed translation. It makes no assumption about fair extensions,
reachable triggers or the truth of any temporal formula. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface TypedTLA
open Whole2 (Ref)
open Preservation.Extension (Initial Step Pred Edge Checks Built Points assemble refs)
open Temporal

namespace Temporal
variable {g : _root_.Surface.Graph} {p : Input} {m : String} {ds : List Atoms.Binding}
  {r : Requests} {rules : RequestGrammar}

theorem expansion (u : RequestSound rules) (v : Valid (FromTemporal ds r) g m p)
    (k : RequestCovered rules g p r) : ∃ fs, FairExpansion g p r.fair fs := by
  cases eq : r.fair with
  | none => exact ⟨[],.absent⟩
  | some f =>
    have go (es : List SExpr) (sub : ∀ e ∈ es, e ∈ f.clauses) :
        ∃ groups, Intervals g p es groups := by
      induction es with
      | nil => exact ⟨[],.nil⟩
      | cons e es ih =>
        obtain ⟨ok,h⟩ := k.fairness f eq e (sub e (.head _))
        obtain ⟨fs,one⟩ := u.fair v ok h
        obtain ⟨gs,more⟩ := ih (fun x hx => sub x (.tail _ hx))
        exact ⟨fs::gs,.cons one more⟩
    obtain ⟨gs,h⟩ := go _ (fun _ hi => hi)
    exact ⟨gs.flatten,.present h⟩

inductive Goals (g : _root_.Surface.Graph) (p : Input) :
    List Ref → List (Goal p.S) → Prop where
  | nil : Goals g p [] []
  | cons {x t xs ts} (one : Property g p x t) (more : Goals g p xs ts) :
      Goals g p (x::xs) ((x.decl.name.text,t)::ts)

theorem goals (u : RequestSound rules) (v : Valid (FromTemporal ds r) g m p)
    (k : RequestCovered rules g p r) : ∃ ts, Goals g p (items r.props) ts := by
  have all := k.props
  generalize items r.props = xs at *
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    obtain ⟨site,ok,h⟩ := all x (.head _)
    obtain ⟨t,one⟩ := u.goal v site ok h
    obtain ⟨ts,more⟩ := ih (fun y hy => all y (.tail _ hy))
    exact ⟨_,.cons one more⟩

private def collect (p : Input) (acc : List (Goal p.S) × List (String × String)) (e : SExpr) :=
  match acc with
  | (ok,errs) => match trProp p.st p.S e with
    | .ok t => (ok ++ [t],errs)
    | .error err => (ok,errs ++ [(pathLast e,err)])

private theorem appendGoals {xs ts} (h : Goals g p xs ts) (acc errs) :
    (xs.map expr).foldl (collect p) (acc,errs) = (acc ++ ts,errs) := by
  induction h generalizing acc with
  | nil => simp
  | cons one _ ih =>
    rw [List.map_cons,List.foldl_cons]
    simp only [collect,one.translate]
    rw [ih,List.append_assoc,List.singleton_append]

theorem Goals.all {ts} (v : FromTemporal ds r g m p) (h : Goals g p (items r.props) ts) :
    propsOf p.st p.S = (ts,[]) := by
  have keys := Requests.properties p r
  unfold refs at keys
  rw [propsOf,(Requests.readings v).setting,keys]
  have result := appendGoals h [] []
  rw [List.nil_append] at result
  refine Eq.trans ?_ result
  congr 1
  funext ⟨a,b⟩ e
  cases eq : trProp p.st p.S e <;> simp only [collect,eq]

inductive Edges (g : _root_.Surface.Graph) (p : Input) :
    List Ref → List (Edge p.S) → Prop where
  | nil : Edges g p [] []
  | cons {x t xs ts} (site : Site g p.st x .step true)
      (body : stepPredFn p.st p.S Closed x.resolved = .ok t)
      (more : Edges g p xs ts) : Edges g p (x::xs) (t::ts)

theorem edges (u : RequestSound rules) (v : Valid (FromTemporal ds r) g m p)
    (k : RequestCovered rules g p r) :
    ∃ ts, Edges g p (items r.steps) ts ∧
      ((items r.steps).map expr).mapM (stepPred p.st p.S) = .ok ts ∧
      ((items r.steps).map expr).mapM (refName p.st) = .ok (names (items r.steps)) := by
  have all := k.steps
  generalize items r.steps = xs at *
  induction xs with
  | nil => exact ⟨[],.nil,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨site,ok,h⟩ := all x (.head _)
    obtain ⟨t,body⟩ := u.step v site ok h
    obtain ⟨ts,more,terms,labels⟩ := ih (fun y hy => all y (.tail _ hy))
    have pred : stepPred p.st p.S (expr x) = .ok t := by
      rw [stepPred,stepPredIn,site.resolve]; exact body
    have label : refName p.st (expr x) = .ok x.decl.name.text := by
      rw [refName,site.resolve]; rfl
    refine ⟨t::ts,.cons site body more,?_,?_⟩
    · rw [List.map_cons,List.mapM_cons,pred,terms]; rfl
    · rw [List.map_cons,List.mapM_cons,label,labels]; rfl

def extended (p : Input) (gen : Option (Pred p.S)) (cs invs : List (Pred p.S))
    (fs : FairGroup p) (es : List (Edge p.S)) : Checks p.S :=
  { checks p gen cs invs with fair := fs, stepProps := es }

theorem built {gen cs invs fs es}
    (layout : LayoutResult p gen)
    (allow : ((items p.constraints).map expr).mapM (statePred p.st p.S) = .ok cs)
    (safe : ((items p.invariants).map expr).mapM (statePred p.st p.S) = .ok invs)
    (fair : FairExpansion g p r.fair fs)
    (step : ((items r.steps).map expr).mapM (stepPred p.st p.S) = .ok es) :
    Built p.st (Requests.read p r) p.unit p.init.unit (.def_ p.id) (extended p gen cs invs fs es) := by
  obtain ⟨_,_,hc,hi,hd⟩ := Requests.settings p r
  constructor
  case typeOk => exact layout.2
  case invs => rw [hi]; exact safe
  case constraints => rw [hc]; exact allow
  case deadlock => exact hd
  case fair => rw [Requests.fairness]; exact fair.translate
  case stepProps => rw [Requests.edges]; exact step
  all_goals
    simp only [refs,Requests.absent p r "assumptions" (by decide) (by decide),
      Requests.absent p r "step_constraints" (by decide) (by decide),
      Requests.absent p r "terminal" (by decide) (by decide)] <;> rfl

/-- The two auxiliary projections select only direct source shapes. They
never replace the full property list or add fairness on behalf of a goal. -/
def weakNext (p : Input) (r : Requests) :=
  match r.fair.map FairList.expr with
  | some (.mk (.seq [a]) _) => match callArgs "weakly_fair" a with
    | some [.mk (.path path) _] =>
      match p.st.resAt.get? (p.unit,path.span.lo,path.span.hi) with
      | some (.fn key) => key == p.next.key
      | _ => false
    | _ => false
  | _ => false

def stability (p : Input) (r : Requests) : List (String × Pred p.S) :=
  if ((items p.constraints).map expr).isEmpty && ((items r.steps).map expr).isEmpty then
    if !weakNext p r then [] else ((items r.props).map expr).filterMap fun ref => do
      let body ← propBody p.st ref
      let [e] ← callArgs "eventually" body | none
      let [q] ← callArgs "always" e | none
      let φ ← (statePred p.st p.S q).toOption
      return ((← (refName p.st ref).toOption),φ)
  else []

def leads (p : Input) (r : Requests) : List (String × Pred p.S × Pred p.S) :=
  ((items r.props).map expr).filterMap fun ref => do
    let body ← propBody p.st ref
    let [a,b] ← callArgs "leads_to" body | none
    let φ ← (statePred p.st p.S a).toOption
    let ψ ← (statePred p.st p.S b).toOption
    return ((← (refName p.st ref).toOption),φ,ψ)

def output (p : Input) (r : Requests) (gen : Option (Pred p.S)) (cs invs : List (Pred p.S))
    (a : Preservation.Extension.Initial p.S) (b : Step p.S)
    (fs : FairGroup p) (ts : List (Goal p.S)) (es : List (Edge p.S))
    (ok : ((extended p gen cs invs fs es).model a b).Typed p.S) : TFull :=
  { model := ⟨(extended p gen cs invs fs es).model a b,p.S,ok⟩, state := p.init.owner.text,
    invNames := (gen.map fun _ => typesName).toList ++ names (items p.invariants),
    constraintNames := names (items p.constraints), inductiveInv := some gen.toList,
    stabs := stability p r, props := ts, propErrs := [], ignored := [], leads := leads p r,
    stepConstraintNames := [], stepPropNames := names (items r.steps), terminalName := none,
    rankings := .ok [] }

set_option maxHeartbeats 1000000 in
theorem full (v : Valid (FromTemporal ds r) g m p)
    {gen cs invs a b fs ts es} (layout : LayoutResult p gen) (first : First p a) (later : Later p b)
    (complete : Built p.st (Requests.read p r) p.unit p.init.unit (.def_ p.id)
      (extended p gen cs invs fs es))
    (allow : ((items p.constraints).map expr).mapM (refName p.st) = .ok (names (items p.constraints)))
    (safe : ((items p.invariants).map expr).mapM (refName p.st) = .ok (names (items p.invariants)))
    (step : ((items r.steps).map expr).mapM (refName p.st) = .ok (names (items r.steps)))
    (props : Goals g p (items r.props) ts) :
    ∃ ok, trFull p.st = .ok (output p r gen cs invs a b fs ts es ok) := by
  have read := Requests.readings v.frameEvidence
  obtain ⟨entries,ex,keys⟩ := read.expanded
  obtain ⟨i,n,hc,hi,_⟩ := Requests.settings p r
  have active := read.active (by rw [i]; simp)
  have init : Points p.st (Requests.read p r) p.unit "init" p.init.resolved :=
    ⟨p.init.path,p.init.valueSpan,i,v.init.site,v.init.table⟩
  have next : Points p.st (Requests.read p r) p.unit "next" p.next.resolved :=
    ⟨p.next.path,p.next.valueSpan,n,v.next.site,v.next.table⟩
  obtain ⟨⟨model,s,ok⟩,tr,ty,target⟩ :=
    assemble read v.plain.effects init next layout.1 complete first later
  change s = p.S at ty
  change model = _ at target
  subst s model
  have behavior : behaviorOf p.st = .ok ⟨p.unit,p.init.owner.text,p.init.resolved,p.next.resolved⟩ := by
    simp only [behaviorOf,ex,keys,Bind.bind,Except.bind,i,n,expr,refPath,pure,Except.pure,Ref.path,
      v.init.site,v.init.table,v.next.site,v.next.table,v.plain.effects]
    rfl
  have hp := Requests.properties p r
  have he := Requests.edges p r
  unfold refs at hc hi hp he
  have good := complete.fair
  rw [Requests.fairness] at good
  have ignored := Requests.ignored v.frameEvidence
  refine ⟨ok,?_⟩
  simp only [trFull,tr,Bind.bind,Except.bind,active,Bool.false_eq_true,↓reduceIte,behavior,
    layout.1,show p.init.resolved.2.1 = p.init.unit from rfl,layout.2,props.all v.frameEvidence,
    trRankings,read.setting,Requests.absent p r "step_constraints" (by decide) (by decide),
    Requests.absent p r "terminal" (by decide) (by decide),Requests.fairness,
    Requests.absent p r "inductive" (by decide) (by decide),
    Requests.absent p r "rankings" (by decide) (by decide),hc,hi,hp,he,allow,safe,step]
  unfold output stability weakNext
  cases eq : r.fair.map FairList.expr <;> simp only [eq] at good <;>
    simp only [good,Except.toOption,Option.isSome_some,ignored,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,Option.map_none,Option.getD_none,Option.isNone_none,List.isEmpty_nil,Bool.and_true] <;>
    cases gen <;> rfl

end Temporal

def RetainsTemporal (g : _root_.Surface.Graph) (p : Input) (r : Requests) (t : TFull) : Prop :=
  ∃ gen cs invs a b fs ts es ok, LayoutResult p gen ∧ First p a ∧ Later p b ∧
    Aligned p.st p.S (items p.constraints) cs ∧ Aligned p.st p.S (items p.invariants) invs ∧
    FairExpansion g p r.fair fs ∧ Goals g p (items r.props) ts ∧ Edges g p (items r.steps) es ∧
    t = output p r gen cs invs a b fs ts es ok

theorem temporalComplete {g m p ds r bodies requests}
    (b : Sound bodies) (u : RequestSound requests)
    (v : Valid (FromTemporal ds r) g m p)
    (h : Covered bodies p) (k : RequestCovered requests g p r) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
      t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ AtomDomains p.st ds ∧
      RetainsTemporal g p r t ∧ t.propErrs = [] ∧ t.ignored = [] := by
  obtain ⟨gen,layout⟩ := b.layout h.layout
  obtain ⟨a,first⟩ := b.initial h.initial
  obtain ⟨next,later⟩ := b.next h.next
  obtain ⟨cs,ac,hc,nc⟩ := aligned (rs := items p.constraints) (S := p.S)
    (fun x hx => v.installed x (List.mem_append_left _ hx))
    (fun x hx => b.test (h.tests x (List.mem_append_left _ hx)))
  obtain ⟨invs,ai,hi,ni⟩ := aligned (rs := items p.invariants) (S := p.S)
    (fun x hx => v.installed x (List.mem_append_right _ hx))
    (fun x hx => b.test (h.tests x (List.mem_append_right _ hx)))
  obtain ⟨fs,fair⟩ := expansion u v k
  obtain ⟨ts,props⟩ := goals u v k
  obtain ⟨es,steps,he,ne⟩ := Temporal.edges u v k
  obtain ⟨ok,hit⟩ := Temporal.full v layout first later
    (Temporal.built layout hc hi fair he) nc ni ne props
  obtain ⟨file,head⟩ := v.entry
  have front : Front.run g m = .ok p.st := by rw [Front.run,v.checked]; rfl
  have accepted := accept_iff.mpr ⟨file,p.st,head,front,hit,by
    simp only [disciplineOf,boundOf,v.plain.effects]; rfl⟩
  have tables := v.frameEvidence.tables
  exact ⟨_,front,hit,accepted,rfl,ok,⟨tables,fun _ mem => tables.meaning v.plain mem⟩,
    ⟨gen,cs,invs,a,next,fs,ts,es,ok,layout,first,later,ac,ai,fair,props,steps,rfl⟩,rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records
