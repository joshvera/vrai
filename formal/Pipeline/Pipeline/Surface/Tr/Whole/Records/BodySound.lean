import Pipeline.Surface.Tr.Whole.Records.BodyCases
import Pipeline.Surface.Tr.Whole.Records.Layout
import Pipeline.Surface.Tr.Preservation.ChoiceBridge

/-! F0019, #440. From checked request occurrences to Records.Sound.
The source grammar contains no translation results. Layout and child
rules are shared proof obligations, independent of the model being checked. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
open _root_.Surface TypedTLA
open Whole2 (Ref)
open BodyLimits (Root RequestRoots roots)
open BodyEntry (Requested)

def rootOf (r : Ref) : Root := ⟨r.key,r.decl,r.unit,r.pathSpan⟩

/-- Keep the occurrence and the declaration. A repeated function can have
different request sites. The two actions have different calling conventions. -/
structure InputFor (p : Input) (rs : RequestRoots p.st) : Prop where
  state : rs.state = .def_ p.id
  initial : rs.initial = rootOf p.init
  next : rs.next = rootOf p.next
  tests : rs.tests.map Subtype.val = p.predicates.map rootOf
  initSig : p.st.callables.get? p.init.key = some (.action [] rs.state)
  nextSig : p.st.callables.get? p.next.key = some (.action [rs.state] rs.state)

variable {p : Input} {rs : RequestRoots p.st} {r : Ref}
  {frame : Frame} {g : Graph} {m : String}

theorem InputFor.occurrence (h : InputFor p rs) {i : Nat} (pos : p.predicates[i]? = some r) :
    ∃ q, rs.tests[i]? = some q ∧ rootOf r = q.val := by
  have eq := congrArg (fun xs => xs[i]?) h.tests
  simp only [List.getElem?_map,pos,Option.map_some] at eq
  cases hit : rs.tests[i]? with
  | none => rw [hit] at eq; contradiction
  | some q => rw [hit] at eq; exact ⟨q,rfl,(Option.some.inj eq).symm⟩

theorem InputFor.tables (h : InputFor p rs) (v : Valid frame g m p) : Tables rs := by
  intro step root c req
  cases step with
  | true =>
    rcases req with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
    · rw [h.initial]; exact v.init.table
    · rw [h.next]; exact v.next.table
  | false =>
    obtain ⟨⟨i,q,hit,rfl⟩,_⟩ := req
    have mem : q.val ∈ rs.tests.map Subtype.val :=
      List.mem_map.mpr ⟨q,List.mem_of_getElem? hit,rfl⟩
    rw [h.tests] at mem
    obtain ⟨r,member,eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact (v.installed r member).table

/-- Only the empty effect list is used from the existing plain frame.
In particular the statement argument does not assume empty coercion tables. -/
structure Selected (p : Input) (rs : RequestRoots p.st) : Prop where
  checked : ∃ g m, Check.checkModel g m true = .ok p.st
  effects : p.st.effects = []
  selected : roots p.st = .ok rs
  input : InputFor p rs
  installed : Tables rs
  scan : BodyLimits.scan p.st = .ok ()

def Eligible (layout : Input → Prop) (p : Input) : Prop :=
  layout p ∧ ∃ rs, Selected p rs

def checkedBodies (layout : Input → Prop) : Grammar where
  layout := layout
  initial := Eligible layout
  next := Eligible layout
  test := fun p r => Eligible layout p ∧ r ∈ p.predicates

variable {layout : Input → Prop}

/-- A split at an already selected, laid-out input. The error alternative
retains the actual scanner diagnostic. Classifying it by an independent
limit judgment and constructing the layout remain separate obligations. -/
theorem casesOfInput (v : Valid frame g m p) (h : InputFor p rs)
    (selected : roots p.st = .ok rs) (lay : layout p) :
    Covered (checkedBodies layout) p ∨ ∃ problem, BodyLimits.scan p.st = .error problem := by
  cases scan : BodyLimits.scan p.st with
  | error d => exact .inr ⟨d,rfl⟩
  | ok u =>
    cases u
    have accepted : Eligible layout p :=
      ⟨lay,rs,⟨g,m,v.checked⟩,v.plain.effects,selected,h,h.tables v,scan⟩
    exact .inl ⟨lay,accepted,accepted,fun _ mem => ⟨accepted,mem⟩⟩

private abbrev call (st : Check.St) (r : Ref) :=
  Cx.forCall st r.unit r.key r.decl.name.text

private theorem closed (p : Input) (rs : RequestRoots p.st) :
    BodyStmt.StateBinding rs (rootOf p.init) (call p.st p.init) (fun _ => none) := by
  intro same
  change call p.st p.init = (call p.st p.init).bindState p.init.decl at same
  unfold Cx.bindState at same
  split at same
  · have locals := congrArg Cx.locals same
    contradiction
  · have self := congrArg Cx.self same
    contradiction

private theorem checkedState (h : Selected p rs) (r : Ref) :
    (call p.st r).checkedState r.decl = .ok ((call p.st r).bindState r.decl) := by
  simp [Cx.checkedState,call,Cx.forCall,h.effects]
  rfl

private theorem stateLayout (h : InputFor p rs) {gen} (result : LayoutResult p gen) :
    Front.lay p.st Front.layDepth rs.state = some p.S := by
  have ok := result.1
  unfold stateOf at ok
  cases state : p.st.stateTy with
  | none => rw [state] at ok; contradiction
  | some t =>
    rw [state] at ok
    cases ty : Front.lay p.st Front.layDepth t with
    | none => simp [ty] at ok
    | some S =>
      simp [ty,pure,Except.pure] at ok
      rw [h.state,← ok.1,← ok.2]
      exact ty

/-- Reduce the predicate wrapper without unfolding a single layer of
the translator. In particular the receiver check precedes the body. -/
private theorem predicateWith {α : Type} {xs e sp} {f : FnItem} {cx bound : Cx}
    (run : Cx → List SStmt → SExpr → E α)
    (count : f.selfParam.toList.length + f.params.length = 1)
    (body : f.body = .mk xs e sp) (ok : cx.checkedState f = .ok bound) :
    (do
      unless f.selfParam.toList.length + f.params.length == 1 do
        throw s!"translator: {f.name.text} is not a predicate"
      let .mk stmts tail _ := f.body
      run (← cx.checkedState f) stmts tail) = run bound xs e := by
  simp only [count,body,ok]
  rfl

section

variable (recording : RecordingAtEntry) (h : Selected p rs)
  (lay : Front.lay p.st Front.layDepth rs.state = some p.S) (fam : Children rs p.S)
include recording h lay fam

theorem initial : ∃ a, First p a := by
  obtain ⟨g,m,hc⟩ := h.checked
  have req : Requested rs true (rootOf p.init) (call p.st p.init) :=
    .inl ⟨h.input.initial.symm,h.input.initSig,rfl⟩
  cases body : p.init.decl.body with
  | mk xs tail sp =>
    obtain ⟨_,_,here⟩ := actionStart recording hc h.selected h.scan h.installed req _
      (closed p rs) lay (xs := xs) (e := tail) (sp := sp) body
    obtain ⟨a,done⟩ := actionBlock fam h.selected here
    refine ⟨a,?_⟩
    simp only [First,stepActOf,stepIn,Ref.resolved,Bool.false_eq_true,↓reduceIte,
      pure,Except.pure,Bind.bind,Except.bind,body]
    exact done

theorem next : ∃ b, Later p b := by
  obtain ⟨g,m,hc⟩ := h.checked
  have req : Requested rs true (rootOf p.next) ((call p.st p.next).bindState p.next.decl) :=
    .inr ⟨h.input.next.symm,h.input.nextSig,rfl⟩
  cases body : p.next.decl.body with
  | mk xs tail sp =>
    obtain ⟨_,_,here⟩ := actionStart recording hc h.selected h.scan h.installed req (Model.selfTy p.S)
      (fun _ => ⟨_,lay,rfl⟩) lay (xs := xs) (e := tail) (sp := sp) body
    obtain ⟨b,done⟩ := actionBlock fam h.selected here
    refine ⟨b,?_⟩
    have callOk := checkedState h p.next
    unfold call at callOk
    rw [Later,Ref.resolved,Preservation.ChoiceBridge.stepActOf_receiver_block _ _ callOk body]
    exact done

theorem test (mem : r ∈ p.predicates) :
    ∃ t, statePredFn p.st p.S (fun _ => none) r.resolved = .ok t := by
  obtain ⟨g,m,hc⟩ := h.checked
  obtain ⟨i,pos⟩ := List.getElem?_of_mem mem
  have req : Requested rs false (rootOf r) ((call p.st r).bindState r.decl) :=
    ⟨⟨i,h.input.occurrence pos⟩,rfl⟩
  have count : r.decl.selfParam.toList.length + r.decl.params.length = 1 :=
    predicateArity hc h.selected h.installed req
  cases body : r.decl.body with
  | mk xs tail sp =>
    obtain ⟨_,_,_,here⟩ := valueStart recording hc h.selected h.scan h.installed req (Model.selfTy p.S)
      (fun _ => ⟨_,lay,rfl⟩) (xs := xs) (e := tail) (sp := sp) body
    obtain ⟨t,done⟩ := predicateBlock fam h.selected here
    have eq := predicateWith
      (fun c ss x => trBlockAt 1000 .empty (Model.selfTy p.S) c .bool ss x)
      count body (checkedState h r)
    exact ⟨t,eq.trans done⟩

end

/-- The composition step. To instantiate the general result, prove the
recording flag invariant, supply a proved layout rule, and
discharge the nine child cases. No root translator equation is a premise. -/
theorem checkedSoundOf (recording : RecordingAtEntry)
    (layouts : ∀ {p}, layout p → ∃ gen, LayoutResult p gen)
    (children : ∀ {p : Input} {rs : RequestRoots p.st}, layout p → Selected p rs → Children rs p.S) :
    Sound (checkedBodies layout) := by
  have startAt {p} (ok : Eligible layout p) :
      ∃ rs, Selected p rs ∧ Front.lay p.st Front.layDepth rs.state = some p.S ∧
        Children rs p.S := by
    obtain ⟨source,rs,h⟩ := ok
    obtain ⟨_,result⟩ := layouts source
    exact ⟨rs,h,stateLayout h.input result,children source h⟩
  refine ⟨layouts,?_,?_,?_⟩
  · intro p ok
    obtain ⟨_,h,lay,fam⟩ := startAt ok
    exact initial recording h lay fam
  · intro p ok
    obtain ⟨_,h,lay,fam⟩ := startAt ok
    exact next recording h lay fam
  · intro p r ok
    obtain ⟨_,h,lay,fam⟩ := startAt ok.1
    exact test recording h lay fam ok.2

/-- Apply the existing frame and layout results to the combined proof.
This conclusion starts with a selected Input. It does not construct
the layout or characterize the set of diagnostics. -/
theorem translationOrProblem (recording : RecordingAtEntry)
    (children : ∀ {p : Input} {rs : RequestRoots p.st}, Layout p → Selected p rs → Children rs p.S)
    (f : FrameSound frame) (v : Valid frame g m p) (h : InputFor p rs)
    (selected : roots p.st = .ok rs) (lay : Layout p) :
    (∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
      t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ Retains p t) ∨
    ∃ problem, BodyLimits.scan p.st = .error problem := by
  rcases casesOfInput v h selected lay with covered | problem
  · exact .inl (complete f (checkedSoundOf recording Layout.sound children) v covered)
  · exact .inr problem

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
