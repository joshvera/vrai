import Pipeline.Surface.Tr.Whole.Records.BodyBoundSignature
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutRange
import Pipeline.Surface.Tr.Whole.Records.BodyStmtFamily

/-! F0019, #440. The scan chooses the state layout. The expression
family handles computed bounds at the occurrences reached by that scan.
No grammar field asks for a generated predicate or a translated body. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface TypedTLA
open BodyLimits (RequestRoots roots stateScope)
open BodySound (InputFor Selected Eligible checkedBodies Expressions Remainder)

variable {p : Input} {rs : RequestRoots p.st} {g : Graph} {m : String} {frame : Frame}

/-- Keep the selected identity and read the result type from the checker
state. In particular, the witness does not choose the incoming `p.S`. -/
def Source (p : Input) : Prop :=
  ∃ rs : RequestRoots p.st, Selected p rs ∧ Front.lay p.st Front.layDepth rs.state = some p.S

/-- Only the target type changes. The source references, their order and
the checker recording are definitionally the original ones. A failed
scan retains its diagnostic and the state classification. -/
theorem casesOfScan (v : Valid frame g m p) (input : InputFor p rs)
    (selected : roots p.st = .ok rs) :
    (∃ S, Covered (checkedBodies Source) { p with S }) ∨
      ∃ problem, BodyLimits.scan p.st = .error problem ∧ StateCases rs problem := by
  cases scan : BodyLimits.scan p.st with
  | error problem => exact .inr ⟨problem,rfl,classify selected scan⟩
  | ok u =>
    cases u
    obtain ⟨S,shape⟩ := (BodyLimits.scanLayout selected scan).1
    let q := { p with S }
    have same : InputFor q rs :=
      ⟨input.state,input.initial,input.next,input.tests,input.initSig,input.nextSig⟩
    have request : Selected q rs :=
      ⟨⟨g,m,v.checked⟩,v.plain.effects,selected,same,input.tables v,scan⟩
    have source : Source q := ⟨rs,request,shape⟩
    have eligible : Eligible Source q := ⟨source,rs,request⟩
    exact .inl ⟨S,source,eligible,eligible,fun _ mem => ⟨eligible,mem⟩⟩

/-- Preserve the selected input on success. On failure, separate named
source evidence from the remaining statement and recursive visits. -/
theorem requestCases (v : Valid frame g m p) (input : InputFor p rs)
    (selected : roots p.st = .ok rs) :
    (∃ S, Covered (checkedBodies Source) { p with S }) ∨
      ∃ problem, BodyLimits.scan p.st = .error problem ∧
        (Named rs problem ∨ OpenVisit rs problem) := by
  rcases casesOfScan v input selected with covered | ⟨problem,bad,_⟩
  · exact .inl covered
  have init : p.st.callables.get? rs.initial.key = some (.action [] rs.state) := by
    rw [input.initial]; exact input.initSig
  have next : p.st.callables.get? rs.next.key = some (.action [rs.state] rs.state) := by
    rw [input.next]; exact input.nextSig
  exact .inr ⟨problem,bad,visitFailure v.checked input.initSig selected bad
    (guardReads init next v.checked selected)⟩

/-- A selected request can only fail with a named limit or a missing
record. Neither missing roots nor predicate signatures can arise here.
A limit is tied to the exact tag, unit, key and span of this failure. -/
theorem requestFailure {problem} (v : Valid frame g m p) (input : InputFor p rs)
    (selected : roots p.st = .ok rs) (bad : BodyLimits.scan p.st = .error problem) :
    (Named rs problem ↔ ∃ tag, problem.kind = .limit tag) ∧
    (OpenVisit rs problem ↔ problem.kind = .missingRecord) ∧
    (Named rs problem ↔ ¬ OpenVisit rs problem) := by
  have split : Named rs problem ∨ OpenVisit rs problem := by
    rcases requestCases v input selected with ⟨_,covered⟩ | ⟨_,fail,why⟩
    · obtain ⟨_,request,_⟩ := covered.layout
      exact nomatch bad.symm.trans request.scan
    cases Except.error.inj (fail.symm.trans bad)
    exact why
  have named : Named rs problem → ∃ tag, problem.kind = .limit tag := by
    rintro ⟨_,_,tag,_,kind,_⟩
    exact ⟨tag,kind⟩
  have disjoint : Named rs problem → ¬ OpenVisit rs problem := by
    intro limit more
    obtain ⟨_,kind⟩ := named limit
    exact nomatch kind.symm.trans more.missingRecord
  refine ⟨⟨named,?_⟩,⟨OpenVisit.missingRecord,?_⟩,⟨disjoint,split.resolve_right⟩⟩
  · rintro ⟨_,kind⟩
    exact split.resolve_right (fun more => nomatch kind.symm.trans more.missingRecord)
  intro miss
  apply split.resolve_left
  intro limit
  obtain ⟨_,kind⟩ := named limit
  exact nomatch kind.symm.trans miss

/-- On a failed scan the open case keeps the start, recording state
and final edge into any block. A callee block cannot be the local cause. -/
theorem requestPending {problem} (v : Valid frame g m p) (input : InputFor p rs)
    (selected : roots p.st = .ok rs) (bad : BodyLimits.scan p.st = .error problem)
    (miss : problem.kind = .missingRecord) : Pending rs problem :=
  ((requestFailure v input selected bad).2.1.mpr miss).pending v.checked selected

/-- Localize a missing record to a committed compound expression, an
action binder, or a checked range writer. All statement, control and
callee edges from the first failing request have been discharged. -/
theorem requestLocalized {problem} (v : Valid frame g m p) (input : InputFor p rs)
    (selected : roots p.st = .ok rs) (bad : BodyLimits.scan p.st = .error problem)
    (miss : problem.kind = .missingRecord) : Localized g m rs problem := by
  have init : p.st.callables.get? rs.initial.key = some (.action [] rs.state) := by
    rw [input.initial]; exact input.initSig
  have next : p.st.callables.get? rs.next.key = some (.action [rs.state] rs.state) := by
    rw [input.next]; exact input.nextSig
  exact (requestPending v input selected bad miss).localize init next v.checked selected

/-- Follow the actual first failure. A local binder lookup, an action
choice or a missing constructor row cannot account for it. -/
theorem requestResidual {problem} (v : Valid frame g m p) (input : InputFor p rs)
    (selected : roots p.st = .ok rs) (bad : BodyLimits.scan p.st = .error problem)
    (miss : problem.kind = .missingRecord) :
    ∃ i start j leaf, VisitStart rs problem i start ∧ start.run i = .error problem ∧
      ChildPath i start j leaf ∧ Frontier problem j leaf ∧ leaf.run j = .error problem ∧
      Residual g m p.st i j leaf problem := by
  obtain ⟨_,_,_,_,source,failed,path,gap,stop,whereAt⟩ := requestLocalized v input selected bad miss
  exact ⟨_,_,_,_,source,failed,path,gap,stop,whereAt.residual v.checked selected gap stop⟩

/-- A remaining recording obligation belongs to the same request and
diagnostic. No premise asks a caller to classify a descendant or supply
a checker visit for a stored range. -/
theorem requestRoutes (v : Valid frame g m p) (input : InputFor p rs)
    (selected : roots p.st = .ok rs) :
    (∃ S, Covered (checkedBodies Source) { p with S }) ∨
      ∃ problem, BodyLimits.scan p.st = .error problem ∧
        (Named rs problem ∨ ∃ i start j leaf,
          VisitStart rs problem i start ∧ start.run i = .error problem ∧
          ChildPath i start j leaf ∧ Frontier problem j leaf ∧ leaf.run j = .error problem ∧
          RemainingSite g m p.st j leaf problem) := by
  rcases requestCases v input selected with covered | ⟨problem,bad,why⟩
  · exact .inl covered
  refine .inr ⟨problem,bad,why.imp_right ?_⟩
  intro pending
  obtain ⟨_,_,_,_,source,failed,path,gap,stop,whereAt⟩ :=
    requestLocalized v input selected bad pending.missingRecord
  exact ⟨_,_,_,_,source,failed,path,gap,stop,whereAt.route v.checked selected gap stop⟩

/-- After following every child edge the only remaining missing-name
case requires a stored endpoint in the diagnostic unit. -/
theorem requestBoundCases (v : Valid frame g m p) (input : InputFor p rs)
    (selected : roots p.st = .ok rs) :
    (∃ S, Covered (checkedBodies Source) { p with S }) ∨
      ∃ problem, BodyLimits.scan p.st = .error problem ∧
        (Named rs problem ∨ BoundDispatch g m p.st problem) := by
  rcases requestRoutes v input selected with covered | ⟨problem,bad,why⟩
  · exact .inl covered
  refine .inr ⟨problem,bad,why.imp_right ?_⟩
  rintro ⟨_,_,_,_,source,_,path,gap,_,miss⟩
  obtain ⟨w⟩ := BodyHistory.checkedHistory v.checked
  obtain ⟨phases⟩ := BodyHistory.phases w
  refine miss.boundDispatch phases selected ?_ ?_ source path gap
  · rw [input.initial]; exact input.initSig
  rw [input.next]; exact input.nextSig

/-- Error classification needs only the recording run, root selection
and the two action signatures. In particular it does not use the record
frame, an input layout, or even the effect restriction for translation. -/
theorem selectedFailure {st : Check.St} {chosen : RequestRoots st} {problem}
    (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok chosen)
    (init : st.callables.get? chosen.initial.key = some (.action [] chosen.state))
    (next : st.callables.get? chosen.next.key = some (.action [chosen.state] chosen.state))
    (bad : BodyLimits.scan st = .error problem) : Named chosen problem := by
  apply (visitFailure hc init selected bad (guardReads init next hc selected)).resolve_right
  intro more
  obtain ⟨_,_,_,_,source,_,path,gap,stop,whereAt⟩ :=
    (more.pending hc selected).localize init next hc selected
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨phases⟩ := BodyHistory.phases w
  exact ((whereAt.route hc selected gap stop).boundDispatch phases selected init next
    source path gap).impossible selected

/-- The split before supplying a record frame. Recover the state layout
from the very same checked request on the successful branch. -/
theorem selectedCases {st : Check.St} {chosen : RequestRoots st}
    (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok chosen)
    (init : st.callables.get? chosen.initial.key = some (.action [] chosen.state))
    (next : st.callables.get? chosen.next.key = some (.action [chosen.state] chosen.state)) :
    (∃ S, stateOf st = .ok (chosen.state,S) ∧ BodyLimits.scan st = .ok ()) ∨
      ∃ problem, BodyLimits.scan st = .error problem ∧ Named chosen problem := by
  cases scan : BodyLimits.scan st with
  | error problem => exact .inr ⟨problem,rfl,selectedFailure hc selected init next scan⟩
  | ok u =>
    cases u
    obtain ⟨S,layout⟩ := (BodyLimits.scanLayout selected scan).1
    refine .inl ⟨S,?_,rfl⟩
    simp only [stateOf,BodyLimits.roots_state selected,layout]
    rfl

/-- The only change to the input is the checker-derived layout. On
failure retain the exact diagnostic and its independent source witness. -/
theorem requestNamedCases (v : Valid frame g m p) (input : InputFor p rs)
    (selected : roots p.st = .ok rs) :
    (∃ S, Covered (checkedBodies Source) { p with S }) ∨
      ∃ problem, BodyLimits.scan p.st = .error problem ∧ Named rs problem := by
  rcases casesOfScan v input selected with covered | ⟨problem,bad,_⟩
  · exact .inl covered
  refine .inr ⟨problem,bad,selectedFailure v.checked selected ?_ ?_ bad⟩
  · rw [input.initial]; exact input.initSig
  rw [input.next]; exact input.nextSig

/-- The source judgment alone characterizes requests outside the grammar.
It does not require an error from the scanner or translator. -/
theorem requestCoverage (v : Valid frame g m p) (input : InputFor p rs)
    (selected : roots p.st = .ok rs) :
    (∃ S, Covered (checkedBodies Source) { p with S }) ↔
      ¬ ∃ c s tag, RequestLimit rs c s tag := by
  constructor
  · rintro ⟨_,covered⟩ ⟨_,_,_,limit⟩
    obtain ⟨_,request,_⟩ := covered.layout
    exact limit.rejects selected request.scan
  intro clear
  apply (requestNamedCases v input selected).resolve_right
  rintro ⟨_,_,c,s,tag,_,_,limit⟩
  exact clear ⟨c,s,tag,limit⟩

theorem result (request : Selected p rs)
    (shape : Front.lay p.st Front.layDepth rs.state = some p.S)
    (remaining : Remaining (stateScope p.st rs.initial.unit) 400 rs.state) :
    ∃ gen, LayoutResult p gen := by
  obtain ⟨g,m,checked⟩ := request.checked
  obtain ⟨S,gen,found,built⟩ := construct checked request.selected request.scan remaining
  have fixed : stateOf p.st = .ok (rs.state,p.S) := by
    simp only [stateOf,BodyLimits.roots_state request.selected,shape]
    rfl
  have eq : S = p.S := congrArg Prod.snd (Except.ok.inj (found.symm.trans fixed))
  subst S
  have home : rs.initial.unit = p.init.unit := congrArg BodyLimits.Root.unit request.input.initial
  rw [request.input.state,home] at built
  rw [request.input.state] at fixed
  exact ⟨gen,fixed,built⟩

/-- Discharge the layout and mode arguments of familySound. Computed
range endpoints remain expression children, outside the grammar. -/
theorem families
    (bounds : ∀ {p : Input} {rs : RequestRoots p.st}, Selected p rs →
      Remaining (stateScope p.st rs.initial.unit) 400 rs.state)
    (children : ∀ {p : Input} {rs : RequestRoots p.st}, Selected p rs →
      Front.lay p.st Front.layDepth rs.state = some p.S → Expressions rs ∧ Remainder rs p.S) :
    Sound (checkedBodies Source) := by
  apply BodySound.familySound BodySound.checkedModes
  · rintro p ⟨rs,request,shape⟩
    exact result request shape (bounds request)
  · rintro p rs ⟨other,prior,shape⟩ request
    cases Except.ok.inj (prior.selected.symm.trans request.selected)
    exact children request shape

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
