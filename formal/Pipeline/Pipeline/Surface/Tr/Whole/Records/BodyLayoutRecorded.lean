import Pipeline.Surface.Tr.Whole.Records.BodyLayoutDiagnosis
import Pipeline.Surface.Tr.Whole.Records.BodyLayoutRetention

/-! F0019, #440. Nominal references in a checked layout are allocated.
Use the actual recording after both pending queues have run. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory.Index (Good recorded extent)
open BodyLimits (RequestRoots Problem stateScope scanRoot Result roots scan boundVisit bounds)

variable {st : Check.St} {t : Check.Ty} {k : BodyLimits.Kind}
  {g : Graph} {m : String} {rs : RequestRoots st}

/-- Every field of a recorded nominal type has the same allocation
bound as its parent, even across recursive declarations. -/
theorem Fault.allocated {widths n seen} (fault : Fault st widths n seen t k)
    (rows : Good (extent st) st.types) (root : Good (extent st) t) :
    k ≠ .missingRecord := by
  induction fault <;> try (intro same; contradiction)
  case absent missing =>
    have hit := Array.getElem?_eq_getElem (Good.allocated root) (xs := st.types)
    rw [missing] at hit
    contradiction
  case field decl member _ ih =>
    have row := Good.unsome (Good.rewrite decl (Good.arrayIndex rows))
    exact ih (Good.field (Good.records (Good.kind row) _ member))
  case payload decl ctor member _ ih =>
    have row := Good.unsome (Good.rewrite decl (Good.arrayIndex rows))
    have a := Good.variants (Good.kind row) _ ctor
    exact ih (Good.field (Good.fields a _ member))
  case tuple member _ ih => exact ih (Good.tupleTy root _ member)
  case option _ ih => exact ih (Good.optTy root)
  case set _ ih => exact ih (Good.setTy root)
  case seq _ ih => exact ih (Good.seqTy root)
  case key _ ih => exact ih (Good.mapTy root).1
  case value _ ih => exact ih (Good.mapTy root).2

/-- Use the checked result of the selected initializer to establish the
root allocation. No target layout or scanner outcome is required. -/
theorem Diagnosis.checked {limits key}
    (why : Diagnosis st t k limits) (hc : Check.checkModel g m true = .ok st)
    (initial : st.callables.get? key = some (.action [] t)) : k ≠ .missingRecord := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  have inv := recorded history
  have result := (Good.action (Good.unsome (Good.rewrite initial (inv.callables key)))).2
  rcases why with h | ⟨rfl,_⟩
  · exact h.allocated inv.types result
  · exact nofun

/-- Follow the actual checked fields. A nominal edge uses the final row,
including fields filled after reserving a recursive or generic type. -/
theorem FieldOf.good {c : BodyLimits.ScanCx} {u}
    (edge : FieldOf c t u) (rows : Good (extent c.st) c.st.types)
    (parent : Good (extent c.st) t) : Good (extent c.st) u := by
  cases edge with
  | set => exact Good.setTy parent
  | seq => exact Good.seqTy parent
  | option => exact Good.optTy parent
  | key => exact (Good.mapTy parent).1
  | value => exact (Good.mapTy parent).2
  | tuple item => exact Good.tupleTy parent _ item
  | field _ decl _ item =>
    have row := Good.unsome (Good.rewrite decl (Good.arrayIndex rows))
    exact Good.field (Good.records (Good.kind row) _ item)
  | payload _ decl ctor item =>
    have row := Good.unsome (Good.rewrite decl (Good.arrayIndex rows))
    have a := Good.variants (Good.kind row) _ ctor
    exact Good.field (Good.fields a _ item)

/-- Start at the checked initializer signature. No assumption about
success of the layout scan or of target translation is needed. -/
theorem Path.origin {c : BodyLimits.ScanCx} {depth n key l h}
    (path : Path c depth t n (.range l h))
    (hc : Check.checkModel g m true = .ok c.st)
    (initial : c.st.callables.get? key = some (.action [] t)) :
    BodyHistory.Index.Origin (extent c.st) l h := by
  obtain ⟨history⟩ := BodyHistory.checkedHistory hc
  have inv := recorded history
  have walk : ∀ {i u}, Path c depth t i u → Good (extent c.st) u := by
    intro i u p
    induction p with
    | here => exact (Good.action (Good.unsome (Good.rewrite initial (inv.callables key)))).2
    | child _ _ edge ih => exact edge.good inv.types ih
  cases (show BodyHistory.Index.Nominal _ _ from walk path) with
  | range src => exact src
  | scalar bad => contradiction

theorem Path.recorded {c : BodyLimits.ScanCx} {depth n key l h k}
    (path : Path c depth t n (.range l h))
    (hc : Check.checkModel g m true = .ok c.st)
    (initial : c.st.callables.get? key = some (.action [] t))
    (side : k ∈ [l,h]) : c.st.boundExprs.get? k ≠ none := by
  obtain ⟨_,_,_,_,_,_,_,run,rest⟩ := path.origin hc initial
  exact intervalRecorded run rest side

/-- Look up the first failure by position. Earlier equal predicates are
still distinct occurrences of the request. -/
def FirstFailure {α : Type} (xs : List α) (visit : α → Result) (p : Problem) : Prop :=
  ∃ before x after, xs = before ++ x :: after ∧
    (∀ y ∈ before, visit y = .ok ()) ∧ visit x = .error p

variable {p : Problem}

private theorem firstFailure {α : Type} {xs : List α} {visit : α → Result}
    (h : forIn xs PUnit.unit (fun x _ => do visit x; pure (.yield PUnit.unit)) = .error p) :
    FirstFailure xs visit p := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    rcases failedBind h with head | ⟨_,head,tail⟩
    · rcases failedBind head with bad | ⟨_,_,bad⟩
      · exact ⟨[],x,xs,rfl,by simp,bad⟩
      contradiction
    obtain ⟨_,ok,step⟩ := BodyLimits.splitRun head
    cases step
    obtain ⟨ys,a,zs,rfl,prior,bad⟩ := ih tail
    exact ⟨x :: ys,a,zs,rfl,List.forall_mem_cons.mpr ⟨ok,prior⟩,bad⟩

theorem FirstFailure.position {α : Type} {xs : List α} {visit : α → Result}
    (h : FirstFailure xs visit p) :
    ∃ i : Nat, ∃ x, xs[i]? = some x ∧ visit x = .error p ∧
      ∀ j < i, ∀ y, xs[j]? = some y → visit y = .ok () := by
  obtain ⟨before,x,after,rfl,prior,bad⟩ := h
  refine ⟨before.length,x,by simp,bad,?_⟩
  intro j lt y atIndex
  rw [List.getElem?_append_left lt] at atIndex
  exact prior _ (List.mem_of_getElem? atIndex)

inductive RootFailure (rs : RequestRoots st) (p : Problem) : Prop where
  | initial (bad : scanRoot st true rs.initial = .error p)
  | next (init : scanRoot st true rs.initial = .ok ())
      (bad : scanRoot st true rs.next = .error p)
  | predicate (init : scanRoot st true rs.initial = .ok ())
      (step : scanRoot st true rs.next = .ok ())
      (first : FirstFailure rs.tests (fun q => scanRoot st false q.val) p)

theorem rootFailure (selected : roots st = .ok rs) (bad : scan st = .error p)
    (shape : ∃ S, Front.lay st Front.layDepth rs.state = some S)
    (seen : bounds boundVisit (stateScope st rs.initial.unit) rs.initial.site 400 rs.state = .ok ()) :
    RootFailure rs p := by
  obtain ⟨S,lay⟩ := shape
  have ok : BodyLimits.layout (stateScope st rs.initial.unit) rs.initial.site rs.state = .ok () := by
    simp only [BodyLimits.layout,stateScope,lay,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    rfl
  unfold scan at bad
  rw [selected] at bad
  rcases failedBind bad with impossible | ⟨_,eq,rest⟩
  · contradiction
  cases eq
  rcases failedBind rest with impossible | ⟨_,_,rest⟩
  · exact nomatch (ok.symm.trans impossible)
  rcases failedBind rest with impossible | ⟨_,_,rest⟩
  · exact nomatch (seen.symm.trans impossible)
  rcases failedBind rest with init | ⟨_,init,rest⟩
  · exact .initial init
  rcases failedBind rest with step | ⟨_,step,rest⟩
  · exact .next init step
  rcases failedBind rest with loop | ⟨_,_,last⟩
  · exact .predicate init step (firstFailure loop)
  contradiction

/-- Reduction for the error side of casesOfScan. After state
limits only a failed endpoint expression or the first failing body
remains. Both kinds of missing recording contradict the checker run. -/
theorem checkedFailure {key} {goal : Prop}
    (hc : Check.checkModel g m true = .ok st)
    (initial : st.callables.get? key = some (.action [] rs.state))
    (selected : roots st = .ok rs) (bad : scan st = .error p)
    (limit : ∀ tag, Located (stateScope st rs.initial.unit) rs.initial.site p →
      p.kind = .limit tag → StateLimit (stateScope st rs.initial.unit) rs.state {} tag → goal)
    (expression : ∀ {n lo hi k e u adjust},
      Path (stateScope st rs.initial.unit) 400 rs.state (n+1) (.range lo hi) →
      k ∈ [lo,hi] → st.boundExprs.get? k = some (e,u,adjust) →
      boundVisit (endpoint (stateScope st rs.initial.unit) k u) (1000-2) e = .error p → goal)
    (body : ∀ S, Front.lay st Front.layDepth rs.state = some S →
      bounds boundVisit (stateScope st rs.initial.unit) rs.initial.site 400 rs.state = .ok () →
      RootFailure rs p → goal) : goal := by
  rcases classify selected bad with ⟨loc,tag,eq,witness⟩ | pending
  · exact limit tag loc eq witness
  cases pending with
  | declaration _ _ why => exact False.elim (why.checked hc initial rfl)
  | bound _ _ path side missing => exact False.elim (path.recorded hc initial side missing)
  | expression path side hit failed => exact expression path side hit failed
  | bodies shape seen =>
    have first := rootFailure selected bad shape seen
    obtain ⟨S,lay⟩ := shape
    exact body S lay seen first

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
