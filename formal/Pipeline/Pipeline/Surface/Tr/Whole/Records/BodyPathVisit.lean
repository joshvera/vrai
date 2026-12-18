import Pipeline.Surface.Tr.Whole.Records.BodyValueBranch

/-! F0019, #440. Path resolution uses the path span. Constant reads
use the expression type and visit the definition in its value unit,
with the constant added to the active stack. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Result Problem site budget typed resolved resolution splitRun stop missing)
open BodyLimits.Failure (visit destination charge valueSite resolutionClash)

namespace PathVisit

inductive Form : ExprKind → Span → Prop where
  | plain : Form (.path p) p.span
  | generic : Form (.genericPath p ts member) p.span

def home (c : ScanCx) (key : String) (item : Check.ConstDef) : ScanCx :=
  { c with unit := item.valueUnit, consts := key :: c.consts, source := Thunk.mk fun _ => some c.st }

def run (d : Nat) (c : ScanCx) (n : Nat) (s pos : Span) : Result := do
  budget c pos n "path"
  match ← resolution c pos with
  | some (.const k) =>
    if c.consts.contains k then stop c pos .constantCycle k
    let some item := c.st.consts.get? k | missing c pos k
    let some v := item.value | missing c pos s!"constant value {k}"
    let some t := typed c s | missing c s k
    destination d (home c k item) (n-1) t v
  | some (.local_ _) | some (.ctor ..) | some (.atom ..) => pure ()
  | _ => missing c pos "value resolution"

variable {d n : Nat} {c : ScanCx} {p : Problem} {k : ExprKind} {s pos z : Span}
  {child : Child} {kind : BodyLimits.Kind}

theorem Form.run (form : Form k pos) (clean : site c s = .ok ()) (room : charge c s < n) :
    visit (d+1) c n (.value (.mk k s)) = PathVisit.run d c (valueBudget c n s) s pos := by
  have paid : budget c s (n - charge c s) "expression" = .ok () := by
    simp [budget,Nat.ne_of_gt (Nat.sub_pos_of_lt room),pure,Except.pure]
  have eq : visit (d+1) c n (.value (.mk k s)) = (do
      site c s
      budget c s (n-charge c s) "expression"
      PathVisit.run d c (valueBudget c n s) s pos) := by cases form <;> rfl
  rw [eq,clean,paid]
  rfl

theorem resolutionRun : resolution c pos = if resolutionClash c pos then
    stop c pos .siteConflict "conflicting name resolutions" else .ok (resolved c pos) := by
  change (do
    if resolutionClash c pos then stop c pos .siteConflict "conflicting name resolutions"
    return resolved c pos) = _
  split <;> rfl

inductive Issue (cx : ScanCx) (fuel : Nat) (sp atName : Span) : Span → BodyLimits.Kind → Prop where
  | spent (short : fuel = 0) : Issue cx fuel sp atName atName (.limit .bodyFuel)
  | conflict (clash : resolutionClash cx atName = true) :
      Issue cx fuel sp atName atName (.limit .siteConflict)
  | cycle (hit : resolved cx atName = some (.const key)) (active : cx.consts.contains key = true) :
      Issue cx fuel sp atName atName (.limit .constantCycle)
  | unresolved (miss : resolved cx atName = none) : Issue cx fuel sp atName atName .missingRecord
  | function (hit : resolved cx atName = some (.fn key)) : Issue cx fuel sp atName atName .missingRecord
  | absent (hit : resolved cx atName = some (.const key)) (miss : cx.st.consts.get? key = none) :
      Issue cx fuel sp atName atName .missingRecord
  | unassigned (hit : resolved cx atName = some (.const key))
      (found : cx.st.consts.get? key = some item) (miss : item.value = none) :
      Issue cx fuel sp atName atName .missingRecord
  | untyped (hit : resolved cx atName = some (.const key)) (miss : typed cx sp = none) :
      Issue cx fuel sp atName sp .missingRecord

inductive Edge (cx : ScanCx) (fuel : Nat) (sp atName : Span) : Child → Prop where
  | constant (hit : resolved cx atName = some (.const key)) (found : cx.st.consts.get? key = some item)
      (value : item.value = some v) (read : typed cx sp = some ty) :
      Edge cx fuel sp atName (.argument (home cx key item) (fuel-1) ty v)

theorem Edge.state (edge : Edge c n s pos child) : child.state = c.st := by cases edge; rfl

theorem Issue.kinds (why : Issue c n s pos z kind) : kind = .missingRecord ∨ ∃ t, kind = .limit t := by
  cases why <;> first | exact .inl rfl | exact .inr ⟨_,rfl⟩


private structure Success (d : Nat) (c : ScanCx) (n : Nat) (s pos : Span) : Prop where
  room : n ≠ 0
  clean : resolutionClash c pos = false
  present : resolved c pos ≠ none
  value : ∀ key, resolved c pos ≠ some (.fn key)
  constant : ∀ key, resolved c pos = some (.const key) →
    c.consts.contains key = false ∧ ∃ item v ty, c.st.consts.get? key = some item ∧
      item.value = some v ∧ typed c s = some ty ∧ destination d (home c key item) (n-1) ty v = .ok ()

private theorem passed (form : Form k pos)
    (ok : visit (d+1) c n (.value (.mk k s)) = .ok ()) : Success d c (valueBudget c n s) s pos := by
  obtain ⟨clean,room⟩ := valueSite ok
  rw [form.run (s := s) clean room,run,resolutionRun] at ok
  obtain ⟨_,paid,rest⟩ := splitRun ok
  cases clash : resolutionClash c pos <;> rw [clash] at rest
  case true => contradiction
  simp only [Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind] at rest
  refine ⟨fun h => ?_,clash,fun h => ?_,fun key h => ?_,?_⟩
  · rw [h] at paid; contradiction
  · rw [h] at rest; contradiction
  · rw [h] at rest; contradiction
  intro key hit
  rw [hit] at rest
  dsimp only at rest
  split at rest
  · contradiction
  rename_i clear
  refine ⟨Bool.eq_false_iff.mpr clear,?_⟩
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  exact ⟨_,_,_,by assumption,by assumption,by assumption,rest⟩

theorem Issue.rejects (form : Form k pos) (why : Issue c (valueBudget c n s) s pos z kind) :
    visit (d+1) c n (.value (.mk k s)) ≠ .ok () := by
  intro ok
  have pass := passed form ok
  cases why with
  | spent short => exact pass.room short
  | conflict clash => exact nomatch (clash.symm.trans pass.clean)
  | unresolved miss => exact pass.present miss
  | function hit => exact pass.value _ hit
  | cycle hit active => exact nomatch (active.symm.trans (pass.constant _ hit).1)
  | absent hit miss =>
    obtain ⟨_,_,_,found,_⟩ := (pass.constant _ hit).2
    exact nomatch (miss.symm.trans found)
  | unassigned hit found miss =>
    obtain ⟨_,_,_,item,value,_⟩ := (pass.constant _ hit).2
    cases Option.some.inj (item.symm.trans found)
    exact nomatch (miss.symm.trans value)
  | untyped hit miss =>
    obtain ⟨_,_,_,_,_,read,_⟩ := (pass.constant _ hit).2
    exact nomatch (miss.symm.trans read)

theorem Edge.passes (form : Form k pos) (edge : Edge c (valueBudget c n s) s pos child)
    (ok : visit (d+1) c n (.value (.mk k s)) = .ok ()) : child.run d = .ok () := by
  cases edge with
  | constant hit found value read =>
    obtain ⟨_,_,_,item,v,t,pass⟩ := ((passed form ok).constant _ hit).2
    cases Option.some.inj (item.symm.trans found)
    cases Option.some.inj (v.symm.trans value)
    cases Option.some.inj (t.symm.trans read)
    exact pass


theorem failure (bad : run d c n s pos = .error p) :
    (∃ z, Located c z p ∧ Issue c n s pos z p.kind) ∨
      ∃ child, Edge c n s pos child ∧ child.run d = .error p := by
  rw [run,resolutionRun] at bad
  rcases failedBind bad with fuel | ⟨_,_,rest⟩
  · cases n with
    | zero =>
      cases fuel
      exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.spent rfl⟩
    | succ => contradiction
  cases clash : resolutionClash c pos <;> rw [clash] at rest
  case true =>
    cases rest
    exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.conflict clash⟩
  simp only [Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind] at rest
  cases hit : resolved c pos with
  | none =>
    rw [hit] at rest
    cases rest
    exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.unresolved hit⟩
  | some res =>
    cases res <;> rw [hit] at rest <;> try contradiction
    case fn =>
      cases rest
      exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.function hit⟩
    case const key =>
      dsimp only at rest
      split at rest
      · cases rest
        exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.cycle hit (by assumption)⟩
      cases found : c.st.consts.get? key with
      | none =>
        rw [found] at rest
        cases rest
        exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.absent hit found⟩
      | some item =>
        simp only [found] at rest
        cases value : item.value with
        | none =>
          rw [value] at rest
          cases rest
          exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.unassigned hit found value⟩
        | some v =>
          simp only [value] at rest
          cases read : typed c s with
          | none =>
            rw [read] at rest
            cases rest
            exact .inl ⟨_,⟨rfl,rfl,rfl⟩,.untyped hit read⟩
          | some ty =>
            rw [read] at rest
            exact .inr ⟨_,.constant hit found value read,rest⟩

end PathVisit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
