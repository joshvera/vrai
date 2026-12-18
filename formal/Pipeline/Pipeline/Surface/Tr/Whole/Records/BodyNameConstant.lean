import Pipeline.Surface.Tr.Whole.Records.BodyNameSupply

/-! F0019, #440. A constant switches to the supplying RHS and unit
while retaining the original caller's specialized recording key. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open BodyLimits.Occurrence (Collect add)
open Operand Arguments
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z : St} {e x : Expr} {sp s loc : Span} {kind : ExprKind}
  {args : List Arg} {name : Option Ident} {f : Ident} {p : _root_.Surface.Path}
  {ts : List TypeExpr} {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}

open BodyLimits.Occurrence
open ConstantRows
variable {g : Graph} {model : String} {st : St} {hist : History g model st}
  {phase : Phases hist} {key : String} {row : Check.ConstDef}
  {rs : BodyLimits.RequestRoots st} {pos : Span}

theorem constantFrame (visit : ConstantRows.Visit st phase.declared key row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (state : c.st = st) (unit : c.unit = row.valueUnit) :
    Framed c x := by
  obtain ⟨_,run⟩ := ValueRun.full visit.run
  obtain ⟨valid,want⟩ := visit.indices
  refine ⟨_,_,_,_,run,valid,want,unit.symm,?_,?_,?_⟩
  · rw [state]; exact visit.later
  · intro y u site
    obtain ⟨active,stable⟩ :=
      visit.survives selected assigned site (c := c.toCx) state unit
    exact ⟨active,stable,(fun _ => (declaredNames phase selected state).earlier
      (visit.toDeclared site)),fun _ => .inl (visit.afterValue selected assigned site).2.atNode.within⟩
  intro name site
  have mono : st.monoRes.get? (c.key,row.valueUnit,name.lo,name.hi) = none := by
    rcases ownerCases phase c.key row.valueUnit name with ⟨_,mem,_,hit,eq⟩ | ⟨_,vacant⟩
    · rw [eq]; exact visit.resolutionAbsent selected assigned (site.cost checkDepth) mem hit
    exact vacant.owner _
  rw [BodyLimits.resolved,Cx.resAtRec,state,unit,mono]
  exact constantAbsent visit selected assigned site

variable {i j n : Nat} {target leaf : Child} {err : BodyLimits.Problem}

theorem constantPath {source : String} (edge : PathVisit.Edge c n sp pos target)
    (selected : BodyLimits.roots st = .ok rs) (history : History g model st)
    (state : c.st = st) (owner : c.key = source)
    (path : ChildPath i target j leaf) (gap : Frontier err j leaf) :
    ∃ a : ScanCx, ∃ fuel x, a.st = st ∧ a.key = source ∧ a.unit < st.units.size ∧
      Framed a x ∧ ChildPath i (.job a fuel (.value x)) j leaf := by
  cases edge with
  | @constant k row x ty _ found assigned _ =>
    obtain ⟨phase⟩ := phases history
    rw [state] at found
    obtain ⟨v⟩ := ConstantRows.committed phase found assigned
    cases path with
    | here => cases gap
    | down edge path =>
      cases edge
      obtain ⟨_,tail⟩ := Operand.expected path gap
      exact ⟨PathVisit.home c k row,_,x,state,owner,(v.location assigned).1,
        constantFrame v selected assigned state rfl,tail⟩


/-- After unwrapping constants and projecting fields, an unresolved
site can be in a different file. Keep that unit with its actual
recording, including when the path enters another binder. -/
inductive FieldEnd (st : St) (owner : String) (cap j : Nat) (leaf : Child)
    (err : BodyLimits.Problem) : Prop where
  | callee {k : Nat} {child : Child} (lt : k < cap) (target : StatementSlot.BlockTarget st child)
      (path : ChildPath k child j leaf) : FieldEnd st owner cap j leaf err
  | lookup {c : ScanCx} {fuel : Nat} {tag : ExprKind} {pos : Span}
      (state : c.st = st) (key : c.key = owner) (valid : c.unit < st.units.size)
      (seen : Framed c (.mk tag pos)) (atSite : leaf = .job c fuel (.value (.mk tag pos)))
      (other : ¬ ∃ x args, tag = .call x args)
      (issue : CompoundLookup c fuel tag pos err) : FieldEnd st owner cap j leaf err
  | binder {c : ScanCx} {k : Nat} {child : Child} {y : Expr}
      (lt : k < cap) (state : c.st = st) (key : c.key = owner) (valid : c.unit < st.units.size)
      (seen : Framed c y) (edge : Requirements.BinderChild c y child)
      (path : ChildPath k child j leaf) : FieldEnd st owner cap j leaf err

theorem Framed.fields {source : String} (seen : Framed c e)
    (hc : Check.checkModel g model true = .ok st) (selected : BodyLimits.roots st = .ok rs)
    (history : History g model st) (state : c.st = st) (owner : c.key = source)
    (valid : c.unit < st.units.size) (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    FieldEnd st source i j leaf err := by
  suffices follow : ∀ {t a y fuel}, Framed a y → a.st = st → a.key = source →
      a.unit < st.units.size → ChildPath t (.job a fuel (.value y)) j leaf →
      t ≤ i → FieldEnd st source i j leaf err from
    follow seen state owner valid path (Nat.le_refl _)
  clear seen state owner valid path
  intro t a y fuel input eq key unit trail limit
  induction t using Nat.strongRecOn generalizing a y fuel with
  | ind t ih =>
    have step : ProbeEnd a t j leaf err := by
      subst st
      exact input.probes hc selected (BodyStmt.Guard.registered history selected)
        ⟨unit,Pass.noOpaque history⟩ trail gap bad
    cases step with
    | callee lt target rest =>
      exact .callee (Nat.lt_of_lt_of_le lt limit) (eq ▸ target) rest
    | lookup hit atSite other issue => exact .lookup eq key unit hit atSite other issue
    | binder lt hit edge rest =>
      exact .binder (Nat.lt_of_lt_of_le lt limit) eq key unit hit edge rest
    | constant lt _ _ edge rest =>
      obtain ⟨_,_,_,same,owner,valid,hit,tail⟩ := constantPath edge selected history eq key rest gap
      exact ih _ lt hit same owner valid tail (Nat.le_trans (Nat.le_of_lt lt) limit)
    | field lt hit edge rest =>
      have le := Nat.le_trans (Nat.le_of_lt lt) limit
      have recv := hit.child ChildVisit.field
      cases edge with
      | direct =>
        obtain ⟨_,tail⟩ := Operand.expected rest gap
        exact ih _ lt recv eq key unit tail le
      | receiver => exact ih _ lt recv eq key unit rest le
      | body _ target => exact .callee (Nat.lt_of_lt_of_le lt limit) (.body (eq ▸ target)) rest

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
