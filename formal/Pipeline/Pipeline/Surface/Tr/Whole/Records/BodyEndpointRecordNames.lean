import Pipeline.Surface.Tr.Whole.Records.BodyEndpointMatchNames
import Pipeline.Surface.Tr.Whole.Records.BodyNameRecord

/-! F0019, #440. A computed bound can reach an implicit call through
an explicit field or the final spread. Shorthands write resolutions
between visits but do not supply value children. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface NamedDispatch
open BodyLimits (ScanCx RequestRoots roots)

/-- Add record literals to the forms handled by the first-writer descent. -/
def ThroughRecord (kind : ExprKind) : Prop :=
  ThroughMatch kind ∨ ∃ p ts rows base, kind = .struct p ts rows base

theorem NameStep.records : NameStep ThroughRecord := by
  intro kind s i n c j fuel target err seen form path lt gap
  rcases form with earlier | ⟨_,_,_,_,rfl⟩
  · exact NameStep.matchesAt seen earlier path lt gap
  cases path with
  | here => exact (Nat.lt_irrefl _ lt).elim
  | down edge rest =>
    obtain ⟨rfl,step⟩ := RecordVisit.edgeOf edge
    obtain ⟨_,_,_,hit,tail⟩ := step.input rest gap
    exact ⟨_,_,_,Nat.lt_succ_self _,ChildVisit.recordInput hit,tail⟩

variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {e : Expr} {s sp : Span} {n i j : Nat} {err : BodyLimits.Problem}
  {p : _root_.Surface.Path} {args : List Arg} {fuel : Nat}

/-- Preserve the original range writer across mixed paths through
record inputs, matches, blocks, branches and ordinary operands. -/
theorem ChildPath.boundRecordNames {u key adj}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j
      (.job (endpoint c key u) fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job (endpoint c key u) fuel
      (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    ∃ d b z v, EndpointRun (endpoint c key u) key e d b z v ∧
      (Vacant e p.span b z ∧ BodyLimits.resolved (endpoint c key u) p.span ≠ none ∨
        ∃ k f x, k ≤ i ∧ j < k ∧ ¬ NameOperand x.k ∧ ¬ ThroughRecord x.k ∧ NameInput x ∧
          (∀ {pos}, Unwritten (endpoint c key u) x pos → Vacant e pos b z) ∧
          ChildPath k (.job (endpoint c key u) f (.value x)) j
            (.job (endpoint c key u) fuel (.value (.mk (.call (.mk (.path p) sp) args) s)))) :=
  path.boundNamesThrough NameStep.records hc selected stored gap

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
