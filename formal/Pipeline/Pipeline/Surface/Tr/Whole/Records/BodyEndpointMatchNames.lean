import Pipeline.Surface.Tr.Whole.Records.BodyEndpointBranch
import Pipeline.Surface.Tr.Whole.Records.BodyNameMatch

/-! F0019, #440. The scrutinee is checked before any arm. For an arm
body, use the permutation chosen by that visit and return through the
pattern scope before protecting the rest of the endpoint. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory BodyHistory.Slots NamedDispatch
open BodyLimits (ScanCx RequestRoots roots)

variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {e x y : Expr} {xs : List Arm} {s sp : Span}
  {n i j : Nat} {err : BodyLimits.Problem}

theorem StatementSlot.Slice.scrutinee {d b v w z sv mid}
    (valid : Index.State (Index.extent b) b)
    (body : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) w).run b = .ok (v,z))
    (first : (Check.exprAt d x none).run b = .ok (sv,mid)) :
    Slice b z (.mk (.match_ x xs) s) b mid x := by
  refine ⟨.refl _,MatchSlot.valueAfter body first,rfl,valid,?_⟩
  intro y cost
  let k := focus (Mode.ofState b) y.sp
  refine ⟨fun _ => MatchSlot.costOf cost,?_,?_⟩
  · rintro (_|n) room
    · obtain ⟨_,_,bad,_⟩ := room; contradiction
    exact (MatchSlot.separate (k := k) rfl cost room).2.2 ⟨rfl,rfl⟩
  rintro (_|n) room
  · obtain ⟨_,_,bad,_⟩ := room; contradiction
  refine ⟨⟨_,(MatchSlot.separate (k := k) rfl cost room).1⟩,?_⟩
  intro slot eq
  exact ⟨id,fun h => MatchSlot.value body first h (MatchSlot.separate eq cost room).2.1⟩

theorem NamedDispatch.ChildVisit.scrutinee :
    ChildVisit (.mk (.match_ x xs) s) x := by
  intro d b v w z valid good body
  obtain ⟨_,_,_,_,first,_,_⟩ :=
    ValueArms.checked (c := BodyLimits.stateScope z b.cur) body valid good rfl (.refl _)
  refine NamePiece.full ⟨StatementSlot.Slice.scrutinee valid body first,?_⟩ first Index.Good.none
  exact fun site => site.scrutineeBody body first

theorem NamedDispatch.ChildVisit.arm {q loc} (hit : Arm.mk q e loc ∈ xs) :
    ChildVisit (.mk (.match_ x xs) s) e := by
  intro d b v w z valid good body
  obtain ⟨_,_,_,_,_,window,run,dest,protect⟩ := ValueArms.enteredFramed
    (c := BodyLimits.stateScope z b.cur) body valid good rfl (.refl _) hit
  exact (PartSlice.ofFrame window protect).expr run dest


theorem NamedDispatch.ChildVisit.matchPath {target fuel}
    (path : ChildPath i (.job c n (.value (.mk (.match_ x xs) s))) j (.job c fuel (.value target)))
    (lt : j < i) (gap : Frontier err j (.job c fuel (.value target))) :
    ∃ k f y, k < i ∧ ChildVisit (.mk (.match_ x xs) s) y ∧
      ChildPath k (.job c f (.value y)) j (.job c fuel (.value target)) := by
  cases path with
  | here => exact (Nat.lt_irrefl _ lt).elim
  | down edge rest =>
    exact StatementSlot.matchStep (P := ChildVisit (.mk (.match_ x xs) s))
      ChildVisit.scrutinee (fun hit => ChildVisit.arm hit) edge rest gap


/-- Branches and matches can alternate at any depth. The arm step
uses source membership even if the checker inferred a later arm first. -/
def ThroughMatch (kind : ExprKind) : Prop :=
  Conditions.Form kind ∨ ∃ x xs, kind = .match_ x xs

theorem NameStep.matchesAt : NameStep ThroughMatch := by
  intro kind s i n c j fuel target err seen form path lt gap
  rcases form with branch | ⟨_,_,rfl⟩
  · exact NameStep.branches seen branch path lt gap
  exact ChildVisit.matchPath path lt gap

variable {p : _root_.Surface.Path} {args : List Arg} {fuel : Nat}

/-- The range key selects the first writer. Reconstruct its exact
interval before lifting an unwritten name through any intervening
operands, blocks, conditionals, scrutinees and arm bodies. -/
theorem ChildPath.boundMatchNames {u key adj}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j
      (.job (endpoint c key u) fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job (endpoint c key u) fuel
      (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    ∃ d b z v, EndpointRun (endpoint c key u) key e d b z v ∧
      (Vacant e p.span b z ∧ BodyLimits.resolved (endpoint c key u) p.span ≠ none ∨
        ∃ k f x, k ≤ i ∧ j < k ∧ ¬ NameOperand x.k ∧ ¬ ThroughMatch x.k ∧ NameInput x ∧
          (∀ {pos}, Unwritten (endpoint c key u) x pos → Vacant e pos b z) ∧
          ChildPath k (.job (endpoint c key u) f (.value x)) j
            (.job (endpoint c key u) fuel (.value (.mk (.call (.mk (.path p) sp) args) s)))) :=
  path.boundNamesThrough NameStep.matchesAt hc selected stored gap

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
