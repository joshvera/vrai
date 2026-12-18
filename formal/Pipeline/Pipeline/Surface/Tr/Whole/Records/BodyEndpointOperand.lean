import Pipeline.Surface.Tr.Whole.Records.BodyEndpointNamed
import Pipeline.Surface.Tr.Whole.Records.BodyNameMember

/-! F0019, #440. Lift an unwritten call name from an operand to
the endpoint that contains it. Siblings can change the type history
after the call. Only resolution and declaration frames are needed. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx RequestRoots roots)
open NamedDispatch

variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {b a z t : St} {v : V} {p : _root_.Surface.Path} {s sp loc pos : Span} {args : List Arg}
  {w : Option Check.Ty} {e x y : Expr} {d i n j : Nat} {err : BodyLimits.Problem} {leaf : Child}

theorem NamedDispatch.Implicit.vacant
    (implicitCall : Implicit p args w s d b a)
    (run : ValueRun (d+2) b (.mk (.call (.mk (.path p) sp) args) s) w z)
    (body : (Check.exprBodyAt (d+2) (.mk (.call (.mk (.path p) sp) args) s) w).run b =
      .ok (v,a)) : Vacant (.mk (.call (.mk (.path p) sp) args) s) p.span b z := by
  apply Vacant.arguments
  intro k clean h
  apply finishName run body
  cases implicitCall with
  | rational first scalar _ checked =>
    cases first
    exact ((Slots.step d).callArgsAt _ _ _ _ clean ((Slots.Safe.scalarType? _) h scalar).1 checked).1
  | @inferred _ _ _ _ id x _ scalar _ check single checked =>
    subst args
    have start := ((Slots.Safe.positional _ clean) ((Slots.Safe.scalarType? _) h scalar).1 check).1
    exact ((Slots.step d).exprAt _ _ (clean (.mk id x) List.mem_cons_self) start checked).1

/-- The child check can end before the enclosing endpoint. Keep that
outer exit fixed as we move through inference and later siblings. -/
def Unwritten (c : ScanCx) (e : Expr) (pos : Span) : Prop :=
  ∀ {d b w z t}, ValueRun d b e w z → Index.Good (Index.extent b) w →
    EndpointRegion c c.st b t → Pass.During z t → Vacant e pos b z

theorem Unwritten.child (inner : Unwritten c x pos) (visit : ChildVisit e x) :
    Unwritten c e pos := by
  intro d b w z t run good reg post
  obtain ⟨_,_,_,_,part,dest,hit⟩ := visit.value run reg.valid good
  exact part.names (inner hit dest (reg.after part.types.pre part.types.owner part.types.valid)
    (part.types.post.trans post))

theorem Unwritten.call
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (bad : (Requirements.forValue c n s (.call (.mk (.path p) sp) args)).issue loc .missingRecord) :
    Unwritten c (.mk (.call (.mk (.path p) sp) args) s) p.span := by
  intro d b w z t run good reg post
  obtain ⟨clean,plain,gap⟩ := Requirements.callReady (p := p)
    (x := .mk (.path p) sp) (.inl ⟨_,rfl⟩) bad
  obtain ⟨v,a,body,_⟩ := run.body
  have call := body
  cases d with
  | zero => rw [Check.exprBodyAt] at call; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at call
    dsimp only [Expr.k] at call
    cases d with
    | zero => rw [Check.callExprAt] at call; contradiction
    | succ =>
      rcases classifyAt call reg.valid good plain with builtin | write
      · exact builtin.vacant run body
      exact (reg.callGapThrough post run body hc selected clean write gap).elim

def NameOperand (kind : ExprKind) : Prop :=
  ValueOperands.Form kind ∨ (∃ l r, kind = .binary .in_ l r) ∨
    ∃ lit : CollectionLiteral, kind = lit.kind

theorem NameOperand.step {kind}
    (form : NameOperand kind)
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf)
    (lt : j < i) (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ ChildVisit (.mk kind s) y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  rcases form with simple | ⟨_,_,rfl⟩ | ⟨lit,rfl⟩
  · exact ChildVisit.operand simple path gap
  · exact StatementSlot.memberDescent ChildVisit.membership.1 ChildVisit.membership.2
      (fun hit => ⟨hit.trans ChildVisit.range.1,hit.trans ChildVisit.range.2⟩)
      (fun form mem hit => hit.trans (ChildVisit.item form mem)) path gap
  cases path with
  | here => exact (Nat.lt_irrefl _ lt).elim
  | down edge rest =>
    obtain ⟨rfl,entry⟩ := CollectionLiteral.next edge
    obtain ⟨_,_,_,form,hit,tail⟩ := entry.position rest gap
    exact ⟨_,_,_,Nat.lt_succ_self _,ChildVisit.item form hit,tail⟩

/-- Stop at the first non-operand, keeping the same failing leaf.
When the path ends at an ordinary call, lift its unwritten name all
the way back through the actual checker order. -/
theorem ChildPath.operandVisits {fuel}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value e)) j
      (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    Unwritten c e p.span ∨
      ∃ k f x, k ≤ i ∧ j < k ∧ ¬ NameOperand x.k ∧
        (x = e ∨ ChildVisit e x) ∧
        ChildPath k (.job c f (.value x)) j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))) := by
  induction i using Nat.strongRecOn generalizing e n with
  | ind i ih =>
    by_cases lt : j < i
    · obtain ⟨kind,atSite⟩ := e
      by_cases form : NameOperand kind
      · obtain ⟨_,_,_,less,visit,rest⟩ := NameOperand.step form path lt gap
        rcases ih _ less rest with done | ⟨k,f,x,le,low,stop,lift,tail⟩
        · exact .inl (done.child visit)
        exact .inr ⟨k,f,x,Nat.le_trans le (Nat.le_of_lt less),low,stop,
          lift.elim (fun eq => .inr (eq ▸ visit)) (fun inner => .inr (visit.trans inner)),tail⟩
      exact .inr ⟨i,n,.mk kind atSite,Nat.le_refl _,lt,form,.inl rfl,path⟩
    cases path with
    | here =>
      obtain ⟨_,_,issue⟩ := gap.compoundIssue .call
      exact .inl (Unwritten.call hc selected issue)
    | down edge rest =>
      have step : ∀ {i j x y}, ChildEdge i (.job c n (.value x)) j y → j < i := by
        intro _ _ _ _ h
        cases h <;> simp
      exact (lt (Nat.lt_of_le_of_lt rest.depthLE (step edge))).elim

theorem ChildPath.operandNames {fuel}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value e)) j
      (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    Unwritten c e p.span ∨
      ∃ k f x, k ≤ i ∧ j < k ∧ ¬ NameOperand x.k ∧
        (∀ {pos}, Unwritten c x pos → Unwritten c e pos) ∧
        ChildPath k (.job c f (.value x)) j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))) := by
  rcases path.operandVisits hc selected gap with done | ⟨k,f,x,le,lt,stop,visit,tail⟩
  · exact .inl done
  refine .inr ⟨k,f,x,le,lt,stop,?_,tail⟩
  rcases visit with rfl | child
  · exact fun site => site
  exact fun site => Unwritten.child site child

theorem Unwritten.writer {key}
    (site : Unwritten c e pos) (run : EndpointRun c key e d b z v)
    (selected : roots c.st = .ok rs) : Vacant e pos b z := by
  obtain ⟨_,hit⟩ := ValueRun.full run.checked
  exact site hit (Index.Good.some (Index.Nominal.scalar trivial))
    (run.region (run.calls selected)) (.refl _)

theorem Frontier.namedRead {fuel}
    (gap : Frontier err j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    BodyLimits.resolved c p.span ≠ none := by
  obtain ⟨_,_,issue⟩ := gap.compoundIssue .call
  obtain ⟨_,_,missing⟩ := Requirements.callReady (p := p)
    (x := .mk (.path p) sp) (.inl ⟨_,rfl⟩) issue
  intro absent
  cases missing with
  | invoke fn => exact nomatch absent.symm.trans fn
  | ctor row => exact nomatch absent.symm.trans row

/-- Apply the lift to the first writer, even when a different caller
triggered this bound scan. The vacancy and the contradictory lookup
refer to the path span, not the call's expression span. -/
theorem ChildPath.boundOperandNames {u key adj fuel}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j
      (.job (endpoint c key u) fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job (endpoint c key u) fuel
      (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    ∃ d b z v, EndpointRun (endpoint c key u) key e d b z v ∧
      (Vacant e p.span b z ∧ BodyLimits.resolved (endpoint c key u) p.span ≠ none ∨
        ∃ k f x, k ≤ i ∧ j < k ∧ ¬ NameOperand x.k ∧
          (∀ {pos}, Unwritten (endpoint c key u) x pos → Vacant e pos b z) ∧
          ChildPath k (.job (endpoint c key u) f (.value x)) j
            (.job (endpoint c key u) fuel (.value (.mk (.call (.mk (.path p) sp) args) s)))) := by
  obtain ⟨_,_,_,_,writer⟩ := path.endpointRun hc stored gap
  refine ⟨_,_,_,_,writer,?_⟩
  rcases path.operandNames (c := endpoint c key u) hc selected gap with site | ⟨k,f,x,le,lt,stop,lift,tail⟩
  · exact .inl ⟨site.writer writer selected,gap.namedRead⟩
  exact .inr ⟨k,f,x,le,lt,stop,fun site => Unwritten.writer (lift site) writer selected,tail⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
