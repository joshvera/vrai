import Pipeline.Surface.Tr.Whole.Records.BodyEndpointRecordNames
import Pipeline.Surface.Tr.Whole.Records.BodyNameField

/-! F0019, #440. A field or method can enter a body with a new
recording owner. Only the receiver and actuals transport an unwritten
name back through the member access. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface NamedDispatch
open BodyLimits (ScanCx RequestRoots roots)
open StatementSlot (BlockTarget)

variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {e x : Expr} {s sp : Span} {kind : ExprKind} {f : Ident} {args : List Arg}
  {n i j k : Nat} {err : BodyLimits.Problem} {child leaf : Child}

theorem NamedDispatch.fieldInput
    (edge : ChildEdge i (.job c n (.value (.mk (.field x f) s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    i = k+1 ∧ CallInput c (.mk (.field x f) s) k child j leaf := by
  obtain ⟨rfl,step⟩ := FieldVisit.edgeOf edge
  refine ⟨rfl,?_⟩
  cases step with
  | direct =>
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact .inr ⟨_,_,ChildVisit.field,tail⟩
  | receiver => exact .inr ⟨_,_,ChildVisit.field,path⟩
  | body _ target => exact .inl (.body target)

/-- These are all the value forms with a remaining child edge.
The two kinds of path can switch to a constant initializer. -/
inductive AfterReceivers : ExprKind → Prop where
  | path : AfterReceivers (.path p)
  | generic : AfterReceivers (.genericPath p ts member)
  | call : AfterReceivers (.call fn as)
  | setOf : AfterReceivers (.setOf y bs filter)
  | seqOf : AfterReceivers (.seqOf y bs filter)
  | mapOf : AfterReceivers (.mapOf key value bs)
  | quant : AfterReceivers (.quant q bs body)

theorem receiverInput (other : ¬ NameOperand kind) (later : ¬ ThroughRecord kind)
    (edge : ChildEdge i (.job c n (.value (.mk kind s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    i = k+1 ∧ (AfterReceivers kind ∨ CallInput c (.mk kind s) k child j leaf) := by
  have depth : i = k+1 := by cases edge <;> rfl
  refine ⟨depth,?_⟩
  cases edge with
  | operand form _ => exact (other (.inl form)).elim
  | member => exact (other (.inr (.inl ⟨_,_,rfl⟩))).elim
  | entry => exact (other (.inr (.inr ⟨_,rfl⟩))).elim
  | record => exact (later (.inr ⟨_,_,_,_,rfl⟩)).elim
  | branch step =>
    apply False.elim
    apply later
    cases step with
    | block => exact .inl (.inl .block)
    | test | yes | no => exact .inl (.inl .branch)
    | scrutinee | selected => exact .inl (.inr ⟨_,_,rfl⟩)
  | path form _ => cases form <;> exact .inl (by constructor)
  | compound form need same =>
    cases form with
    | method => exact .inr (methodInput (.compound .method need same) path gap).2
    | field => exact .inr (fieldInput (.compound .field need same) path gap).2
    | call | setOf | seqOf | mapOf | quant => exact .inl (by constructor)

variable {p : _root_.Surface.Path} {fuel : Nat}

/-- Keep the exact edge for the next family. If a member invokes a
body, the child keeps its own context and the original failing leaf. -/
inductive ReceiverExit (c : ScanCx) (e : Expr) (cap j : Nat) (leaf : Child) (pos : Span) : Prop where
  | unwritten (site : Unwritten c e pos)
  | callee {k : Nat} {child : Child} (lt : k < cap) (body : BlockTarget c.st child)
      (rest : ChildPath k child j leaf)
  | pending {n k : Nat} {x : Expr} {child : Child} (lt : k < cap) (form : AfterReceivers x.k)
      (input : NameInput x) (via : x = e ∨ ChildVisit e x)
      (edge : ChildEdge (k+1) (.job c n (.value x)) k child)
      (rest : ChildPath k child j leaf)

theorem ChildPath.receiverNames (seen : NameInput e)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value e)) j
      (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    ReceiverExit c e i j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))) p.span := by
  let target := Child.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))
  suffices walk : ∀ {t x m}, t ≤ i → NameInput x →
      (x = e ∨ ChildVisit e x) →
      ChildPath t (.job c m (.value x)) j target → ReceiverExit c e i j target p.span from
    walk (Nat.le_refl _) seen (.inl rfl) path
  intro t x v upper input prior trail
  induction t using Nat.strongRecOn generalizing x v with
  | ind t ih =>
    rcases trail.namesThrough NameStep.records input hc selected gap with
      done | ⟨a,f,⟨kind,loc⟩,le,lt,other,later,atInput,via,tail⟩
    · rcases prior with rfl | visit
      · exact .unwritten done
      exact .unwritten (done.child visit)
    have up : Expr.mk kind loc = e ∨ ChildVisit e (.mk kind loc) := by
      rcases prior with rfl | pre
      · exact via
      rcases via with rfl | child
      · exact .inr pre
      exact .inr (pre.trans child)
    cases tail with
    | here => exact (Nat.lt_irrefl _ lt).elim
    | down edge rest =>
      obtain ⟨rfl,pending | body | ⟨_,_,visit,more⟩⟩ := receiverInput other later edge rest gap
      · exact .pending (Nat.lt_of_succ_le (Nat.le_trans le upper)) pending atInput up edge rest
      · exact .callee (Nat.lt_of_succ_le (Nat.le_trans le upper)) body rest
      refine ih _ (Nat.lt_of_succ_le le) (Nat.le_of_succ_le (Nat.le_trans le upper))
        (atInput.child visit) (.inr ?_) more
      rcases up with rfl | pre
      · exact visit
      exact pre.trans visit

/-- A member body leaves the endpoint. For a caller-side visit,
only the first writer of the stored bound can supply the vacancy. -/
theorem ChildPath.boundReceiverNames {u key adj}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j
      (.job (endpoint c key u) fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job (endpoint c key u) fuel
      (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    let a := endpoint c key u
    let target := Child.job a fuel (.value (.mk (.call (.mk (.path p) sp) args) s))
    ∃ d b z v, EndpointRun a key e d b z v ∧
      ((Vacant e p.span b z ∧ BodyLimits.resolved a p.span ≠ none) ∨
       (∃ k child, k < i ∧ BlockTarget a.st child ∧ ChildPath k child j target) ∨
       ∃ f x k child, k < i ∧ AfterReceivers x.k ∧ NameInput x ∧
         (∀ {pos}, Unwritten a x pos → Vacant e pos b z) ∧
         ChildEdge (k+1) (.job a f (.value x)) k child ∧ ChildPath k child j target) := by
  obtain ⟨_,_,_,_,writer⟩ := path.endpointRun hc stored gap
  obtain ⟨_,run⟩ := ValueRun.full writer.checked
  have input := NameInput.ofRun run writer.valid
    (BodyHistory.Index.Good.some (BodyHistory.Index.Nominal.scalar trivial))
  refine ⟨_,_,_,_,writer,?_⟩
  cases path.receiverNames (c := endpoint c key u) input hc selected gap with
  | unwritten site => exact .inl ⟨site.writer writer selected,gap.namedRead⟩
  | callee lt body rest => exact .inr (.inl ⟨_,_,lt,body,rest⟩)
  | pending lt form hit via edge rest =>
    refine .inr (.inr ⟨_,_,_,_,lt,form,hit,?_,edge,rest⟩)
    intro pos site
    rcases via with rfl | visit
    · exact site.writer writer selected
    exact Unwritten.writer (site.child visit) writer selected

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
