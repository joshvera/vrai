import Pipeline.Surface.Tr.Whole.Records.BodyCompound
import Pipeline.Surface.Tr.Whole.Records.BodyMapSlots

/-! F0019, #440. A domain visit follows the expression written in the
binder, an element of a sequence literal, or a type's range endpoint.
Preserve the endpoint's declaring context and the actual probe fuel. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Requirements
open _root_.Surface
open BodyLimits (ScanCx Mode)

variable {c : ScanCx} {n : Nat} {s : Span} {bs : List Binder} {mode : Mode}

inductive DomainChild (c : ScanCx) (bs : List Binder) : Child → Prop where
  | value (hit : Binder.mk p (.in_ e) sp ∈ bs) :
      DomainChild c bs (.job c fuel (.value e))
  | item (hit : Binder.mk p (.in_ (.mk (.seq xs) pos)) sp ∈ bs) (member : e ∈ xs) :
      DomainChild c bs (.job c fuel (.value e))
  | bound (hit : Binder.mk p dom sp ∈ bs)
      (read : c.patTyRec c.unit p.sp = some t)
      (probe : (key,fuel) ∈ (Sizing.ofType c budgetLeft step t).targets)
      (stored : c.st.boundExprs.get? key = some (e,u,adj)) :
      DomainChild c bs (.job (endpoint c key u) fuel (.value e))

private theorem sizeChildren {p dom step t}
    (hit : Binder.mk p dom s ∈ bs) (read : c.patTyRec c.unit p.sp = some t) :
    Routes (DomainChild c bs) ((inputs c).size s n step t) := by
  rintro _ ⟨_,_,_,_,_,probe,stored,rfl⟩
  exact .bound hit read probe stored

theorem domainChildren : Routes (DomainChild c bs) (domains (inputs c) n mode bs) := by
  unfold domains
  apply Routes.bind
  case right => rintro ⟨_|_,_⟩ <;> exact Routes.pure
  apply Routes.loop
  rintro ⟨⟨p,dom,s⟩,i⟩ ix _
  have hit : Binder.mk p dom s ∈ bs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp ix)
  dsimp only
  refine Routes.bind Routes.pay ?_
  intro _
  refine Routes.branch Routes.stopped ?_
  refine Routes.bind (fun _ h => False.elim h) ?_
  intro _
  split
  case h_2 => exact Routes.stopped
  rename_i t read
  refine Routes.bind Routes.check ?_
  intro _
  apply Routes.branch
  case' yes => refine Routes.bind (fun _ h => False.elim h) ?_; intro _
  all_goals
    cases dom
    case type => exact Routes.bind (sizeChildren hit read) (fun _ => Routes.branch Routes.pure Routes.pure)
    rename_i e
    dsimp only
    split
    case' h_1 =>
      refine Routes.branch Routes.stopped ?_
      apply Routes.branch
      · split
        case h_2 => exact Routes.stopped
        rename_i xs eq
        cases e
        cases eq
        refine Routes.branch Routes.pure ?_
        apply Routes.bind
        · apply Routes.loop
          exact fun _ mem _ => Routes.bind (Routes.ask (.item hit mem)) (fun _ => Routes.pure)
        exact fun _ => Routes.pure
    all_goals
      refine Routes.bind (Routes.ask (.value hit)) ?_
      intro _
      apply Routes.branch
      case' yes =>
        apply Routes.bind
        · unfold discard
          exact Routes.bind (sizeChildren hit read) (fun _ => Routes.pure)
        intro _
      all_goals
        apply Routes.branch
        · split <;> first | exact Routes.stopped | exact Routes.pure
        exact Routes.pure

/-- The only child outside the lexical scope of a binder is the
expression stored for a type bound. -/
inductive BinderChild (c : ScanCx) (root : Expr) : Child → Prop where
  | value (hit : BinderVisit.CheckedPart root (.expr e)) :
      BinderChild c root (.job c fuel (.value e))
  | item (hit : BinderVisit.CheckedPart root (.expr (.mk (.seq xs) pos))) (member : e ∈ xs) :
      BinderChild c root (.job c fuel (.value e))
  | expected (hit : BinderVisit.CheckedPart root (.expr e)) :
      BinderChild c root (.expected c fuel e)
  | block (hit : BinderVisit.CheckedPart root (.block b)) :
      BinderChild c root (.job c fuel (.block false b))
  | bound (stored : c.st.boundExprs.get? key = some (e,u,adj)) :
      BinderChild c root (.job (endpoint c key u) fuel (.value e))

theorem domainRecorded {root} (ok : BinderVisit.Domains root bs) :
    Routes (BinderChild c root) (domains (inputs c) n mode bs) := by
  intro child edge
  cases domainChildren edge with
  | value hit => exact .value (ok hit)
  | item hit member => exact .item (ok hit) member
  | bound _ _ _ stored => exact .bound stored

theorem projectChildren {seq x filter} :
    Routes (BinderChild c (.mk (BinderVisit.collect seq x bs filter) s))
      (project (inputs c) n s seq x bs filter) := by
  obtain ⟨ds,body,keep⟩ := BinderVisit.collection (seq := seq) (e := x) (bs := bs) (g := filter) (s := s)
  unfold project
  refine Routes.branch Routes.stopped ?_
  refine Routes.bind (domainRecorded ds) ?_
  intro _
  apply Routes.branch
  · refine Routes.bind (Routes.ask (.expected body)) ?_
    intro _
    cases filter
    · exact Routes.pure
    exact Routes.ask (.expected (keep _ rfl))
  exact Routes.pure

theorem mapChildren {key x} :
    Routes (BinderChild c (.mk (.mapOf key x bs) s)) (mapOf (inputs c) n key x bs) := by
  obtain ⟨ds,body,keyed⟩ := BinderVisit.map (key := key) (e := x) (bs := bs) (s := s)
  unfold mapOf
  refine Routes.branch ?_ Routes.stopped
  split
  · rename_i xs tuple
    exact Routes.bind (domainRecorded ds) (fun _ =>
      Routes.bind (Routes.ask (.expected (keyed xs tuple))) (fun _ => Routes.ask (.expected body)))
  exact Routes.bind (domainRecorded ds) (fun _ => Routes.ask (.expected body))

theorem quantChildren {q b} :
    Routes (BinderChild c (.mk (.quant q bs b) s)) (quantify (inputs c) n s q bs b) := by
  obtain ⟨ds,body⟩ := BinderVisit.quantified (q := q) (bs := bs) (body := b) (s := s)
  cases q
  all_goals first
    | exact Routes.bind (domainRecorded ds) (fun _ => Routes.ask (.block body))
    | exact Routes.branch (Routes.bind (domainRecorded ds) (fun _ => Routes.ask (.block body))) Routes.stopped

/-- Once calls and field access are dispatched, the remaining
compound edges are exactly the binder forms. -/
theorem binderChild {kind child} (form : CompoundForm kind)
    (need : (forValue c n s kind).needs child)
    (field : ¬ ∃ x f, kind = .field x f)
    (method : ¬ ∃ x f args, kind = .method x f args)
    (call : ¬ ∃ x args, kind = .call x args) :
    BinderChild c (.mk kind s) child := by
  cases form with
  | method => exact False.elim (method ⟨_,_,_,rfl⟩)
  | call => exact False.elim (call ⟨_,_,rfl⟩)
  | field => exact False.elim (field ⟨_,_,rfl⟩)
  | setOf => exact projectChildren (seq := false) need
  | seqOf => exact projectChildren (seq := true) need
  | mapOf => exact mapChildren need
  | quant => exact quantChildren need

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Requirements
