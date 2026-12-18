import Pipeline.Surface.Tr.Whole.Records.BodyEndpointRoute

/-! F0019, #440. Follow a diagnostic name through the actual child
edges. A local visit can spend only a name present in its parent.
Calls and constants restart in their own source units. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx Problem roots RequestRoots)

variable {c : ScanCx} {err : Problem} {n : Nat} {child : Child}
  {x y : Expr} {kind : ExprKind} {s : Span}

private abbrev focus (err : Problem) (c : ScanCx) :=
  (ordinaryName err.unit err.span).home c.unit

theorem BranchChild.away (edge : BranchChild c n kind child)
    (good : Good (focus err c) kind) : child.away err := by
  cases edge with
  | block => exact good.takeExprKind_block
  | test => exact good.takeExprKind_if_.1
  | yes => exact good.takeExprKind_if_.2.1
  | no => exact good.takeExprKind_if_.2.2 _ rfl
  | scrutinee => exact good.takeExprKind_match_.1
  | selected _ reach =>
    obtain ⟨_,_,mem⟩ := reach.source
    exact (good.takeExprKind_match_.2 _ mem).takeArm_mk

theorem CollectionLiteral.Entry.away {lit} (edge : CollectionLiteral.Entry c n lit child)
    (good : Good (focus err c) lit.kind) : child.away err := by
  cases edge with
  | @item x i shape xs hit =>
    cases shape with
    | tuple => exact (good.takeExprKind_tuple.zipIdx _ hit).1
    | set => exact (good.takeExprKind_set.zipIdx _ hit).1
    | seq => exact (good.takeExprKind_seq.zipIdx _ hit).1
  | key hit => exact (good.takeExprKind_map.zipIdx _ hit).1.1
  | value hit => exact (good.takeExprKind_map.zipIdx _ hit).1.2

theorem RecordVisit.Edge.away {p rows base ts}
    (edge : RecordVisit.Edge c n s p rows base child)
    (good : Good (focus err c) (ExprKind.struct p ts rows base)) : child.away err := by
  cases edge with
  | field _ _ mem row =>
    cases row
    exact (good.takeExprKind_struct.2.2.1 _ mem).fieldRow _ rfl
  | spread => exact good.takeExprKind_struct.2.2.2 _ rfl

namespace ValueOperands

private theorem inputAway {typed} (good : Good (focus err c) x) :
    (input c typed n x).away err := by
  unfold input
  split <;> exact good

private theorem pairAway {typed} (edge : Edge c (.two typed n x y) child)
    (good : Good (focus err c) x ∧ Good (focus err c) y) : child.away err := by
  cases edge with
  | left => exact inputAway good.1
  | right => exact good.2

theorem Edge.away (form : Form kind) (edge : Edge c (plan c n kind) child)
    (good : Good (focus err c) kind) : child.away err := by
  cases form with
  | digits => cases edge
  | projection => cases edge; exact inputAway good.takeExprKind_component
  | index => exact pairAway edge good.takeExprKind_index
  | range => exact pairAway edge good.takeExprKind_range
  | unary =>
    rename_i op _
    cases op with
    | not => cases edge; exact good.takeExprKind_unary
    | neg =>
      simp only [plan] at edge
      split at edge <;> cases edge <;> exact inputAway good.takeExprKind_unary
  | binary =>
    simp only [plan] at edge
    split at edge <;> exact pairAway edge good.takeExprKind_binary

end ValueOperands

theorem MemberVisit.Edge.away (edge : MemberVisit.Edge c n x (MemberVisit.right c x y) child)
    (good : Good (focus err c) x ∧ Good (focus err c) y) : child.away err := by
  unfold MemberVisit.right at edge
  split at edge
  · rename_i eq
    have rhs := good.2.ofExpr
    rw [eq] at rhs
    cases edge with
    | left => exact good.1
    | lower => exact rhs.takeExprKind_range.1
    | upper => exact rhs.takeExprKind_range.2
  split at edge
  · split at edge
    · rename_i eq
      have rhs := good.2.ofExpr
      rw [eq] at rhs
      cases edge with
      | left => exact good.1
      | entry e => exact e.away rhs
    cases edge with
    | left => exact good.1
    | operand => exact ValueOperands.inputAway good.2
  cases edge with
  | left => exact good.1
  | operand => exact ValueOperands.inputAway good.2

open BodyLimits.Failure (Maps draw?)

private theorem pickedAway {keys vals} (shape : Maps x keys vals)
    (edge : PickChild c n keys vals child) (good : Good (focus err c) x) : child.away err := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := shape
  have args := good.ofMk.takeExprKind_call.2
  cases edge with
  | keys => exact (args _ List.mem_cons_self).takeArg_mk
  | vals | last => exact (args _ (List.mem_cons_of_mem _ List.mem_cons_self)).takeArg_mk

private theorem drawAway {dom} (draw : draw? x = some dom) (good : Good (focus err c) x) :
    Good (focus err c) dom := by
  unfold draw? at draw
  split at draw <;> try contradiction
  rename_i eq
  split at draw <;> try contradiction
  cases draw
  have atCall := good.ofExpr
  rw [eq] at atCall
  exact (atCall.takeExprKind_call.2 _ List.mem_cons_self).takeArg_mk

theorem Requirements.StatementPlan.away {step stmt req}
    (plan : StatementPlan c n step stmt req) (need : req.needs child)
    (good : Good (focus err c) stmt) : child.away err := by
  cases plan with
  | guard => cases need; exact good.takeStmt_require
  | tested =>
    rcases need with rfl | ⟨_,_,bad⟩
    · exact good.takeStmt_requireLet
    unfold observed at bad
    split at bad <;> exact False.elim bad
  | rejected => exact False.elim need
  | let_ _ _ how =>
    have rhs := good.takeStmt_let_.2
    cases how with
    | plain =>
      rcases need with rfl | ⟨_,_,bad⟩
      · unfold input
        split
        · split <;> exact rhs
        exact rhs
      split at bad
      · unfold observed at bad
        split at bad <;> exact False.elim bad
      exact False.elim bad
    | draw hit => cases need; exact drawAway hit rhs
    | action =>
      rcases need with bad | ⟨_,_,rfl⟩
      · exact False.elim bad
      exact rhs
    | maps hit shape => exact pickedAway shape need (drawAway hit rhs)

/-- Only a type-domain visit can leave the current syntax tree
without a separately checked callable or constant assignment. -/
inductive StoredChild (st : Check.St) : Child → Prop where
  | bound {a : ScanCx} (state : a.st = st)
      (hit : st.boundExprs.get? key = some (e,u,adj)) :
      StoredChild st (.job (endpoint a key u) fuel (.value e))

theorem ControlChild.away (edge : ControlChild c n x child)
    (good : Good (focus err c) x) : child.away err ∨ StoredChild c.st child := by
  cases edge with
  | block => exact .inl good.ofMk.takeExprKind_block
  | fallback => exact .inl good
  | condition => exact .inl good.ofMk.takeExprKind_if_.1
  | yes => exact .inl good.ofMk.takeExprKind_if_.2.1
  | no => exact .inl (good.ofMk.takeExprKind_if_.2.2 _ rfl)
  | scrutinee => exact .inl good.ofMk.takeExprKind_match_.1
  | selected _ reach =>
    obtain ⟨_,_,mem⟩ := reach.source
    exact .inl (good.ofMk.takeExprKind_match_.2 _ mem).takeArm_mk
  | domain => exact .inl good.ofMk.takeExprKind_random.1
  | outcome => exact .inl good.ofMk.takeExprKind_random.2
  | pick hit shape edge =>
    cases shape with
    | draw _ maps =>
      have binder := (good.ofMk.takeExprKind_any.1.zipIdx _ hit).1
      exact .inl (pickedAway maps edge binder.takeBinder_mk.2.takeDomain_in_)
  | domainValue hit =>
    have binder := (good.ofMk.takeExprKind_any.1.zipIdx _ hit).1
    exact .inl binder.takeBinder_mk.2.takeDomain_in_
  | rangeValue _ _ _ stored => exact .inr (.bound rfl stored)
  | choice => exact .inl good.ofMk.takeExprKind_any.2.takeAnyBody_block
  | arm mem => exact .inl (good.ofMk.takeExprKind_any.2.takeAnyBody_arms _ mem)

namespace Requirements

private abbrev LocalOrBound (err : Problem) (c : ScanCx) (x : Child) :=
  x.away err ∨ StoredChild c.st x

private theorem domainsAway {bs : List Binder} {mode : BodyLimits.Mode} (good : Good (focus err c) bs) :
    Routes (LocalOrBound err c) (domains (inputs c) n mode bs) := by
  intro child need
  cases domainChildren need with
  | value mem => exact .inl (good _ mem).takeBinder_mk.2.takeDomain_in_
  | item mem hit =>
    have seq := (good _ mem).takeBinder_mk.2.takeDomain_in_
    exact .inl (seq.ofMk.takeExprKind_seq _ hit)
  | bound _ _ _ stored => exact .inr (.bound rfl stored)

private theorem projectAway {bs : List Binder} {seq filter}
    (good : Good (focus err c) x ∧ Good (focus err c) bs ∧ Good (focus err c) (filter : Option Expr)) :
    Routes (LocalOrBound err c) (project (inputs c) n s seq x bs filter) := by
  unfold project
  refine Routes.branch Routes.stopped (Routes.bind (domainsAway good.2.1) ?_)
  intro _
  apply Routes.branch
  · refine Routes.bind (Routes.ask (.inl good.1)) ?_
    intro _
    cases filter
    · exact Routes.pure
    exact Routes.ask (.inl (good.2.2 _ rfl))
  exact Routes.pure

private theorem mapAway {bs : List Binder}
    (good : Good (focus err c) x ∧ Good (focus err c) y ∧ Good (focus err c) bs) :
    Routes (LocalOrBound err c) (mapOf (inputs c) n x y bs) := by
  unfold mapOf
  refine Routes.branch ?_ Routes.stopped
  split
  · exact Routes.bind (domainsAway good.2.2) (fun _ =>
      Routes.bind (Routes.ask (.inl good.1)) (fun _ => Routes.ask (.inl good.2.1)))
  exact Routes.bind (domainsAway good.2.2) (fun _ => Routes.ask (.inl good.2.1))

private theorem quantAway {bs : List Binder} {q} {b : _root_.Surface.Block}
    (good : Good (focus err c) bs ∧ Good (focus err c) b) :
    Routes (LocalOrBound err c) (quantify (inputs c) n s q bs b) := by
  cases q
  all_goals first
    | exact Routes.bind (domainsAway good.1) (fun _ => Routes.ask (.inl good.2))
    | exact Routes.branch (Routes.bind (domainsAway good.1)
        (fun _ => Routes.ask (.inl good.2))) Routes.stopped

theorem Actual.away {args} (hit : Actual c args child)
    (good : Good (focus err c) args) : child.away err := by
  cases hit with
  | expected mem | argument mem => exact (good _ mem).takeArg_mk

end Requirements

variable {g : Graph} {m : String} {hist : History g m c.st} {rs : RequestRoots c.st}

theorem OutsideDispatch.compound (outside : OutsideDispatch hist err) (selected : roots c.st = .ok rs)
    (form : CompoundForm kind) (need : (Requirements.forValue c n s kind).needs child)
    (good : Good (focus err c) kind) : child.away err ∨ StoredChild c.st child := by
  cases form with
  | field =>
    left
    cases Requirements.fieldChildren need with
    | direct | receiver => exact good.takeExprKind_field.1
    | body _ target => exact outside.callee selected (.body target)
  | method =>
    left
    obtain ⟨recv,_,args⟩ := good.takeExprKind_method
    cases Requirements.methodChildren need with
    | receiver => exact recv
    | actual hit => exact hit.away args
    | body _ target => exact outside.callee selected (.body target)
    | lower eq _ =>
      have range := recv.ofExpr
      rw [eq] at range
      exact range.takeExprKind_range.1
    | upper eq _ =>
      have range := recv.ofExpr
      rw [eq] at range
      exact range.takeExprKind_range.2
  | call =>
    left
    have args := good.takeExprKind_call.2
    rcases Requirements.callInputs need with ⟨_,route⟩ | ⟨_,_,_,hit,rfl⟩
    · cases route with
      | actual hit => exact hit.away args
      | value hit => exact (args _ hit).takeArg_mk
      | body _ target => exact outside.callee selected (.body target)
    exact (args _ hit).takeArg_mk
  | setOf => exact Requirements.projectAway (s := s) (seq := false) good.takeExprKind_setOf need
  | seqOf => exact Requirements.projectAway (s := s) (seq := true) good.takeExprKind_seqOf need
  | mapOf => exact Requirements.mapAway good.takeExprKind_mapOf need
  | quant => exact Requirements.quantAway (s := s) good.takeExprKind_quant need

theorem OutsideDispatch.actionCall (outside : OutsideDispatch hist err) (selected : roots c.st = .ok rs)
    (edge : DispatchChild c n x child) (good : Good (focus err c) x) : child.away err := by
  cases edge with
  | value => exact good
  | inline form _ item sig source =>
    cases source with
    | receiver hit =>
      cases form with
      | function => contradiction
      | method => cases hit; exact good.ofMk.takeExprKind_method.1
    | argument hit =>
      have mem := (List.of_mem_zip (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit))).1
      cases form with
      | function => exact (good.ofMk.takeExprKind_call.2 _ mem).takeArg_mk
      | method => exact (good.ofMk.takeExprKind_method.2.2 _ mem).takeArg_mk
    | body => exact outside.callee selected (.body ⟨rfl,_,_,_,item,sig,rfl⟩)

variable {start leaf : Child} {i j : Nat}

/-- A step can only introduce a previously excluded name by reading
a stored bound. The constant case follows the assignment, not the
caller, and the step into a method uses its committed visit. -/
theorem ChildEdge.away {hist : History g m start.state} {rs : RequestRoots start.state}
    (edge : ChildEdge i start j child) (outside : OutsideDispatch hist err)
    (selected : roots start.state = .ok rs) (good : start.away err) :
    child.away err ∨ StoredChild start.state child := by
  cases edge with
  | call step => exact .inl (outside.actionCall selected step good)
  | control step => exact step.away good
  | branch step => exact .inl (step.away (Good.ofMk good))
  | entry step => exact .inl (step.away (Good.ofMk good))
  | operand form step => exact .inl (step.away form (Good.ofMk good))
  | member step => exact .inl (step.away (Good.ofMk good).takeExprKind_binary)
  | path _ step =>
    cases step with
    | constant _ found assigned _ => exact .inl (outside.assignment found assigned)
  | record step => exact .inl (step.away (Good.ofMk good))
  | compound form need _ => exact outside.compound selected form need (Good.ofMk good)
  | returned | argument | expected => exact .inl good
  | statement plan need _ =>
    have stmts := (Good.unwrapBlock good).1
    exact .inl (plan.away need (stmts _ (List.mem_append_right _ List.mem_cons_self)))
  | tail => split <;> exact .inl (Good.unwrapBlock good).2

variable {st : Check.St} {w : History g m st} {chosen : RequestRoots st}

theorem VisitStart.away (startAt : VisitStart chosen err i start)
    (outside : OutsideDispatch w err) (selected : roots st = .ok chosen)
    (init : st.callables.get? chosen.initial.key = some (.action [] chosen.state))
    (next : st.callables.get? chosen.next.key = some (.action [chosen.state] chosen.state)) :
    start.away err ∨ StoredChild st start := by
  cases startAt with
  | bound source => exact .inr (.bound rfl source.hit)
  | statement first body _ _ plan need _ =>
    have root := outside.root selected init next first.member
    rw [body] at root
    exact .inl (plan.away need (root.unwrapBlock.1 _ (List.mem_append_right _ List.mem_cons_self)))
  | tail first body _ =>
    have root := outside.root selected init next first.member
    rw [body] at root
    split <;> exact .inl root.unwrapBlock.2

/-- Walk backwards from the failing dispatch until the first stored
endpoint that spends its name. The suffix still ends at the original
leaf, even when several source changes occurred. -/
theorem ChildPath.dispatch (path : ChildPath i start j leaf)
    (outside : OutsideDispatch w err) (selected : roots st = .ok chosen)
    (same : start.state = st) (used : ¬ leaf.away err) :
    ¬ start.away err ∨ ∃ k bound, StoredChild st bound ∧ ¬ bound.away err ∧
      ChildPath k bound j leaf := by
  induction path with
  | here => exact .inl used
  | @down _ parent _ _ _ _ edge rest ih =>
    rcases ih (edge.state.trans same) used with spent | later
    · by_cases clear : parent.away err
      · subst st
        exact .inr ⟨_,_,(edge.away outside selected clear).resolve_left spent,spent,rest⟩
      exact .inl clear
    exact .inr later

theorem RemainingSite.boundPath (miss : RemainingSite g m st j leaf err) (p : Phases w)
    (selected : roots st = .ok chosen)
    (init : st.callables.get? chosen.initial.key = some (.action [] chosen.state))
    (next : st.callables.get? chosen.next.key = some (.action [chosen.state] chosen.state))
    (source : VisitStart chosen err i start) (path : ChildPath i start j leaf) :
    ∃ k bound, StoredChild st bound ∧ ¬ bound.away err ∧ ChildPath k bound j leaf := by
  obtain ⟨outside,used⟩ := miss.excluded p selected
  rcases path.dispatch outside selected source.origin.1 used with spent | later
  · exact ⟨_,_,(source.away outside selected init next).resolve_left spent,spent,path⟩
  exact later

open NamedDispatch.HeaderName (Nested)
open NamedDispatch.HeaderName.Lookup (Separate)
open BodyLimits.Occurrence (visit)

private theorem charged {u : Nat} {e : Expr}
    (used : ¬ Good ((ordinaryName err.unit err.span).home u) e) :
    u = err.unit ∧ ∀ d, ByRole.Cost err.span (visit d (.expr e)) 1 .resolution := by
  constructor
  · apply Classical.byContradiction
    intro different
    exact used (.inr fun live => (different live.1).elim)
  rintro (_ | d) a b run
  · contradiction
  apply Nat.lt_of_le_of_ne (ByRole.growsVisit (sp := err.span) (role := .resolution) a b run)
  exact fun same => used (.inr fun _ => ⟨d,a,b,run,same.symm⟩)

/-- The ordinary write interval refers to the same unit and span as
the diagnostic, even when its reader is in a specialization. -/
structure ModelWrite (p : Phases w) (err : Problem) : Prop where
  overlap : ¬ Separate st err.unit err.span
  written : let site := (err.unit,err.span.lo,err.span.hi)
    p.defined.resAt.get? site = none ∧
      ∃ name, p.lowered.resAt.get? site = some (.fn name) ∧
        st.resAt.get? site = some (.fn name) ∧ signature (st.callables.get? name) = none

theorem UnsignedRead.modelWrite {pos} (read : UnsignedRead c pos)
    (p : Phases hist) (selected : roots c.st = .ok rs) (address : Located c pos err) :
    ModelWrite p err := by
  obtain ⟨name,miss,_,_,hit,empty,created⟩ := read.origin p selected
  constructor
  · rw [address.unit,address.site]
    exact read.notSeparate hist.checked selected
  dsimp only
  rw [address.unit,address.site]
  exact ⟨empty,name,created,hit,miss⟩

theorem RemainingSite.modelWrite (miss : RemainingSite g m st j leaf err)
    (p : Phases w) (selected : roots st = .ok chosen) : ModelWrite p err := by
  cases miss with
  | name _ state _ _ _ _ address read _ _ =>
    subst st
    exact read.modelWrite p selected address
  | inherited state _ _ _ failure =>
    subst st
    exact failure.read.modelWrite p selected failure.address

/-- The same occurrence would be needed by a computed bound and by
model lowering. Preserve the original writer and the suffix of the path
rather than assuming every bound comes from a field declaration. -/
inductive BoundDispatch (g : Graph) (m : String) (st : Check.St) (err : Problem) : Prop where
  | entry {w : History g m st} {a : ScanCx} {k j fuel key adj leaf d b z v} {e : Expr}
      (p : Phases w) (state : a.st = st) (write : ModelWrite p err)
      (stored : st.boundExprs.get? key = some (e,err.unit,adj))
      (writer : EndpointRun (endpoint a key err.unit) key e d b z v)
      (cost : ∀ depth, ByRole.Cost err.span (visit depth (.expr e)) 1 .resolution)
      (path : ChildPath k (.job (endpoint a key err.unit) fuel (.value e)) j leaf)
      (gap : Frontier err j leaf) (miss : RemainingSite g m st j leaf err) :
      BoundDispatch g m st err

theorem RemainingSite.boundDispatch (miss : RemainingSite g m st j leaf err)
    (p : Phases w) (selected : roots st = .ok chosen)
    (init : st.callables.get? chosen.initial.key = some (.action [] chosen.state))
    (next : st.callables.get? chosen.next.key = some (.action [chosen.state] chosen.state))
    (source : VisitStart chosen err i start) (path : ChildPath i start j leaf)
    (gap : Frontier err j leaf) : BoundDispatch g m st err := by
  obtain ⟨_,_,bound,used,tail⟩ := miss.boundPath p selected init next source path
  cases bound with
  | @bound key e u adj fuel a state hit =>
    subst st
    obtain ⟨unit,paid⟩ := charged (err := err) (u := u) (e := e) used
    subst u
    obtain ⟨_,_,_,_,writer⟩ := tail.endpointRun w.checked hit gap
    exact .entry p rfl (miss.modelWrite p selected) hit writer paid tail gap miss

/-- Either endpoint of a range nested in a declaration already has
its own resolution occurrence, including in generic impl arguments. -/
theorem ModelWrite.notDeclaration {p : Phases w} {te lo hi inc outer}
    (write : ModelWrite p err) (selected : roots st = .ok chosen)
    (source : DeclarationType st err.unit te)
    (inside : Nested (.mk (.range lo hi inc) outer) te)
    (side : x = lo ∨ x = hi)
    (cost : ∀ d, ByRole.Cost err.span (visit d (.expr x)) 1 .resolution) : False := by
  obtain ⟨_,_⟩ := x
  exact write.overlap (source.separate w selected (inside.cost side cost checkDepth))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
