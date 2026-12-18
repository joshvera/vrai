import Pipeline.Surface.Tr.Whole.Records.BodyEndpointCallNames
import Pipeline.Surface.Tr.Whole.Records.BodyNameBinder

/-! F0019, #440. Lift the name through every value child of the
endpoint writer. A new declaration or a stored type-domain bound
has its own checker interval. Keep the path to the same failure. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface NamedDispatch BodyHistory
open BodyLimits (ScanCx RequestRoots roots)
open StatementSlot (BlockTarget)

variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {e x : Expr} {s sp : Span} {kind : ExprKind} {args : List Arg} {p : _root_.Surface.Path}
  {n i j k : Nat} {err : BodyLimits.Problem} {child leaf : Child}

theorem NameInput.quantified {q : _root_.Surface.Block}
    (input : NameInput e) (hit : BinderVisit.CheckedPart e (.block q)) :
    BlockInputs (ChildVisit e) q := by
  have inputs {d b v w z} (valid : Index.State (Index.extent b) b)
      (good : Index.Good (Index.extent b) w)
      (body : (Check.exprBodyAt (d+1) e w).run b = .ok (v,z)) :
      BlockInputs (NamePiece b z e) q := by
    obtain ⟨_,_,_,_,_,window,checked,dest,order⟩ := hit valid good body
    exact (PartSlice.binder window order).inputs checked dest (fun h => h)
  obtain ⟨_,_,_,_,_,valid,good,body⟩ := input
  apply (inputs valid good body).uniform
  intro y select d b v w z state want check
  exact select (inputs state want check)

/-- The source of a name changes at these three transitions. Each
one has a strictly smaller path and preserves the actual leaf. -/
inductive NameBoundary (g : Graph) (m : String) (c : ScanCx) (cap j : Nat) (leaf : Child) : Prop where
  | callee {k : Nat} {child : Child} (lt : k < cap) (body : BlockTarget c.st child)
      (path : ChildPath k child j leaf)
  | constant {k f : Nat} {key row x} {hist : History g m c.st} {phase : Phases hist}
      (lt : k < cap) (found : c.st.consts.get? key = some row) (assigned : row.value = some x)
      (visit : ConstantRows.Visit c.st phase.declared key row x)
      (path : ChildPath k (.job (PathVisit.home c key row) f (.value x)) j leaf)
  | bound {k f : Nat} {u key adj x d b z v}
      (lt : k < cap) (stored : c.st.boundExprs.get? key = some (x,u,adj))
      (writer : EndpointRun (endpoint c key u) key x d b z v)
      (path : ChildPath k (.job (endpoint c key u) f (.value x)) j leaf)

theorem NameBoundary.weaken {cap} (out : NameBoundary g m c i j leaf) (le : i ≤ cap) :
    NameBoundary g m c cap j leaf := by
  cases out with
  | callee lt body path => exact .callee (Nat.lt_of_lt_of_le lt le) body path
  | constant lt found val visit path =>
    exact .constant (Nat.lt_of_lt_of_le lt le) found val visit path
  | bound lt stored run path => exact .bound (Nat.lt_of_lt_of_le lt le) stored run path

theorem PathVisit.Edge.nameBoundary {pos}
    (edge : PathVisit.Edge c n s pos child) (hc : Check.checkModel g m true = .ok c.st)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    NameBoundary g m c (k+1) j leaf := by
  cases edge with
  | constant _ found val _ =>
    obtain ⟨history⟩ := checkedHistory hc
    obtain ⟨phase⟩ := phases history
    obtain ⟨visit⟩ := ConstantRows.committed phase found val
    cases path with
    | here => cases gap
    | down arg rest =>
      cases arg
      obtain ⟨_,tail⟩ := Operand.expected rest gap
      exact .constant (phase := phase) (Nat.lt_succ_self _) found val visit tail

def NameTurn (g : Graph) (m : String) (c : ScanCx) (e : Expr) (i j : Nat) (leaf : Child) : Prop :=
  (∃ k f y, k < i ∧ ChildVisit e y ∧ ChildPath k (.job c f (.value y)) j leaf) ∨
    NameBoundary g m c i j leaf

theorem NameInput.binder {target fuel}
    (input : NameInput e) (hc : Check.checkModel g m true = .ok c.st)
    (route : Requirements.BinderChild c e child)
    (path : ChildPath k child j (.job c fuel (.value target)))
    (gap : Frontier err j (.job c fuel (.value target))) :
    NameTurn g m c e (k+1) j (.job c fuel (.value target)) := by
  cases route with
  | value hit => exact .inl ⟨_,_,_,Nat.lt_succ_self _,ChildVisit.binder hit,path⟩
  | item hit mem =>
    exact .inl ⟨_,_,_,Nat.lt_succ_self _,ChildVisit.trans (ChildVisit.binder hit) (ChildVisit.item .seq mem),path⟩
  | expected hit =>
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact .inl ⟨_,_,_,Nat.lt_succ_self _,ChildVisit.binder hit,tail⟩
  | block hit =>
    cases path with
    | down edge rest =>
      obtain ⟨_,_,_,lt,visit,tail⟩ := BlockInputs.step (input.quantified hit) edge rest gap
      exact .inl ⟨_,_,_,Nat.lt_succ_of_lt lt,visit,tail⟩
  | bound stored =>
    obtain ⟨_,_,_,_,writer⟩ := path.endpointRun hc stored gap
    exact .inr (.bound (Nat.lt_succ_self _) stored writer path)

theorem NameSource.turn {target fuel} (source : NameSource c (.mk kind s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (pending : AfterReceivers kind)
    (edge : ChildEdge (k+1) (.job c n (.value (.mk kind s))) k child)
    (path : ChildPath k child j (.job c fuel (.value target)))
    (gap : Frontier err j (.job c fuel (.value target))) :
    NameTurn g m c (.mk kind s) (k+1) j (.job c fuel (.value target)) := by
  cases edge with
  | branch step => cases step <;> cases pending
  | entry step =>
    rename_i lit
    cases lit with
    | values shape => cases shape <;> cases pending
    | pairs => cases pending
  | operand form _ => cases form <;> cases pending
  | member | record => cases pending
  | path _ step => exact .inr (step.nameBoundary hc path gap)
  | compound form need same =>
    cases form with
    | field | method => cases pending
    | call =>
      rcases source.call hc selected (.compound .call need same) path gap with
        localVisit | ⟨_,_,lt,body,rest⟩
      · exact .inl localVisit
      exact .inr (.callee lt body rest)
    | setOf => exact source.input.binder hc (Requirements.projectChildren (seq := false) need) path gap
    | seqOf => exact source.input.binder hc (Requirements.projectChildren (seq := true) need) path gap
    | mapOf => exact source.input.binder hc (Requirements.mapChildren need) path gap
    | quant => exact source.input.binder hc (Requirements.quantChildren need) path gap

variable {fuel : Nat}

/-- Retain the exact checked descendant. A second visit to the same
expression can have a different expectation, so the saved checker
states must be recovered from the visit being protected. -/
theorem ChildPath.endpointVisit {target} (source : NameSource c e)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value e)) j (.job c fuel (.value target)))
    (gap : Frontier err j (.job c fuel (.value target))) :
    (target = e ∨ ChildVisit e target) ∨ NameBoundary g m c i j (.job c fuel (.value target)) := by
  induction i using Nat.strongRecOn generalizing e n with
  | ind i ih =>
    cases path with
    | here => exact .inl (.inl rfl)
    | down edge rest =>
      obtain ⟨kind,s⟩ := e
      have turn : NameTurn g m c (.mk kind s) i j (.job c fuel (.value target)) := by
        have lt : j < i := by cases edge <;> exact Nat.lt_succ_of_le rest.depthLE
        by_cases op : NameOperand kind
        · exact .inl (NameOperand.step op (.down edge rest) lt gap)
        by_cases early : ThroughRecord kind
        · exact .inl (NameStep.records source.input early (.down edge rest) lt gap)
        obtain ⟨rfl,pending | body | ⟨_,_,visit,tail⟩⟩ := receiverInput op early edge rest gap
        · exact source.turn hc selected pending edge rest gap
        · exact .inr (.callee (Nat.lt_succ_self _) body rest)
        exact .inl ⟨_,_,_,Nat.lt_succ_self _,visit,tail⟩
      rcases turn with ⟨_,_,_,lt,visit,tail⟩ | out
      · rcases ih _ lt (source.descend visit) tail with (rfl | below) | out
        · exact .inl (.inr visit)
        · exact .inl (.inr (visit.trans below))
        exact .inr (out.weaken (Nat.le_of_lt lt))
      exact .inr out

theorem ChildPath.endpointNames (source : NameSource c e)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value e)) j
      (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    Unwritten c e p.span ∨
      NameBoundary g m c i j (.job c fuel (.value (.mk (.call (.mk (.path p) sp) args) s))) := by
  rcases path.endpointVisit source hc selected gap with via | out
  · obtain ⟨_,_,issue⟩ := gap.compoundIssue .call
    have site : Unwritten c (.mk (.call (.mk (.path p) sp) args) s) p.span := Unwritten.call hc selected issue
    rcases via with rfl | visit
    · exact .inl site
    exact .inl (site.child visit)
  exact .inr out

/-- Exhaustive for a nested ordinary call. Either its exact name is
unwritten through the original writer, or the path crossed a declaration
boundary at smaller depth. No expression case remains as a premise. -/
theorem ChildPath.boundNames {u key adj}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j
      (.job (endpoint c key u) fuel (.value (.mk (.call (.mk (.path p) sp) args) s))))
    (gap : Frontier err j (.job (endpoint c key u) fuel
      (.value (.mk (.call (.mk (.path p) sp) args) s)))) :
    let a := endpoint c key u
    (∃ d b z v, EndpointRun a key e d b z v ∧ Vacant e p.span b z ∧ BodyLimits.resolved a p.span ≠ none) ∨
      NameBoundary g m a i j (.job a fuel (.value (.mk (.call (.mk (.path p) sp) args) s))) := by
  obtain ⟨_,_,_,_,writer⟩ := path.endpointRun hc stored gap
  obtain ⟨_,_,_,_,run,good,region⟩ := writer.selectedValue selected
  have source : NameSource (endpoint c key u) e := ⟨_,_,_,_,_,run,good,region,.refl _⟩
  rcases path.endpointNames source hc selected gap with site | out
  · exact .inl ⟨_,_,_,_,writer,site.writer writer selected,gap.namedRead⟩
  exact .inr out

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
