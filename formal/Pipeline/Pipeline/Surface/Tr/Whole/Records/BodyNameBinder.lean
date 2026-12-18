import Pipeline.Surface.Tr.Whole.Records.BodyNameConstant

/-! F0019, #440. Use the checker order for domains, filters, projections
and quantified blocks. A single map key can be present in the source
walk without a value visit. It still costs a source occurrence. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx Problem)
open BodyLimits.Occurrence (Node)
open BinderVisit Conditions
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z : St} {root x : Expr} {p : Part} {c : ScanCx}

theorem PartSlice.binder (window : Window b z (.expr root) a u p)
    (order : Surrounds b z root a u p) : PartSlice b z root a u p := by
  refine ⟨window,?_⟩
  intro pos site
  obtain ⟨ls,n,rs,source,extra,pre,use,post,perm,walks⟩ := order
  have reorder : source.Perm (n :: ((ls ++ rs) ++ extra)) :=
    perm.trans (List.perm_middle.append_right extra)
  have focus := fun m => Operand.focusByRole (f := walk m) reorder
    (fun _ => ByRole.growsVisit) (use.costAt site.cost)
  constructor
  · intro d
    cases d with
    | zero => intro _ _ bad; contradiction
    | succ m =>
      rw [walks]
      exact ByRole.Cost.seq ByRole.growsAdd (focus m).1
  intro k d eq room start
  cases d with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    rw [walks] at room
    obtain ⟨here,away⟩ := (focus m).2 (room.split ByRole.growsAdd (focus m).1).2
    obtain ⟨_,inner⟩ := use.roomAt site.cost here
    have other : ∀ y ∈ ls ++ rs, child k (walk m y) := by
      intro y mem _
      rw [eq]
      exact away y (List.mem_append_left _ mem)
    exact post.safeAt (m := m) (fun y h => other y (List.mem_append_right _ h))
      (site.keep eq inner (pre.safeAt (m := m) (fun y h => other y (List.mem_append_left _ h)) start))

/-- A domain or comprehension expression can itself contain arbitrary
calls. Both slots come from the same interval, including after a filter. -/
theorem ChildVisit.binder (hit : CheckedPart root (.expr x)) : ChildVisit root x := by
  intro d b v w z valid good body
  obtain ⟨_,_,_,_,_,window,run,dest,order⟩ := hit valid good body
  exact (PartSlice.binder window order).expr run dest

theorem Framed.quantified {body : _root_.Surface.Block} (seen : Framed c root)
    (hit : CheckedPart root (.block body)) : BlockInputs (Framed c) body := by
  obtain ⟨_,_,_,_,_,run,valid,good,_,_,lift⟩ := seen.bodyInterval
  obtain ⟨_,_,_,_,_,window,checked,dest,order⟩ := hit valid good run
  exact (PartSlice.binder window order).inputs checked dest lift


variable {g : Graph} {model : String} {st : St} {hist : History g model st}
  {rs : BodyLimits.RequestRoots st} {i j n : Nat} {target leaf : Child} {err : Problem}

theorem Framed.binderPath (seen : Framed c root)
    (hc : Check.checkModel g model true = .ok c.st)
    (route : Requirements.BinderChild c root target)
    (path : ChildPath i target j leaf) (gap : Frontier err j leaf) :
    (∃ k fuel y, k ≤ i ∧ Framed c y ∧ ChildPath k (.job c fuel (.value y)) j leaf) ∨
      ∃ key unit y adj fuel, c.st.boundExprs.get? key = some (y,unit,adj) ∧
        CheckedEndpoint (endpoint c key unit) y ∧
        ChildPath i (.job (endpoint c key unit) fuel (.value y)) j leaf := by
  cases route with
  | value hit => exact .inl ⟨_,_,_,Nat.le_refl _,seen.child (ChildVisit.binder hit),path⟩
  | item hit mem =>
    have input := seen.child (ChildVisit.binder hit)
    exact .inl ⟨_,_,_,Nat.le_refl _,input.child (ChildVisit.item .seq mem),path⟩
  | expected hit =>
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact .inl ⟨_,_,_,Nat.le_refl _,seen.child (ChildVisit.binder hit),tail⟩
  | block hit =>
    obtain ⟨_,_,_,lt,sub,tail⟩ := (seen.quantified hit).descend path gap
    exact .inl ⟨_,_,_,Nat.le_of_lt lt,sub,tail⟩
  | bound stored => exact .inr ⟨_,_,_,_,_,stored,path.boundSource hc stored gap,path⟩

/-- All value children in the caller have been followed. A stored
range endpoint has its own checked writer and cannot inherit the
enclosing binder's recording context. -/
inductive BinderEnd (st : St) (owner : String) (cap j : Nat) (leaf : Child)
    (err : Problem) : Prop where
  | callee {k : Nat} {child : Child} (lt : k < cap) (target : StatementSlot.BlockTarget st child)
      (path : ChildPath k child j leaf) : BinderEnd st owner cap j leaf err
  | lookup {c : ScanCx} {fuel : Nat} {tag : ExprKind} {pos : Span}
      (state : c.st = st) (key : c.key = owner) (valid : c.unit < st.units.size)
      (seen : Framed c (.mk tag pos)) (atSite : leaf = .job c fuel (.value (.mk tag pos)))
      (other : ¬ ∃ x args, tag = .call x args)
      (issue : CompoundLookup c fuel tag pos err) : BinderEnd st owner cap j leaf err
  | bound {c : ScanCx} {k code unit y adj fuel}
      (lt : k < cap) (state : c.st = st) (key : c.key = owner)
      (stored : st.boundExprs.get? code = some (y,unit,adj))
      (writer : CheckedEndpoint (endpoint c code unit) y)
      (path : ChildPath k (.job (endpoint c code unit) fuel (.value y)) j leaf) :
      BinderEnd st owner cap j leaf err

theorem Framed.binders {source : String} (seen : Framed c root)
    (hc : Check.checkModel g model true = .ok st) (selected : BodyLimits.roots st = .ok rs)
    (history : History g model st) (state : c.st = st) (owner : c.key = source)
    (valid : c.unit < st.units.size) (path : ChildPath i (.job c n (.value root)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    BinderEnd st source i j leaf err := by
  suffices follow : ∀ {t a y fuel}, Framed a y → a.st = st → a.key = source →
      a.unit < st.units.size → ChildPath t (.job a fuel (.value y)) j leaf →
      t ≤ i → BinderEnd st source i j leaf err from
    follow seen state owner valid path (Nat.le_refl _)
  clear seen state owner valid path
  intro t a y fuel input eq key unit trail limit
  induction t using Nat.strongRecOn generalizing a y fuel with
  | ind t ih =>
    cases input.fields hc selected history eq key unit trail gap bad with
    | callee lt target rest => exact .callee (Nat.lt_of_lt_of_le lt limit) target rest
    | lookup state owner valid hit atSite other issue =>
      exact .lookup state owner valid hit atSite other issue
    | binder lt state owner valid hit edge rest =>
      rcases hit.binderPath (hc.trans (congrArg Except.ok state.symm)) edge rest gap with
        ⟨_,_,_,le,child,tail⟩ | ⟨_,_,_,_,_,stored,writer,tail⟩
      · have down := Nat.lt_of_le_of_lt le lt
        exact ih _ down child state owner valid tail (Nat.le_trans (Nat.le_of_lt down) limit)
      exact .bound (Nat.lt_of_lt_of_le lt limit) state owner (state ▸ stored) writer tail

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
