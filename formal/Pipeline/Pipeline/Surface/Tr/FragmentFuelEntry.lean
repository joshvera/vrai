import Pipeline.Surface.Tr.FragmentFuelRun
import Pipeline.Surface.Tr.FragmentScanState

/-! # Experimental F0019 / #248, budgets at the selected entry points

Only the fuel varies in the recursive calls. The equalities below connect
their cutoffs to the production calls at 1000, including receiver binding.
-/

namespace Pipeline.Surface.Tr.Fragment.Fuel
open _root_.Surface _root_.Surface.Check TypedTLA Inventory

variable {g : Graph} {m : String} {src : Source} {b : Binding} {n : Nat} {st : St}

def context (st : St) (b : Binding) : Cx :=
  ({ st, unit := 0, key := "::".intercalate b.path, fn := b.decl.name.text,
     stack := [b.decl.name.text] } : Cx).bindState b.decl

theorem context_plain (b : Binding) (plain : NamedLt.Plain st) : NamedLt.Plain (context st b).st := by
  unfold context Cx.bindState
  split <;> exact plain

def predAt (st : St) (S : TypedTLA.Ty) (b : Binding) (k : Nat) :=
  let .mk ss e _ := b.decl.body
  trBlockAt k .empty (Model.selfTy S) (context st b) .bool ss e

def stepAt (st : St) (S : TypedTLA.Ty) (b : Binding) (k : Nat) :=
  let .mk ss e _ := b.decl.body
  trBlockA k .empty (Model.selfTy S) (context st b) _ (Alg.act .empty S) (Out.top S) ss e

theorem pred_exact (S : TypedTLA.Ty) (plain : NamedLt.Plain st)
    (arity : b.decl.selfParam.toList.length + b.decl.params.length = 1)
    (cost : predicate b.decl.body = some n) :
    ∃ t, Exact (predAt st S b) n t ∧
      statePredFn st S (fun _ => none) (b.decl,0,"::".intercalate b.path) =
        if n ≤ 1000 then .ok t else fuelErr := by
  unfold predicate at cost
  split at cost <;> try contradiction
  rename_i e sp shape
  obtain ⟨_,val,rfl⟩ := Option.map_eq_some_iff.mp cost
  obtain ⟨t,run⟩ := pred_run .empty (Model.selfTy S) (context_plain b plain) val
  refine ⟨t,?_,?_⟩
  · simpa only [Exact,predAt,shape] using run
  · rw [← run 1000]
    simp only [statePredFn,arity,beq_self_eq_true,↓reduceIte,shape,Cx.checkedState,
      plain.effects,context]
    rfl

theorem step_exact (S : TypedTLA.Ty) (plain : NamedLt.Plain st)
    (receiver : b.decl.selfParam.isSome = true) (cost : step b.decl.body = some n) :
    ∃ t, Exact (stepAt st S b) n t ∧
      stepActOf st S (b.decl,0,"::".intercalate b.path) (Model.selfTy S) true =
        if n ≤ 1000 then .ok t else fuelErr := by
  unfold step at cost
  split at cost <;> try contradiction
  rename_i ss sp p shape
  have self : (context st b).self = some "self" := by
    obtain ⟨_,present⟩ := Option.isSome_iff_exists.mp receiver
    simp only [context,Cx.bindState,present]
  obtain ⟨t,run⟩ := step_run (Γ := Model.selfTy S) (S := S) (p := sp) .empty
    (context_plain b plain) self rfl cost
  refine ⟨t,?_,?_⟩
  · simpa only [Exact,stepAt,shape] using run
  · rw [← run 1000]
    unfold stepActOf stepIn
    simp only [↓reduceIte,shape,Cx.checkedState,plain.effects,context,Steps.act]
    rfl

theorem selected_pred (v : Valid g m src) (which : b = src.constraint ∨ b = src.invariant)
    (cost : predicate b.decl.body = some n) :
    n ≤ 33 ∧ b.decl.selfParam.toList.length + b.decl.params.length = 1 := by
  obtain ⟨f,mo,sp,xs,ys,ps,id,first,r⟩ := prepare v
  have t := r.plan.targets
  obtain ⟨pick,kind,p,name⟩ : Chosen f src b ∧ b.decl.kind = .fn ∧
      ∃ p : _root_.Surface.Path, p.segments.map (·.text) = b.path := by
    rcases which with rfl | rfl
    · exact ⟨t.allow,t.kinds.allow,_,r.plan.selected.allowName⟩
    · exact ⟨t.safe,t.kinds.safe,_,r.plan.selected.safeName⟩
  obtain ⟨o,mem,_⟩ := pick.header
  obtain ⟨input,sig,_⟩ := r.start.inputs _ mem
  refine ⟨predicate_bound input cost,?_⟩
  have keep := (Earlier.refl 0 first).toStable
  have call := t.predicate_call pick kind r.start keep name
  rw [pick.call r.start keep name, Fragment.callable, kind] at call
  have arity := (Check.Callable.fn.inj (Option.some.inj call)).1
  have params : Params src.layout o.isSome b.decl := sig.2.2
  unfold Params at params
  split at params
  · rename_i absent empty
    simp [parameterTypes,absent,empty] at arity
  · rename_i self empty
    rw [self,empty]; rfl
  · rename_i _ _ _ absent one
    rw [absent,one]; rfl
  · contradiction

theorem selected_step (v : Valid g m src) (cost : step src.next.decl.body = some n) :
    n ≤ 288 ∧ src.next.decl.selfParam.isSome = true := by
  obtain ⟨f,mo,sp,xs,ys,ps,id,first,r⟩ := prepare v
  obtain ⟨o,mem,_⟩ := r.plan.targets.next.header
  obtain ⟨input,sig,_⟩ := r.start.inputs _ mem
  exact step_inputs input (Sequential.budgets v r.file _ mem)
    ((header_ranges v.2.1 r.file).1 _ mem) sig cost

/-- Independent validity supplies the receiver, arities and all three
resource inequalities. This concerns the selected bodies at a plain
state, separately from producing that state or resolving references. -/
theorem selected {a c i} (v : Valid g m src) (plain : NamedLt.Plain st) (S : TypedTLA.Ty)
    (next : step src.next.decl.body = some a)
    (allow : predicate src.constraint.decl.body = some c)
    (safe : predicate src.invariant.decl.body = some i) :
    a ≤ 288 ∧ c ≤ 33 ∧ i ≤ 33 ∧
    ∃ x y z, Exact (stepAt st S src.next) a x ∧ Exact (predAt st S src.constraint) c y ∧
      Exact (predAt st S src.invariant) i z ∧
      stepActOf st S (src.next.decl,0,"::".intercalate src.next.path) (Model.selfTy S) true = .ok x ∧
      statePredFn st S (fun _ => none)
        (src.constraint.decl,0,"::".intercalate src.constraint.path) = .ok y ∧
      statePredFn st S (fun _ => none)
        (src.invariant.decl,0,"::".intercalate src.invariant.path) = .ok z := by
  obtain ⟨na,receiver⟩ := selected_step v next
  obtain ⟨nc,arity⟩ := selected_pred v (.inl rfl) allow
  obtain ⟨ni,count⟩ := selected_pred v (.inr rfl) safe
  obtain ⟨x,ax,step⟩ := step_exact S plain receiver next
  obtain ⟨y,cy,first⟩ := pred_exact S plain arity allow
  obtain ⟨z,iz,second⟩ := pred_exact S plain count safe
  exact ⟨na,nc,ni,x,y,z,ax,cy,iz,step.trans (ite_eq_left (by omega)),
    first.trans (ite_eq_left (by omega)),second.trans (ite_eq_left (by omega))⟩

end Pipeline.Surface.Tr.Fragment.Fuel
