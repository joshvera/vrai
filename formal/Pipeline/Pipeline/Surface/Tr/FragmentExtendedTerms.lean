import Pipeline.Surface.Tr.FragmentExtendedLoop

/-! # Experimental F0019 / #248, all four selections after a mixed traversal -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check CoveredBody

variable {g : Graph} {m : String} {f : SourceFile} {src : Source} {mo : ModelItem}
  {sp : SpecItem} {xs ys : Entries} {ps : Paths} {id : Nat} {st checked last : St}
  {b : Binding}

private theorem init_formula_fields (t : Targets f src sp mo) {o}
    (mem : (o,src.init.decl) ∈ f.ast.items.flatMap headers) (form : WithFormulas (o,src.init.decl))
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs _ mem
  rcases form with (old | ⟨_,form⟩) | ⟨_,_,_,_,_,shape,tree⟩
  · obtain ⟨c⟩ := old
    have arity := t.init.arity id
    rw [ite_eq_left (beq_self_eq_true _)] at arity
    exact Positions.init_fields c placed input sig t.kinds.init arity st
  · cases (ReceiverLt.inputs form placed input sig).fn.symm.trans t.kinds.init
  · cases (tree.inputs shape input).1.symm.trans t.kinds.init

theorem Targets.formula_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithFormulas h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  obtain ⟨_,mem,_⟩ := t.init.header
  exact init_formula_fields t mem (forms _ mem) ready

private theorem init_math_fields (t : Targets f src sp mo)
    {o} (mem : (o,src.init.decl) ∈ f.ast.items.flatMap headers) (form : WithMath (o,src.init.decl))
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs _ mem
  rcases form with ((((prev | ⟨_,_,_,_,_,_,shape,tree⟩) | ⟨r,_,_,_,_,shape,tree⟩) |
      ⟨r,_,_,_,_,_,_,shape,tree,test⟩) | ⟨r,_,_,_,_,_,shape,tree,test⟩) |
      ⟨r,_,_,_,_,_,_,shape,tree,test⟩
  · exact init_formula_fields t mem prev ready
  · cases (Mixed.group_inputs tree shape input placed sig).1.2.2.1.symm.trans t.kinds.init
  · cases (r.inputs tree shape input placed sig).1.2.2.1.symm.trans t.kinds.init
  · cases (r.inputs tree test shape input placed sig).1.2.2.1.symm.trans t.kinds.init
  · cases (r.inputs tree test shape input placed sig).1.2.2.1.symm.trans t.kinds.init
  · cases (BlockMath.inputs r tree test shape input placed sig).1.symm.trans t.kinds.init

theorem Targets.math_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithMath h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  obtain ⟨_,mem,_⟩ := t.init.header
  exact init_math_fields t mem (forms _ mem) ready

theorem Targets.direct_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithDirect h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  obtain ⟨_,mem,_⟩ := t.init.header
  rcases forms _ mem with old | ⟨_,_,shape,_,_,_,_,tree⟩
  · exact init_math_fields t mem old ready
  obtain ⟨placed,input,sig,_⟩ := ready.inputs _ mem
  cases (Direct.inputs tree shape input placed sig).1.symm.trans t.kinds.init

theorem Targets.anchored_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithAnchored src.layout h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  obtain ⟨_,mem,_⟩ := t.init.header
  obtain ⟨placed,input,sig,_⟩ := ready.inputs _ mem
  rcases forms _ mem with
      (((old | ⟨_,_,shape,_,_,_,_,tree⟩) | ⟨r,shape,⟨_,_,_,_,tree⟩,_,test⟩) |
        ⟨_,_,_,shape,body⟩) | ⟨_,_,_,shape,body⟩
  · exact init_math_fields t mem old ready
  · cases (Direct.inputs tree shape input placed sig).1.symm.trans t.kinds.init
  · cases (Many.inputs r tree test shape input placed sig).1.symm.trans t.kinds.init
  · obtain ⟨_,tree⟩ := body.traces shape input
    cases (tree.entry shape input placed sig).1.symm.trans t.kinds.init
  · cases (body.entry shape input placed sig).1.symm.trans t.kinds.init

theorem Targets.grouped_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithGrouped src.layout h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.anchored_fields (fun k mem => (forms k mem).anchored) ready

theorem Targets.wrapped_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithWrapped src.layout h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.grouped_fields (fun k mem => (forms k mem).grouped) ready

theorem Targets.joint_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithJoint src.layout h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.wrapped_fields (fun k mem => (forms k mem).wrapped) ready

theorem Targets.operands_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithOperands src.layout h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.joint_fields (fun k mem => (forms k mem).joint) ready

theorem Targets.stack_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithStack src.layout h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.operands_fields (fun k mem => (forms k mem).operands) ready

theorem Targets.demand_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithDemand src.layout h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.stack_fields (fun k mem => (forms k mem).stack) ready

theorem Targets.copy_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithCopy src.layout h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.demand_fields (fun k mem => (forms k mem).demand) ready

theorem Targets.entry_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithEntry h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.copy_fields (fun k mem => .inl (forms k mem)) ready

theorem Targets.many_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithMany h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.entry_fields (fun k mem => .inl (forms k mem)) ready

theorem Targets.inner_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithInner h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.many_fields (fun k mem => (forms k mem).many) ready

theorem Targets.scope_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithScope h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.inner_fields (fun k mem => (forms k mem).inner) ready

theorem Targets.first_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithFirst h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.math_fields (fun k mem => (forms k mem).math) ready

theorem Targets.nested_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithNested h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.first_fields (fun k mem => (forms k mem).first) ready

theorem Targets.seq_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithSeq h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.nested_fields (fun k mem => .inl (forms k mem)) ready

theorem Targets.tail_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithTails h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.seq_fields (fun k mem => .inl (forms k mem)) ready

theorem Targets.let_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithLets h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.tail_fields (fun k mem => .inl (forms k mem)) ready

theorem Targets.group_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithGroups h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.let_fields (fun k mem => .inl (forms k mem)) ready

theorem Targets.arith_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithArithmetic h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.group_fields (fun k mem => (forms k mem).groups) ready

theorem Targets.numeric_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithIntegers h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.arith_fields (fun k mem => (forms k mem).arithmetic) ready

theorem Targets.param_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithParams h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.numeric_fields (fun k mem => (forms k mem).integers) ready

theorem Targets.mixed_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithMixed h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.param_fields (fun k mem => (forms k mem).params) ready

theorem Targets.branching_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, Branching h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.formula_fields (fun h mem => (forms h mem).formulas) ready

theorem Targets.extended_fields (t : Targets f src sp mo)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, Extended h)
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  exact t.branching_fields (fun h mem => .inl (forms h mem)) ready

def Translations (f : SourceFile) (id : Nat) (last : St) : Prop :=
  ∀ h ∈ f.ast.items.flatMap headers, Translated h id last

theorem Chosen.translated (pick : Chosen f src b) (all : Translations f id last) :
    ∃ o, headerKey (o,b.decl) = "::".intercalate b.path ∧ Translated (o,b.decl) id last := by
  obtain ⟨o,mem,path⟩ := pick.header
  refine ⟨o, ?_, all _ mem⟩
  rw [← path]
  cases o <;> rfl

theorem Checked.selected_terms (r : Checked g m f src mo sp xs ys ps id st checked last)
    (scalar : Scalar src.layout id last) (unit : last.typeUnits[id]? = some 0)
    (all : Translations f id last) : Terms src id last := by
  have h := r.prepared.plan
  have t := h.targets
  obtain ⟨_,iKey,first⟩ := t.init.translated all
  obtain ⟨_,nKey,step⟩ := t.next.translated all
  have initArity := t.init.arity id
  have nextArity := t.next.arity id
  have ne : src.next.path ≠ src.init.path := t.kinds.distinct
  rw [ite_eq_left (beq_self_eq_true _)] at initArity
  rw [ite_eq_right (mt beq_iff_eq.mp ne)] at nextArity
  obtain ⟨i,init⟩ := first.action false ⟨t.kinds.init, initArity⟩
  obtain ⟨n,next⟩ := step.action true ⟨t.kinds.next, nextArity⟩
  rw [iKey] at init
  rw [nKey] at next
  have pred {b : Binding} {p : _root_.Surface.Path} (pick : Chosen f src b)
      (kind : b.decl.kind = .fn) (name : p.segments.map (·.text) = b.path) :
      ∃ a, statePredFn last .int (fun _ => none) (b.decl,0,"::".intercalate b.path) = .ok a := by
    obtain ⟨_,key,term⟩ := pick.translated all
    rw [← key]
    exact term.predicate kind (r.predicate_arity pick kind name)
  obtain ⟨c,allow⟩ := pred t.allow t.kinds.allow h.selected.allowName
  obtain ⟨v,safe⟩ := pred t.safe t.kinds.safe h.selected.safeName
  exact ⟨.int,i,n,c,v,r.state_of scalar,r.type_ok scalar unit,init,next,allow,safe⟩

theorem seq_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithSeq h) :
    ∀ h ∈ f.ast.items.flatMap headers, WithFuel h := by
  intro h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  exact (forms h mem).fuel (Sequential.budgets v hf h mem) placed input sig

private theorem math_of_budget {h : Header} (form : WithMath h)
    (budget : Sequential.Budget src.layout h) (placed : Syntax.Placed h.2)
    (input : BodyInput src.layout h) (sig : Signature src.layout h) : MathFuel src.layout h := by
  rcases form with prev | tree
  · exact .inl (prev.fuel budget placed input sig)
  · exact .inr ⟨tree,budget⟩

theorem math_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithMath h) :
    ∀ h ∈ f.ast.items.flatMap headers, MathFuel src.layout h := by
  intro h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  exact math_of_budget (forms h mem) (Sequential.budgets v hf h mem) placed input sig

theorem direct_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithDirect h) :
    ∀ h ∈ f.ast.items.flatMap headers, DirectFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  rcases forms h mem with old | direct
  · exact .inl (math_of_budget old budget placed input sig)
  · exact .inr ⟨direct,budget⟩

private theorem many_of_budget {h : Header} (form : WithMany h)
    (budget : Sequential.Budget src.layout h) (placed : Syntax.Placed h.2)
    (input : BodyInput src.layout h) (sig : Signature src.layout h) : ManyFuel src.layout h := by
  rcases form with (old | direct) | mixed
  · exact .inl (.inl (math_of_budget old budget placed input sig))
  · exact .inl (.inr ⟨direct,budget⟩)
  · exact .inr ⟨mixed,budget⟩

private theorem entry_of_budget {h : Header} (form : WithEntry h)
    (budget : Sequential.Budget src.layout h) (placed : Syntax.Placed h.2)
    (input : BodyInput src.layout h) (sig : Signature src.layout h) : EntryFuel src.layout h :=
  form.imp (fun old => many_of_budget old budget placed input sig) (fun body => ⟨body,budget⟩)

theorem anchored_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithAnchored src.layout h) :
    ∀ h ∈ f.ast.items.flatMap headers, AnchoredFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  exact (forms h mem).imp (fun old => entry_of_budget old budget placed input sig)
    (fun body => ⟨body,budget⟩)

theorem grouped_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithGrouped src.layout h) :
    ∀ h ∈ f.ast.items.flatMap headers, GroupedFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  exact (forms h mem).imp (fun old => entry_of_budget old budget placed input sig)
    (fun body => ⟨body,budget⟩)

theorem wrapped_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithWrapped src.layout h) :
    ∀ h ∈ f.ast.items.flatMap headers, WrappedFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  exact (forms h mem).imp (fun old => entry_of_budget old budget placed input sig)
    (fun body => ⟨body,budget⟩)

theorem joint_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithJoint src.layout h) :
    ∀ h ∈ f.ast.items.flatMap headers, JointFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  exact (forms h mem).imp (fun old => entry_of_budget old budget placed input sig)
    (fun body => ⟨body,budget⟩)

theorem operands_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithOperands src.layout h) :
    ∀ h ∈ f.ast.items.flatMap headers, OperandsFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  exact (forms h mem).imp (fun old => entry_of_budget old budget placed input sig)
    (fun body => ⟨body,budget⟩)

theorem stack_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithStack src.layout h) :
    ∀ h ∈ f.ast.items.flatMap headers, StackFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  exact (forms h mem).imp (fun old => entry_of_budget old budget placed input sig)
    (fun body => ⟨body,budget⟩)

theorem demand_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithDemand src.layout h) :
    ∀ h ∈ f.ast.items.flatMap headers, DemandFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  exact (forms h mem).imp (fun old => entry_of_budget old budget placed input sig)
    (fun body => ⟨body,budget⟩)

theorem copy_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithCopy src.layout h) :
    ∀ h ∈ f.ast.items.flatMap headers, CopyFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  exact (forms h mem).imp (fun old => entry_of_budget old budget placed input sig)
    (fun body => ⟨body,budget⟩)

theorem entry_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithEntry h) :
    ∀ h ∈ f.ast.items.flatMap headers, EntryFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  exact entry_of_budget (forms h mem) budget placed input sig

theorem many_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithMany h) :
    ∀ h ∈ f.ast.items.flatMap headers, ManyFuel src.layout h := by
  intro h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  exact many_of_budget (forms h mem) (Sequential.budgets v hf h mem) placed input sig

theorem inner_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithInner h) :
    ∀ h ∈ f.ast.items.flatMap headers, InnerFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  rcases forms h mem with (old | direct) | mixed
  · exact .inl (.inl (math_of_budget old budget placed input sig))
  · exact .inl (.inr ⟨direct,budget⟩)
  · exact .inr ⟨mixed,budget⟩

theorem scope_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithScope h) :
    ∀ h ∈ f.ast.items.flatMap headers, ScopeFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  rcases forms h mem with (old | direct) | mixed
  · exact .inl (.inl (math_of_budget old budget placed input sig))
  · exact .inl (.inr ⟨direct,budget⟩)
  · exact .inr ⟨mixed,budget⟩

theorem first_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithFirst h) :
    ∀ h ∈ f.ast.items.flatMap headers, FirstFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  rcases forms h mem with prev | tree
  · exact .inl (prev.fuel budget placed input sig)
  · exact .inr ⟨tree,budget⟩

theorem nested_fuel (v : Valid g m src) (hf : g.files = [f])
    (ready : LoopReady src.layout id (f.ast.items.flatMap headers) st)
    (forms : ∀ h ∈ f.ast.items.flatMap headers, WithNested h) :
    ∀ h ∈ f.ast.items.flatMap headers, NestedFuel src.layout h := by
  intro h mem
  have budget := Sequential.budgets v hf h mem
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h mem
  rcases forms h mem with prev | tree
  · exact .inl (prev.fuel budget placed input sig)
  · exact .inr ⟨tree,budget⟩

/-- The recorded visits supply translations on the same final state.
A shared predicate can be selected twice without checking it twice. -/
theorem step_terms {label} (v : Valid g m src) (hf : g.files = [f])
    (fields : src.layout.fields = [(label,.int)])
    (steps : ∀ h ∈ f.ast.items.flatMap headers, Step src.layout h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  obtain ⟨file,mo,sp,xs,ys,ps,id,st,p⟩ := prepare v
  have ready := recording_start v p.file p.start
  have eq := List.singleton_inj.mp (hf.symm.trans p.file)
  subst f
  have scalar := p.scalar label fields
  obtain ⟨checked,loop,cur,mode,table,frame,sites⟩ :=
    step_loop ready scalar p.start.fresh.synthetic steps []
  have bodies : Check.defineCallables.run st = .ok ([], checked) := by
    rw [p.start.traversal, loop]
  let last := ps.lowered id checked
  have r := p.finish v bodies (frame 0 (fun _ _ => Nat.zero_le _)).toStable cur mode
  have layout := scalar.transfer r.stable
  have unit : last.typeUnits[id]? = some 0 := by
    have units : last.typeUnits = st.typeUnits := by
      simp only [last, Paths.lowered, Paths.withState, Paths.actions, Paths.write, Capture.resolve,
        table]
    obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp (scalar.slot fields)
    rw [units, declaration_units v p.file p.models p.decl, Array.getElem?_replicate, ite_eq_left lt]
  have all : Translations file id last := by
    intro h mem
    obtain ⟨mid,earlier,saved⟩ := sites h mem
    exact saved last (body_at mem earlier r.lower.stable r.lower.reads) r.plain layout
  exact ⟨file,mo,sp,xs,ys,ps,id,st,checked,last,r,all,r.selected_terms layout unit all⟩

theorem anchored_steps (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithAnchored src.layout h) :
    ∃ f label, g.files = [f] ∧ src.layout.fields = [(label,.int)] ∧
      ∀ h ∈ f.ast.items.flatMap headers, Step src.layout h := by
  obtain ⟨file,mo,sp,xs,ys,ps,id,st,p⟩ := prepare v
  have ready := recording_start v p.file p.start
  have cases := forms file (by rw [p.file]; exact .head _)
  obtain ⟨label,fields⟩ := p.plan.targets.anchored_fields cases ready
  exact ⟨file,label,p.file,fields,fun h mem => (anchored_fuel v p.file ready cases h mem).toStep⟩

theorem anchored_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithAnchored src.layout h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  obtain ⟨_,_,hf,fields,steps⟩ := anchored_steps v forms
  exact step_terms v hf fields steps

theorem grouped_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithGrouped src.layout h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact anchored_terms v (fun f hf h mem => (forms f hf h mem).anchored)

theorem wrapped_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithWrapped src.layout h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact grouped_terms v (fun f hf h mem => (forms f hf h mem).grouped)

theorem joint_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithJoint src.layout h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact wrapped_terms v (fun f hf h mem => (forms f hf h mem).wrapped)

theorem operands_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithOperands src.layout h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact joint_terms v (fun f hf h mem => (forms f hf h mem).joint)

theorem stack_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithStack src.layout h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact operands_terms v (fun f hf h mem => (forms f hf h mem).operands)

theorem demand_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithDemand src.layout h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact stack_terms v (fun f hf h mem => (forms f hf h mem).stack)

theorem copy_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithCopy src.layout h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact demand_terms v (fun f hf h mem => (forms f hf h mem).demand)

theorem entry_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithEntry h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact copy_terms v (fun f hf h mem => .inl (forms f hf h mem))

theorem many_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithMany h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact entry_terms v (fun f hf h mem => .inl (forms f hf h mem))

theorem inner_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithInner h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact many_terms v (fun f hf h mem => (forms f hf h mem).many)

theorem scope_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithScope h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact inner_terms v (fun f hf h mem => (forms f hf h mem).inner)

theorem direct_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithDirect h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact scope_terms v (fun f m k i => .inl (forms f m k i))

theorem math_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithMath h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact direct_terms v (fun f m k i => .inl (forms f m k i))

theorem first_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithFirst h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact math_terms v (fun f m k i => (forms f m k i).math)

theorem nested_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithNested h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact first_terms v (fun f m k i => (forms f m k i).first)

theorem seq_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithSeq h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact nested_terms v (fun f i k j => .inl (forms f i k j))

theorem tail_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithTails h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact seq_terms v (fun f i k j => .inl (forms f i k j))

theorem let_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithLets h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact tail_terms v (fun f i k j => .inl (forms f i k j))

theorem group_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithGroups h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact let_terms v (fun f i k j => .inl (forms f i k j))

theorem arith_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithArithmetic h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact group_terms v (fun f i k j => (forms f i k j).groups)

theorem numeric_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithIntegers h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact arith_terms v (fun f i k j => (forms f i k j).arithmetic)

theorem param_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithParams h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact numeric_terms v (fun f i k j => (forms f i k j).integers)

theorem mixed_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithMixed h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact param_terms v (fun f hf k mem => (forms f hf k mem).params)

theorem formula_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, WithFormulas h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact mixed_terms v (fun f hf h mem => .inl (forms f hf h mem))

theorem branching_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Branching h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact formula_terms v (fun f hf h mem => (forms f hf h mem).formulas)

theorem extended_terms (v : Valid g m src)
    (forms : ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Extended h) :
    ∃ f mo sp xs ys ps id st checked last,
      Checked g m f src mo sp xs ys ps id st checked last ∧
      Translations f id last ∧ Terms src id last := by
  exact branching_terms v (fun f hf h mem => .inl (forms f hf h mem))

end Pipeline.Surface.Tr.Fragment.Inventory
