import Pipeline.Surface.Tr.FragmentLetBody

/-! # Experimental F0019 / #248, scoped let translation and local reads -/

namespace Pipeline.Surface.Tr.Fragment.LocalRef
open _root_.Surface TypedTLA Mixed
variable (r : LocalRef) {cx : Cx}

abbrev env (x : String) (cx : Cx) := (Pipeline.Model.selfTy .int).extend (cx.name x) .int

def variableTerm (x : String) (cx : Cx) : Tm .empty (env x cx) .int :=
  ⟨.var (cx.name x),.var (by simp [env,TyEnv.extend])⟩

theorem local_read (x : String) (d : Nat) (plain : NamedLt.Plain cx.st)
    (same : r.use.text = x) (hit : Names cx r.names) :
    tr (d+2) .empty (env x cx) (cx.bind x) r.name = .ok ⟨.int,variableTerm x cx⟩ := by
  let c := cx.bind x
  have no : NamedLt.Plain c.st := plain
  have res : c.res r.path = .ok (.local_ x) := by
    have atRes : c.resAtRec c.unit r.path = some (.local_ r.use.text) := hit _ (.head _)
    rw [Cx.res,atRes,same]
    rfl
  have v : Tm.var (Φ := .empty) (Γ := env x cx) (cx.name x) =
      .ok ⟨.int,variableTerm x cx⟩ := by
    have found : env x cx (cx.name x) = some .int := by simp [env,TyEnv.extend]
    unfold Tm.var
    split <;> rename_i he <;> rw [found] at he
    · cases he; rfl
    · contradiction
  change tr (d+2) .empty (env x cx) c r.name = _
  rw [name,tr,no.want]
  simp only [trPath,Bind.bind,Except.bind,res]
  simp only [c,Cx.bind,Cx.bindVar,List.lookup,beq_self_eq_true]
  exact v

end Pipeline.Surface.Tr.Fragment.LocalRef

namespace Pipeline.Surface.Tr.Fragment.IntLet
open _root_.Surface _root_.Surface.Check Mixed TypedTLA CoveredBody
open Capture (at_int)

variable (r : IntLet) {h : Header} {hs : List Header} {s : Schema} {st last : St} {id : Nat}
  {ps qs : TypeWrites} {xs : LocalWrites} {n : Nat} {cx : Cx}

abbrev env (cx : Cx) := (Pipeline.Model.selfTy .int).extend (cx.name r.binder.text) .int

def variableTerm (cx : Cx) : Tm .empty (r.env cx) .int :=
  ⟨.var (cx.name r.binder.text),.var (by simp [env,TyEnv.extend])⟩

def comparison (cx : Cx) : Tm .empty (r.env cx) .bool :=
  let x := r.variableTerm cx
  let k := Tm.intLit r.num
  if r.literalLeft then
    if r.equality then .eq k x else .lt k x
  else
    if r.equality then .eq x k else .lt x k

theorem local_read (d : Nat) (plain : NamedLt.Plain cx.st)
    (same : r.use.text = r.binder.text) (hit : Names cx r.names) :
    tr (d+2) .empty (r.env cx) (cx.bind r.binder.text) r.name = .ok ⟨.int,r.variableTerm cx⟩ :=
  r.occurrence.local_read r.binder.text d plain same hit

theorem comparison_term (d : Nat) (plain : NamedLt.Plain cx.st)
    (same : r.use.text = r.binder.text) (hit : Names cx r.names)
    (ref : bvAt cx r.ref = none) (lit : bvAt cx r.lit = none) :
    tr (d+5) .empty (r.env cx) (cx.bind r.binder.text) r.test = .ok ⟨.bool,r.comparison cx⟩ := by
  let c := cx.bind r.binder.text
  have no : NamedLt.Plain c.st := plain
  have a : bvAt c r.name.sp = none := ref
  have b : bvAt c r.number.sp = none := lit
  have path (k) : tr (k+2) .empty (r.env cx) c r.name = .ok ⟨.int,r.variableTerm cx⟩ :=
    r.local_read k plain same hit
  have num (k : Nat) : tr (k+2) .empty (r.env cx) c r.number = .ok ⟨.int,.intLit r.num⟩ := by
    rw [number,tr,no.want]
    simp only [show bvAt c r.lit = none from lit]
    rfl
  change tr (d+5) .empty (r.env cx) c r.test = _
  unfold test op
  cases l : r.literalLeft <;> cases eq : r.equality <;>
    simp only [Bool.false_eq_true,↓reduceIte,comparison,l,eq] <;> rw [tr,no.want]
  all_goals
    rw [trBinary]
    simp only [a,b,at_int _ (path d),at_int _ (num d),path (d+1),num (d+1),Bind.bind,Except.bind]
    rfl

theorem block_term (d : Nat) (plain : NamedLt.Plain cx.st)
    (same : r.use.text = r.binder.text) (hit : Names cx r.names)
    (ref : bvAt cx r.ref = none) (lit : bvAt cx r.lit = none)
    {t : Tm .empty (Pipeline.Model.selfTy .int) .int}
    (init : tr (d+5) .empty (Pipeline.Model.selfTy .int) cx r.value = .ok ⟨.int,t⟩) :
    trBlockAt (d+8) .empty (Pipeline.Model.selfTy .int) cx .bool [r.binding] r.test =
      .ok (Tm.letIn (cx.name r.binder.text) t (r.comparison cx)) := by
  have tail := r.comparison_term d plain same hit ref lit
  rw [trBlockAt,trBlock.eq_def]
  simp only [binding,trLetValue,init,Bind.bind,Except.bind,trBlock.eq_def,tail]
  rfl

theorem predicate (tree : GroupedOperand r.value ps qs xs n) (shape : h.2.body = r.body)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (r.finish ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    let c := NamedLt.bound h last
    ∃ t, GroupedTerm r.value t ∧ statePredFn last .int (fun _ => none) (h.2,0,headerKey h) =
      .ok (Tm.letIn (c.name r.binder.text) t (r.comparison c)) := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,depth,same⟩ := r.inputs tree shape input placed sig
  obtain ⟨loc,_,root,_,ref,lit,_⟩ := r.locations shape placed
  obtain ⟨ranges,paths⟩ := r.ranges tree shape placed
  have safe := fun p => written_no_bv ranges ready body plain scalar (p := p)
  have types := (written_types ranges ready body).1
  obtain ⟨hit,names⟩ := List.forall_mem_append.mp (written_names paths ready body).1
  obtain ⟨t,ordered,init⟩ := grouped_translate tree plain scalar a loc safe
    (.inl (List.forall_mem_append.mp types).2) names 997 (by omega)
  have no : NamedLt.Plain (NamedLt.bound h last).st := by
    rw [show (NamedLt.bound h last).st = last from (Witness.Action.context_frame true h last).1]
    exact plain
  have run := r.block_term 992 no same hit (safe _ (root.trans ref)) (safe _ (root.trans lit)) init
  have count : h.2.selfParam.toList.length + h.2.params.length = 1 := by
    have params := sig.2.2
    unfold Params at params
    split at params
    · rename_i absent empty
      simp [parameterTypes, absent, empty] at arity
    · rename_i self empty
      rw [self, empty]; rfl
    · rename_i _ _ _ absent one
      rw [absent, one]; rfl
    · contradiction
  have checked : (NamedLt.context h last).checkedState h.2 = .ok (NamedLt.bound h last) := by
    simp only [Cx.checkedState,NamedLt.context,plain.effects]; rfl
  unfold NamedLt.context at checked
  refine ⟨t,ordered,?_⟩
  simp only [statePredFn,count,beq_self_eq_true,↓reduceIte,shape,IntLet.body,checked,Bind.bind,Except.bind]
  exact run

end Pipeline.Surface.Tr.Fragment.IntLet
