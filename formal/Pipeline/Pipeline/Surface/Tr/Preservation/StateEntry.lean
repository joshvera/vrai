import Pipeline.Surface.Tr.Preservation.ChoiceBridge
import Pipeline.Surface.Tr.Preservation.Source

/-! # Experimental F0019 / #249, state inputs and complete record returns

The selected action can bind its state as a receiver or as a named local.
Keep the source binder and translator context paired independently of the
number, types and order of state fields.
-/

namespace Pipeline.Surface.Tr.Fragment.Witness
open _root_.Surface

/-- Explicit field expressions in written order, with their original spans. -/
def retFields (owner : _root_.Surface.Path) (fields : List (Ident × SExpr)) (sp : Span) : SExpr :=
  .mk (.struct owner [] (fields.map fun p => (p.1,some p.2)) none) sp

end Pipeline.Surface.Tr.Fragment.Witness

namespace Pipeline.Surface.Tr.Fragment.Preservation.StateEntry
open _root_.Surface TypedTLA

theorem ret_singleton (lo hi : Nat) (e : SExpr) :
    Witness.retFields (Witness.path "S" lo) [(Witness.ident "n" (lo+4),e)] ⟨lo,hi⟩ = Witness.ret lo hi e := rfl

/-- Validity decides the admissible inputs before imposing any schema or body grammar. -/
theorem selected_input {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ o : Option Ident, headerPath (o,src.next.decl) = src.next.path ∧
      ((∃ p, src.next.decl.selfParam = some ⟨.move,p⟩ ∧
             src.next.decl.params = [] ∧ o.isSome = true) ∨
       (∃ x t sp, src.next.decl.selfParam = none ∧
             src.next.decl.params = [.mk x t sp] ∧ src.layout.resolve o.isSome t = some .state)) := by
  obtain ⟨file,_,o,_,_,hf,mem,path,_⟩ := Reuse.selected_headers v
  obtain ⟨_,_,model,spec,_⟩ := request_paths v hf
  have targets := Inventory.targets v hf model spec
  have arity := targets.next.arity 0
  rw [ite_eq_right (mt beq_iff_eq.mp targets.kinds.distinct)] at arity
  have params : Params src.layout o.isSome src.next.decl :=
    ((signature_inputs v hf).typed _ mem).2.2
  refine ⟨o,path,?_⟩
  cases self : src.next.decl.selfParam with
  | none =>
    cases args : src.next.decl.params with
    | nil =>
      rw [parameterTypes,self,args] at arity
      change ([] : List Check.Ty) = [.def_ 0] at arity
      cases arity
    | cons a tail =>
      cases a with
      | mk x t sp =>
        cases tail with
        | nil =>
          rw [Params,self,args] at params
          exact .inr ⟨x,t,sp,rfl,rfl,params⟩
        | cons b rest =>
          rw [Params,self,args] at params
          exact False.elim params
  | some b =>
    obtain ⟨mode,p⟩ := b
    cases mode with
    | move =>
      cases args : src.next.decl.params with
      | nil =>
        rw [Params,self,args] at params
        exact .inl ⟨p,rfl,rfl,params⟩
      | cons a rest =>
        rw [Params,self,args] at params
        exact False.elim params
    | borrow =>
      cases args : src.next.decl.params <;> rw [Params,self,args] at params <;>
        exact False.elim params

/-- Adding ordinary parameters beside a receiver contradicts the current
selected header judgment for every schema. -/
theorem receiver_has_no_extra {g : Graph} {m : String} {src : Source}
    (v : Valid g m src) (recv : src.next.decl.selfParam.isSome = true) :
    src.next.decl.params = [] := by
  obtain ⟨_,_,accepted⟩ := selected_input v
  rcases accepted with ⟨_,_,args,_⟩ | ⟨_,_,_,no,_⟩
  · exact args
  · simp [no] at recv

/-- The translator maps the named local to its state slot. -/
theorem named_context {cx : Cx} {f : SFn} {x t sp}
    (plain : cx.st.effects = []) (no : f.selfParam = none) (args : f.params = [.mk x t sp]) :
    formalNames f = [x.text] ∧ cx.checkedState f = .ok (cx.bindVar x.text "self") := by
  constructor
  · simp [formalNames,no,args]
  · simp only [Cx.checkedState,plain,Cx.bindState,no,args] <;> rfl

/-- Record exactly which form introduced the source local. -/
inductive Input (s : Schema) (method : Bool) (f : SFn) : String → (Cx → Cx) → Prop where
  | moved {p} (recv : f.selfParam = some ⟨.move,p⟩)
      (args : f.params = []) (owner : method = true) :
      Input s method f "self" (fun cx => { cx with self := some "self" })
  | named {x t sp} (no : f.selfParam = none) (args : f.params = [.mk x t sp])
      (state : s.resolve method t = some .state) :
      Input s method f x.text (fun cx => cx.bindVar x.text "self")

theorem Input.enter {s method f x bind} (i : Input s method f x bind) :
    formalNames f = [x] ∧ (∀ r, entry f r = [(x,.state r)]) ∧
    ∀ cx : Cx, cx.st.effects = [] → cx.checkedState f = .ok (bind cx) := by
  cases i with
  | moved recv args owner =>
    refine ⟨by simp [formalNames,recv],fun r => by simp [entry,args],?_⟩
    intro cx plain
    simp only [Cx.checkedState,plain,Cx.bindState,recv] <;> rfl
  | named no args state =>
    refine ⟨by simp [formalNames,no,args],fun r => by simp [entry,args],?_⟩
    intro cx plain
    exact (named_context (cx := cx) (f := f) plain no args).2

def base (b : Binding) (st : Check.St) : Cx :=
  { st, unit := 0, key := "::".intercalate b.path, fn := b.decl.name.text,
    stack := [b.decl.name.text] }

/-- A single binder for the independently read body, every input record, and
the production step translator. The equation retains errors from the block. -/
theorem selected_state_entry {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ (o : Option Ident) (x : String) (bind : Cx → Cx),
      headerPath (o,src.next.decl) = src.next.path ∧
      Input src.layout o.isSome src.next.decl x bind ∧
      formalNames src.next.decl = [x] ∧
      (∀ r, entry src.next.decl r = [(x,.state r)] ∧
        successors src r = run src.layout src.next [(x,.state r)]) ∧
      ∀ (st : Check.St), st.effects = [] → ∀ (S : TypedTLA.Ty) (Γ : TyEnv)
        (ss : List SStmt) (tail : SExpr) (outer : Span), src.next.decl.body = .mk ss tail outer →
        stepActOf st S src.next.resolved Γ true =
          trBlockA 1000 .empty Γ (bind (base src.next st)) _ (Alg.act .empty S) (Out.top S) ss tail := by
  obtain ⟨o,path,accepted⟩ := selected_input v
  have selected : ∃ x bind, Input src.layout o.isSome src.next.decl x bind := by
    rcases accepted with ⟨p,recv,args,owner⟩ | ⟨x,t,sp,no,args,state⟩
    · exact ⟨_,_,.moved recv args owner⟩
    · exact ⟨_,_,.named no args state⟩
  obtain ⟨x,bind,i⟩ := selected
  obtain ⟨names,source,checked⟩ := i.enter
  refine ⟨o,x,bind,path,i,names,?_,?_⟩
  · intro r
    exact ⟨source r,congrArg (run src.layout src.next) (source r)⟩
  · intro st plain S Γ ss tail outer body
    have bound := checked (base src.next st) plain
    exact ChoiceBridge.stepActOf_receiver_block S Γ
      (st := st) (u := 0) (key := "::".intercalate src.next.path)
      (f := src.next.decl) (bound := bind (base src.next st)) bound body

/-- The completeness guard runs before any field expression is checked. -/
theorem record_width {s : Schema} {method infer env path fs out}
    (ok : record s method infer env path fs = some out) : fs.length = s.fields.length := by
  unfold record at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,accepted,_⟩ := ok
  unfold guard at accepted
  split at accepted <;> try contradiction
  rename_i pass
  exact eq_of_beq (Bool.and_eq_true_iff.mp pass).1

theorem old_return_width {s : Schema} {method d env lo hi e out}
    (ok : expr s method (d+1) env true (some .state) (Witness.ret lo hi e) = some out) :
    s.fields.length = 1 := by
  change record s method (expr s method d) env (Witness.path "S" lo)
    [(Witness.ident "n" (lo+4),some e)] = some out at ok
  exact (record_width ok).symm

/-- Evaluate the actual field checker once per occurrence, in written order. -/
private theorem assemble (fs : List (Ident × SExpr))
    (check : Ident × Option SExpr → Option Size)
    (each : ∀ x e, (x,e) ∈ fs → ∃ sz, check (x,some e) = some sz) :
    ∃ sizes, ((fs.map fun p => (p.1,some p.2)).mapM check).bind
      (fun xs => some (⟨.state,node xs⟩ : Typed)) = some ⟨.state,node sizes⟩ := by
  have ok : ∃ xs, (fs.map fun p => (p.1,some p.2)).mapM check = some xs := by
    induction fs with
    | nil => exact ⟨[],rfl⟩
    | cons a fs ih =>
      obtain ⟨x,e⟩ := a
      obtain ⟨sz,hit⟩ := each x e (.head _)
      obtain ⟨xs,rest⟩ := ih (fun y v mem => each y v (.tail _ mem))
      refine ⟨sz :: xs,?_⟩
      simp only [List.map_cons,List.mapM_cons,hit,rest,Option.bind_eq_bind,Option.bind_some,pure]
  obtain ⟨xs,run⟩ := ok
  exact ⟨xs,by simp only [run,Option.bind_some]⟩

/-- Check explicit integer returns for arbitrary field lists. The schema can
list the fields in a different order. Every supplied name must resolve, and
each expression is checked at the same child depth. -/
theorem complete_return {s : Schema} {method : Bool} {d : Nat} {env : Env}
    {owner : _root_.Surface.Path} {name : String} (sp : Span) (fs : List (Ident × SExpr))
    (readOwner : one owner = some name)
    (owns : (if name == "Self" then method else name == s.state) = true)
    (width : fs.length = s.fields.length) (unique : (fs.map fun p => p.1.text).Nodup)
    (fields : ∀ x e, (x,e) ∈ fs → s.fields.lookup x.text = some .int ∧
      ∃ sz, expr s method d env false (some .int) e = some ⟨.int,sz⟩) :
    ∃ sizes, expr s method (d+1) env true (some .state) (Witness.retFields owner fs sp) =
      some ⟨.state,node sizes⟩ := by
  let written := fs.map fun p => (p.1,some p.2)
  have guardOk {b : Bool} (ok : b = true) : (guard b : Option Unit) = some () := by
    subst b
    rfl
  have cardinality : (written.length == s.fields.length &&
      (written.map fun p => p.1.text).Nodup) = true := by
    simp [written,width,Function.comp_def,unique]
  change ∃ sizes, record s method (expr s method d) env owner written =
    some ⟨.state,node sizes⟩
  unfold record
  simp only [Option.bind_eq_bind,readOwner,Option.bind_some,guardOk owns,guardOk cardinality]
  apply assemble fs
  intro x e mem
  obtain ⟨key,sz,checked⟩ := fields x e mem
  refine ⟨sz,?_⟩
  simp only [key,Option.bind_some,checked]
  rfl

/-- A family requiring only names, cardinality and integer bounds. -/
theorem literal_return {s : Schema} (method : Bool) (d : Nat) (env : Env)
    {owner : _root_.Surface.Path} {name : String} (sp : Span) (xs : List (Ident × Int × Span))
    (readOwner : one owner = some name)
    (owns : (if name == "Self" then method else name == s.state) = true)
    (width : xs.length = s.fields.length) (unique : (xs.map fun p => p.1.text).Nodup)
    (fields : ∀ p ∈ xs, s.fields.lookup p.1.text = some .int ∧ i64 p.2.1 = true) :
    ∃ sizes, expr s method (d+2) env true (some .state) (Witness.retFields owner
      (xs.map fun p => (p.1,ChoiceBridge.lit p.2.1 p.2.2)) sp) = some ⟨.state,node sizes⟩ := by
  apply complete_return sp _ readOwner owns
  · simpa only [List.length_map] using width
  · simpa only [List.map_map,Function.comp_def] using unique
  · intro x e mem
    obtain ⟨p,inside,eq⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨hit,fit⟩ := fields p inside
    refine ⟨hit,leaf,?_⟩
    simp only [ChoiceBridge.lit,expr,fit] <;> rfl

def pair : Schema := ⟨"S",[],[("n",.int),("k",.int)]⟩

def project (field : String) (lo : Nat) : SExpr :=
  .mk (.field (Witness.ref "r" lo) (Witness.ident field (lo+2))) ⟨lo,lo+3⟩

def pairReturn (last : String) : SExpr :=
  Witness.retFields (Witness.path "S" 0)
    [(Witness.ident "n" 4,project "n" 7),(Witness.ident last 12,project "k" 15)] ⟨0,20⟩

theorem width_control :
    (expr pair false 3 [("r",.state)] true (some .state) (pairReturn "k")).isSome = true ∧
    expr pair false 3 [("r",.state)] true (some .state)
      (Witness.ret 0 12 (project "n" 7)) = none ∧
    expr pair false 3 [("r",.state)] true (some .state) (pairReturn "n") = none ∧
    expr pair false 3 [("self",.state)] true (some .state) (pairReturn "k") = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Preservation.StateEntry
