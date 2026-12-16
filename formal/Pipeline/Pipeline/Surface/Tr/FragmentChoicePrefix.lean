import Pipeline.Surface.Tr.FragmentChoicePredicates

/-! Experimental F0019 / #248. Split the independent next-body judgment
at an arbitrary choice tail. All arms inherit the same post-prefix scope. -/

namespace Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
open _root_.Surface

/-- A source derivation in statement order. A let reads its initializer
before installing its name. A require leaves the environment unchanged.
The index counts precisely the statement nodes charged by the reader. -/
inductive Prefix (s : Schema) (method : Bool) :
    Env → List SStmt → Env → Nat → Prop where
  | done {ρ} : Prefix s method ρ [] ρ 0
  | bind {ρ σ ss p pat e pos x cost} {ann : Option _root_.Surface.TypeExpr}
      {expected : Option SortTy} {v : Typed}
      (name : one p = some x)
      (annotation : ann.mapM (s.resolve method) = some expected)
      (init : expr s method 16 ρ false expected e = some v)
      (matchesType : expected.all (· == v.ty) = true)
      (tail : Prefix s method ((x,v.ty) :: ρ) ss σ cost) :
      Prefix s method ρ (.let_ (.mk (.path p) pat) ann e pos :: ss) σ
        ((node ([leaf,v.size] ++ ann.toList.map (fun _ => leaf))).nodes + cost)
  | require {ρ σ ss c q cost} {v : Typed}
      (test : expr s method 16 ρ false (some .bool) c = some v)
      (flag : v.ty = .bool) (tail : Prefix s method ρ ss σ cost) :
      Prefix s method ρ (.require c q :: ss) σ ((node [v.size]).nodes + cost)

private theorem passed {b : Bool} {u} (ok : (guard b : Option Unit) = some u) : b = true := by
  unfold guard at ok
  split at ok <;> first | assumption | contradiction

variable {s : Schema} {method : Bool} {ss : List SStmt} {ρ : Env} {sp outer : Span}
  {bs : List _root_.Surface.Binder} {es : List SExpr} {g : Graph} {m : String} {src : Source}

/-- Split at any action tail, including prefixes containing annotated
bindings. Keep the running size accumulator through the induction. -/
theorem Prefix.split {sizes want e t}
    (run : Sequential.scanAt 16 s method ρ true want sizes ss e = some t) :
    ∃ σ cost v, Prefix s method ρ ss σ cost ∧ expr s method 16 σ true want e = some v ∧
      t.ty = v.ty ∧ t.size.nodes = 1 + v.size.nodes + cost + (sizes.map (·.nodes)).sum := by
  induction ss generalizing ρ sizes with
  | nil =>
    simp only [Sequential.scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨v,last,rfl⟩ := run
    exact ⟨_,_,v,.done,last,rfl,by simp [node,Nat.add_assoc]⟩
  | cons stmt rest ih =>
    simp only [Sequential.scanAt,List.forIn_cons,pure,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,⟨step,first,after⟩,_,last,eq⟩ := run
    have resume : ∀ env zs, ForInStep.yield (env,zs) = step →
        Sequential.scanAt 16 s method env true want zs rest e = some t := by
      rintro env zs rfl
      simp only [Sequential.scanAt,pure,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq]
      exact ⟨_,after,_,last,eq⟩
    split at first <;> simp only [Option.bind_eq_some_iff,Option.some.injEq] at first
    · obtain ⟨_,name,_,ann,_,init,_,note,next⟩ := first
      obtain ⟨σ,cost,v,line,hit,ty,size⟩ := ih (resume _ _ next)
      subst_vars
      refine ⟨σ,_,v,.bind name ann init (passed note) line,hit,ty,?_⟩
      refine size.trans ?_
      simp only [List.map_cons,List.sum_cons]
      omega
    · obtain ⟨_,_,i,test,_,ok,next⟩ := first
      have flag : i.ty = .bool := by
        have yes := passed ok
        cases z : i.ty <;> rw [z] at yes <;> first | rfl | contradiction
      obtain ⟨σ,cost,v,line,hit,ty,size⟩ := ih (resume _ _ next)
      subst_vars
      refine ⟨σ,_,v,.require test flag line,hit,ty,?_⟩
      refine size.trans ?_
      simp only [List.map_cons,List.sum_cons]
      omega
    · obtain ⟨_,bad,_⟩ := first
      contradiction

theorem Prefix.length_le {σ cost} (line : Prefix s method ρ ss σ cost) :
    ss.length ≤ cost := by
  induction line with
  | done => exact Nat.le_refl _
  | bind _ _ _ _ _ ih => simp only [List.length_cons,node]; omega
  | require _ _ _ ih => simp only [List.length_cons,node]; omega

private theorem choice_input {v}
    (run : expr s method 16 ρ true (some .state) (.mk (.any bs (.arms es)) sp) = some v) :
    bs = [] ∧ es ≠ [] ∧ es.length ≤ 8 ∧
      ∀ e ∈ es, ∃ a, expr s method 15 ρ true (some .state) e = some a ∧ a.ty = .state := by
  cases bs with
  | cons => rw [expr] at run; contradiction
  | nil =>
    rw [expr] at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨_,check,_,visits,_⟩ := run
    have width : es.length ≤ 8 := by
      cases es with
      | nil => exact Nat.zero_le _
      | cons => simpa using (passed check)
    refine ⟨rfl,?_,width,?_⟩
    · intro empty
      subst es
      have bad : false = true := passed check
      contradiction
    intro e mem
    obtain ⟨_,hit⟩ := each_success visits e mem
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
    obtain ⟨a,child,_,ok,_⟩ := hit
    refine ⟨a,child,?_⟩
    have yes := passed ok
    cases z : a.ty <;> rw [z] at yes <;> first | rfl | contradiction

/-- No premise on the statements, binder list, arm count or arm expressions.
The independent reader forbids choice binders and spends one level on the
choice. The bound includes the enclosing block and the entire prefix. -/
theorem prefix_of_valid (v : Valid g m src)
    (shape : src.next.decl.body = .mk ss (.mk (.any bs (.arms es)) sp) outer) :
    bs = [] ∧ es ≠ [] ∧ es.length ≤ 8 ∧
    ∃ n σ cost t, headerPath (n,src.next.decl) = src.next.path ∧
      Prefix src.layout n.isSome (Sequential.locals (n,src.next.decl) []) ss σ cost ∧
      expr src.layout n.isSome 16 σ true (some .state) (.mk (.any [] (.arms es)) sp) = some t ∧
      1 + t.size.nodes + cost ≤ 256 ∧
      ∀ e ∈ es, ∃ a, expr src.layout n.isSome 15 σ true (some .state) e = some a ∧ a.ty = .state := by
  obtain ⟨file,_,n,_,_,hf,mem,path,kinds,_⟩ := selected_headers v
  obtain ⟨t,run,_⟩ := body_inputs v hf (n,src.next.decl) mem
  have cap := Sequential.budgets v hf (n,src.next.decl) mem t run
  have scan : Sequential.scanAt 16 src.layout n.isSome (Sequential.locals (n,src.next.decl) [])
      true (some .state) [] ss (.mk (.any bs (.arms es)) sp) = some t := by
    change block src.layout n.isSome (expr src.layout n.isSome 16)
      (Sequential.locals (n,src.next.decl) []) (src.next.decl.kind == .action)
      (some (resultSort src.next.decl)) src.next.decl.body = some t at run
    have act : src.next.decl.kind = .action := kinds.next
    rw [shape,resultSort,act] at run
    exact run
  obtain ⟨σ,cost,u,line,last,_,size⟩ := Prefix.split scan
  obtain ⟨rfl,nonempty,width,arms⟩ := choice_input last
  refine ⟨rfl,nonempty,width,n,σ,cost,u,path,line,last,?_,arms⟩
  rw [size] at cap
  simpa using cap

/-- The same suffix locations work after lets and requires. Reserve
nine calls for the literal choice translation and one descent per
statement. Initializer and condition subtrees have separate budgets. -/
theorem literal_prefix {rs : List IntRecord} (v : Valid g m src)
    (shape : src.next.decl.body = .mk ss (.mk (.any bs (.arms (rs.map IntRecord.term))) sp) outer) :
    bs = [] ∧ rs ≠ [] ∧ rs.length ≤ 8 ∧ Sites sp rs ∧ ss.length + 9 ≤ 1000 := by
  obtain ⟨rfl,nonempty,width,_,_,_,_,_,line,_,cap,_⟩ := prefix_of_valid v shape
  obtain ⟨_,_,n,_,_,hf,mem,_⟩ := selected_headers v
  have placed := (header_ranges v.2.1 hf).1 (n,src.next.decl) mem
  have small := line.length_le
  rw [List.length_map] at width
  refine ⟨rfl,?_,width,sites_of_location (sp := sp) (rs := rs) (placed.tail shape),by omega⟩
  intro eq
  subst rs
  exact nonempty rfl

/-- At the empty-prefix endpoint, allow arbitrary binder and literal lists
in the source shape. Validity supplies both missing preconditions. -/
theorem complete_from_lists {rs : List IntRecord} (v : Valid g m src)
    (init : Initialization src.init.decl.body)
    (allow : Comparison.Body src.constraint.decl.body) (inv : Comparison.Body src.invariant.decl.body)
    (shape : src.next.decl.body = .mk [] (.mk (.any bs (.arms (rs.map IntRecord.term))) sp) outer) :
    ∃ n last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      t.model.M.next = action rs ∧
      CompareGuards.Recorded src.layout (n,src.next.decl) (marks rs) last := by
  obtain ⟨rfl,nonempty,_,sites,_⟩ := literal_prefix v shape
  cases rs with
  | nil => exact (nonempty rfl).elim
  | cons first rest =>
    exact complete_with_headers (sp := sp) (outer := outer) (first := first) (rest := rest)
      v (Comparison.headers v init allow inv) shape sites

end Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
