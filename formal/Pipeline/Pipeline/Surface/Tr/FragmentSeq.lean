import Pipeline.Surface.Tr.FragmentTailTr

/-! # Experimental F0019 / #248, dependent integer lets in one predicate scope -/

namespace Pipeline.Surface.Tr.Fragment.Sequential
open _root_.Surface Mixed LocalTail

structure Binding where
  binder : Ident
  lhs : Span
  pat : Span
  value : SExpr
  span : Span

def Binding.stmt (b : Binding) : SStmt :=
  .let_ (.mk (.path ⟨[b.binder],b.lhs⟩) b.pat) none b.value b.span

/-- Syntax after the first binder. Only bare copy initializers and
otherwise ambiguous equalities need a numeric anchor. Other path
occurrences are unrestricted. In particular no freshness is required. -/
inductive More : List String → List SStmt → SExpr → Writes → Prop where
  | done {ns x e w n} (mem : x ∈ ns) (test : Test x e w n) : More ns [] e w
  | step (b : Binding) {ns x ss e u v flat n} (mem : x ∈ ns) (anchor : numeric x b.value = true)
      (tree : Operand b.value u flat n) (rest : More (b.binder.text :: ns) ss e v) :
      More ns (b.stmt :: ss) e (u.thenWrite v)

structure Form where
  first : Binding
  rest : List SStmt
  test : SExpr
  outer : Span

def Form.body (f : Form) : _root_.Surface.Block := .mk (f.first.stmt :: f.rest) f.test f.outer

variable {e : SExpr} {w u v lf : Writes} {n a : Nat} {x : String} {s : Schema} {h : Header}
  {ns : List String} {ss : List SStmt}

def locals (h : Header) (ns : List String) : Env :=
  ns.map (·,SortTy.int) ++ (formalNames h.2).map (·,SortTy.state)

def Known (ns : List String) (w : Writes) := ∀ p ∈ w.names, p.2 ∈ ns

private theorem path_iff (r : LocalRef) {want t}
    (hit : resolveValue s (locals h ns) ⟨[r.use],r.path⟩ want = some t) :
    t = .int ↔ r.use.text ∈ ns := by
  induction ns with
  | cons y ys ih =>
    change resolveValue s ((y,.int) :: locals h ys) _ _ = _ at hit
    by_cases eq : r.use.text = y
    · simp only [resolveValue,List.lookup_cons,eq,beq_self_eq_true,pure,Option.some.injEq] at hit
      simp [← hit,eq]
    · simp only [List.mem_cons,eq,false_or]
      apply ih
      simpa only [resolveValue,List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using hit
  | nil =>
    simp only [List.not_mem_nil,iff_false]
    rintro rfl
    have formals : ∀ x, (locals h []).lookup x ≠ some .int := by
      intro x
      simp only [locals,List.map_nil,List.nil_append]
      induction formalNames h.2 with
      | nil => simp
      | cons y ys ih => simp only [List.map_cons,List.lookup_cons]; split <;> simp_all
    simp only [resolveValue] at hit
    split at hit
    · rename_i ty eq
      cases hit
      exact (formals _ eq).elim
    · unfold constructor at hit
      simp only [List.map_cons,List.map_nil] at hit
      split at hit <;> try split at hit <;> try solve | simp [pure] at hit
      all_goals
        obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
        first | split at rest <;> simp [pure] at rest | simp [pure] at rest

private theorem known_pair (hu : Known ns u) (hv : Known ns v) :
    Known ns (u.thenWrite v) ∧ Known ns (v.thenWrite u) :=
  ⟨List.forall_mem_append.mpr ⟨hv,hu⟩,List.forall_mem_append.mpr ⟨hu,hv⟩⟩

private theorem known_visits (l r) (hu : Known ns u) (hv : Known ns v) : Known ns (visits l r u v) := by
  unfold visits
  split <;> first | exact (known_pair hu hv).2 | exact (known_pair hu hv).1

theorem operand_input (tree : Operand e w lf n) {m d t want} (mem : x ∈ ns)
    (run : expr s m d (locals h ns) false want e = some t) :
    n ≤ d ∧ (numeric x e = true → t.ty = .int) ∧
      (t.ty = .int → Known ns w ∧ Known ns lf) := by
  induction tree generalizing d t want with
  | use p =>
    cases d with
    | zero => contradiction
    | succ d =>
      unfold LocalRef.name at run
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,hit,rfl⟩ := run
      have both := path_iff (h := h) (ns := ns) p hit
      refine ⟨by omega,?_,fun ty => ⟨List.forall_mem_singleton.mpr (both.mp ty),by simp [Known]⟩⟩
      intro eq
      change (p.use.text == x) = true at eq
      exact both.mpr ((beq_iff_eq.mp eq).symm ▸ mem)
  | lit | negative =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,_,rfl⟩ := run
      exact ⟨by omega,fun _ => rfl,by simp [Known]⟩
  | pair _ arith _ _ _ il ir | more _ arith _ _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,left,right,ok⟩ := split run
      obtain ⟨i,j,k⟩ := ints arith ok
      obtain ⟨p,_,bl⟩ := il left
      obtain ⟨q,_,br⟩ := ir right
      refine ⟨by omega,fun _ => k,fun _ => ?_⟩
      first
      | refine ⟨known_visits _ _ (bl i).1 (br j).1,?_⟩
        unfold first
        split
        · exact (known_pair (bl i).1 (br j).1).1
        · exact known_visits _ _ (bl i).1 (br j).1
      | exact ⟨(known_pair (bl i).2 (br j).1).1,(known_pair (bl i).2 (br j).1).1⟩

theorem test_input (tree : Test x e w n) {m action want t} (mem : x ∈ ns)
    (run : expr s m 16 (locals h ns) action want e = some t) :
    n ≤ 16 ∧ t.ty = .bool ∧ Known ns w := by
  cases tree with
  | compare sp cmp left right =>
    obtain ⟨i,j,_,_,a,b,ok⟩ := split run
    obtain ⟨p,li,bl⟩ := operand_input left (h := h) mem a
    obtain ⟨q,rj,br⟩ := operand_input right (h := h) mem b
    have same := agree ok
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
    refine ⟨by omega,?_,?_⟩
    · rcases cmp with rfl | ⟨rfl,_⟩ <;> cases il : i.ty <;> rw [il] at ret <;>
        first | contradiction | exact (Option.some.inj ret).symm
    · have lhs : i.ty = .int := by
        rcases cmp with rfl | ⟨_,anchor⟩
        · cases il : i.ty <;> rw [il] at ret <;> first | rfl | contradiction
        · exact anchor.elim li (fun r => same.mpr (rj r))
      exact known_visits _ _ (bl lhs).1 (br (same.mp lhs)).1

/-- Inverting the independent block loop requires retaining its running
size accumulator. At the empty accumulator this is definitionally block. -/
def scanAt (d : Nat) (s : Schema) (method : Bool) (env : Env) (action : Bool) (want : Option SortTy)
    (sizes : List Size) (stmts : List SStmt) (tail : SExpr) : Option Typed := do
  let infer := expr s method d
  let mut locals := env
  let mut sizes := sizes
  for stmt in stmts do
    match stmt with
    | .let_ (.mk (.path p) _) ann v _ =>
      let x ← one p
      let expected ← ann.mapM (s.resolve method)
      let value ← infer locals false expected v
      guard (expected.all (· == value.ty))
      locals := (x, value.ty) :: locals
      sizes := node ([leaf, value.size] ++ ann.toList.map (fun _ => leaf)) :: sizes
    | .require cond _ =>
      guard action
      let c ← infer locals false (some .bool) cond
      guard (c.ty == .bool)
      sizes := node [c.size] :: sizes
    | _ => none
  let result ← infer locals action want tail
  return ⟨result.ty, node (result.size :: sizes)⟩

theorem scanAt_step {d} (b : Binding) {m env action want sizes t}
    (run : scanAt d s m env action want sizes (b.stmt :: ss) e = some t) :
    ∃ i, expr s m d env false none b.value = some i ∧
      scanAt d s m ((b.binder.text,i.ty) :: env) action want
        (node [leaf,i.size] :: sizes) ss e = some t := by
  simp only [scanAt,Binding.stmt,List.forIn_cons,Option.mapM_none,pure,
    Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨_,⟨_,⟨_,name,i,init,_,_,rfl⟩,after⟩,_,last,rfl⟩ := run
  simp only [one,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at name
  obtain ⟨_,_,rfl⟩ := name
  refine ⟨i,init,?_⟩
  simp only [scanAt,pure,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq]
  exact ⟨_,after,_,last,rfl⟩

private abbrev scan := scanAt 16

private theorem scan_step (b : Binding) {m env action want sizes t}
    (run : scan s m env action want sizes (b.stmt :: ss) e = some t) :
    ∃ i, expr s m 16 env false none b.value = some i ∧
      scan s m ((b.binder.text,i.ty) :: env) action want
        (node [leaf,i.size] :: sizes) ss e = some t :=
  scanAt_step b run

/-- These are consequences of the source judgment in the evolving
environment. The checker and translation proofs consume the same facts. -/
inductive Resolved : List String → List SStmt → SExpr → Writes → Prop where
  | done {ns : List String} {x e w n} (test : Test x e w n) (depth : n ≤ 16) (hit : Known ns w) :
      Resolved ns [] e w
  | step (b : Binding) {ns : List String} {ss e u v flat n} (tree : Operand b.value u flat n)
      (depth : n ≤ 16) (hit : Known ns u) (rest : Resolved (b.binder.text :: ns) ss e v) :
      Resolved ns (b.stmt :: ss) e (u.thenWrite v)

private theorem result (more : More ns ss e w) {m env action want sizes t}
    (run : scan s m env action want sizes ss e = some t) :
    t.ty = .bool ∧ ss.length + (sizes.map (·.nodes)).sum ≤ t.size.nodes := by
  induction more generalizing env sizes with
  | done _ test =>
    simp only [scan,scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨i,last,rfl⟩ := run
    refine ⟨?_,by simp [node]; omega⟩
    cases test with
    | compare _ cmp =>
      obtain ⟨i,_,_,_,_,_,ok⟩ := LocalTail.split last
      obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
      rcases cmp with rfl | ⟨rfl,_⟩ <;> cases il : i.ty <;> rw [il] at ret <;>
        first | contradiction | exact (Option.some.inj ret).symm
  | step b _ _ _ _ ih =>
    obtain ⟨_,_,rest⟩ := scan_step b run
    obtain ⟨ty,len⟩ := ih rest
    refine ⟨ty,?_⟩
    simp only [node,List.map_cons,List.sum_cons,List.length_cons] at len ⊢
    omega

private theorem resolve (more : More ns ss e w) {m action want sizes t}
    (run : scan s m (locals h ns) action want sizes ss e = some t) : Resolved ns ss e w := by
  induction more generalizing sizes with
  | done mem test =>
    simp only [scan,scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    obtain ⟨d,_,hit⟩ := test_input test mem last
    exact .done test d hit
  | step b mem anchor tree _ ih =>
    obtain ⟨_,init,rest⟩ := scan_step b run
    obtain ⟨d,ty,hit⟩ := operand_input tree mem init
    rw [ty anchor] at rest
    exact .step b tree d (hit (ty anchor)).1 (ih rest)

def Budget (s : Schema) (h : Header) := ∀ t,
  block s h.1.isSome (expr s h.1.isSome 16) (locals h []) (h.2.kind == .action)
    (some (resultSort h.2)) h.2.body = some t → t.size.nodes ≤ 256

theorem Form.inputs (f : Form) {ps qs xs}
    (tree : GroupedOperand f.first.value ps qs xs a)
    (more : More [f.first.binder.text] f.rest f.test w)
    (shape : h.2.body = f.body) (input : BodyInput s h)
    (placed : Syntax.Placed h.2) (sig : Signature s h) :
    Input s h f.first.value ∧ a ≤ 16 ∧ (Budget s h → f.rest.length ≤ 256) ∧
      ∀ label, s.fields = [(label,.int)] → Resolved [f.first.binder.text] f.rest f.test w := by
  obtain ⟨t,run,ty⟩ := input
  have lim := fun lim : Budget s h => lim t run
  rw [shape] at run
  obtain ⟨i,init,rest⟩ := scan_step (s := s) (m := h.1.isSome) (env := locals h [])
    (action := h.2.kind == .action) (want := some (resultSort h.2)) (sizes := [])
    (ss := f.rest) (e := f.test) (t := t) f.first run
  obtain ⟨bool,len⟩ := result more rest
  refine ⟨⟨placed,sig,?_,16,_,_,_,init⟩,grouped_bound (s := s) (h := h) tree init,
    fun b => by have := lim b; omega,?_⟩
  · simp only [bool,resultSort] at ty
    cases k : h.2.kind <;> simp [k] at ty ⊢ <;> contradiction
  · intro label fields
    rw [init_int tree fields init] at rest
    exact resolve (h := h) more rest

private theorem size_mem {α} {f : α → Option Size} {is : List α} {zs}
    (run : is.mapM f = some zs) : ∀ i ∈ is, ∃ z, f i = some z ∧ z.nodes ≤ (node zs).nodes := by
  induction is generalizing zs with
  | nil => simp
  | cons i is ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨z,hit,rest,rs,rfl⟩ := run
    refine List.forall_mem_cons.mpr ⟨⟨z,hit,by simp [node]; omega⟩,?_⟩
    intro j mem
    obtain ⟨v,ok,le⟩ := ih rs j mem
    refine ⟨v,ok,Nat.le_trans le ?_⟩
    simp [node]

private theorem budget {s q o f n} (h : functionSize s q (Option.isSome o) f = some n)
    (small : n.nodes ≤ 256) : Budget s (o, f) := by
  intro u run
  unfold functionSize at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, ps⟩ := h
  split at ps <;> try contradiction
  all_goals
    rename_i self args
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at ps
    first | obtain ⟨_, rfl, ps⟩ := ps | obtain ⟨_, _, _, rfl, ps⟩ := ps
    obtain ⟨_, _, t, checked, _, _, rfl⟩ := ps
    simp only [locals,List.map_nil,List.nil_append,formalNames,self,args] at run
    have same : some t = some u := checked.symm.trans run
    cases same
    simp only [node,List.map_cons,List.sum_cons] at small
    omega

/-- The existing node budget pays for every translation step, including
each shadowed binder, in free functions and methods alike. -/
theorem budgets {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) :
    ∀ h ∈ f.ast.items.flatMap headers, Budget src.layout h := by
  have limit := v.2.2.1
  have h := v.1
  unfold read at h
  rw [hf] at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, parts, rfl⟩ := h
  intro a ha
  obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨_, pi, bound⟩ := size_mem parts i hi
  cases i <;> simp only [headers, List.mem_nil_iff, List.mem_singleton] at ha <;> try contradiction
  · obtain ⟨fn, mem, rfl⟩ := List.mem_map.mp ha
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at pi
    obtain ⟨_, _, _, methods, rfl⟩ := pi
    obtain ⟨_, got, le⟩ := size_mem methods fn mem
    exact budget got (Nat.le_trans le (Nat.le_trans bound limit))
  · subst a
    exact budget pi (Nat.le_trans bound limit)

end Pipeline.Surface.Tr.Fragment.Sequential
