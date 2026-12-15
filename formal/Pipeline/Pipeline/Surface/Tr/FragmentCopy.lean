import Pipeline.Surface.Tr.FragmentEntry

/-! # Experimental F0019 / #248, integer demand through sequential copies -/

namespace Pipeline.Surface.Tr.Fragment.Copy
open _root_.Surface Mixed LocalTail Sequential
open Scope (Anchor resolved)

/-- A read can be surrounded by empty scopes. None binds the read. -/
inductive Read (r : LocalRef) : SExpr → Prop where
  | bare : Read r r.name
  | group {e} (body sp) (inner : Read r e) : Read r (.mk (.block (.mk [] e body)) sp)

/-- A chain ends at either operand of less-than. Following a copy
changes the name we need. Skipping a binding may not cross a shadow. -/
inductive Demand : String → List SStmt → SExpr → Prop where
  | left (r : LocalRef) {rhs} (sp) : Demand r.use.text [] (.mk (.binary .lt r.name rhs) sp)
  | right (r : LocalRef) {lhs} (sp) : Demand r.use.text [] (.mk (.binary .lt lhs r.name) sp)
  | via (b : Sequential.Binding) (r : LocalRef) {ss e} (read : Read r b.value)
      (rest : Demand b.binder.text ss e) : Demand r.use.text (b.stmt :: ss) e
  | skip (b : Sequential.Binding) {x ss e} (other : x ≠ b.binder.text)
      (rest : Demand x ss e) : Demand x (b.stmt :: ss) e

section
variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt} {e : SExpr}
  {x : String} {r : LocalRef} {w : Writes} {n : Nat} {outer : Span}

theorem group_input {env m d want t body sp}
    (run : expr s m (d+1) env false want (.mk (.block (.mk [] e body)) sp) = some t) :
    ∃ i, expr s m d env false want e = some i ∧ t.ty = i.ty ∧ i.size.nodes < t.size.nodes := by
  rw [expr] at run
  simp only [block,List.forIn_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.bind_some,pure,Option.some.injEq] at run
  obtain ⟨_,⟨i,hit,rfl⟩,rfl⟩ := run
  exact ⟨i,hit,rfl,by simp [node]; omega⟩

theorem Read.resolve (read : Read r e) {env m d t want}
    (run : expr s m d env false want e = some t) :
    resolveValue s env ⟨[r.use],r.path⟩ want = some t.ty := by
  induction read generalizing d t with
  | bare =>
    cases d with
    | zero => contradiction
    | succ =>
      rw [LocalRef.name,expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,hit,rfl⟩ := run
      exact hit
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,hit,ty,_⟩ := group_input run
      rw [ty]
      exact ih hit

private theorem lexical {env : Env} {a b : SortTy} {want}
    (found : env.lookup r.use.text = some a)
    (hit : resolveValue s env ⟨[r.use],r.path⟩ want = some b) : a = b := by
  simpa only [resolveValue,found,pure,Option.some.injEq] using hit

/-- No freshness relative to constructors, formals or older locals.
The lookup here is in the environment *before* the next statement. -/
theorem Demand.integer (needs : Demand x ss e) {env m action want sizes t a}
    (found : List.lookup x env = some a)
    (run : scanAt 16 s m env action want sizes ss e = some t) : a = .int := by
  induction needs generalizing env sizes a with
  | left r sp | right r sp =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,tail,_⟩ := run
    obtain ⟨i,j,_,_,left,right,ok⟩ := LocalTail.split tail
    have both : i.ty = .int ∧ j.ty = .int := by
      have same := agree ok
      obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
      cases hi : i.ty <;> rw [hi] at ret <;> first | contradiction | exact ⟨rfl,same.mp hi⟩
    first
    | exact (lexical found ((Read.bare (r := r)).resolve left)).trans both.1
    | exact (lexical found ((Read.bare (r := r)).resolve right)).trans both.2
  | via b r read _ ih =>
    obtain ⟨_,init,tail⟩ := scanAt_step b run
    exact (lexical found (read.resolve init)).trans (ih (by simp) tail)
  | skip b other _ ih =>
    obtain ⟨_,_,tail⟩ := scanAt_step b run
    exact ih (by simp [List.lookup_cons,beq_eq_false_iff_ne.mpr other,found]) tail

theorem demanded (b : Sequential.Binding) (read : Read r b.value) (needs : Demand b.binder.text ss e)
    {env : Env} {m action want sizes t}
    (run : scanAt 16 s m (env ++ Sequential.locals h []) action want sizes (b.stmt :: ss) e =
      some t) : r.use.text ∈ env.map Prod.fst := by
  obtain ⟨i,init,tail⟩ := scanAt_step b run
  have hit := read.resolve init
  rw [needs.integer (a := i.ty) (by simp) tail] at hit
  exact Many.integer_path r hit

/-- A missing formal and constructor leave only earlier bindings.
This also covers dead copies and uses that do not force a number. -/
def NoFallback (s : Schema) (h : Header) (r : LocalRef) :=
  (Sequential.locals h []).lookup r.use.text = none ∧ constructor s ⟨[r.use],r.path⟩ none = none

theorem local_only (absent : NoFallback s h r) {t}
    (hit : resolveValue s (Sequential.locals h ns) ⟨[r.use],r.path⟩ none = some t) :
    r.use.text ∈ ns := by
  induction ns with
  | nil => simp only [resolveValue,absent.1,absent.2] at hit; contradiction
  | cons y ys ih =>
    change resolveValue s ((y,.int) :: Sequential.locals h ys) _ _ = _ at hit
    by_cases eq : r.use.text = y
    · exact List.mem_cons.mpr (.inl eq)
    · refine List.mem_cons.mpr (.inr (ih ?_))
      simpa only [resolveValue,List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using hit

theorem no_first (b : Sequential.Binding) (read : Read r b.value)
    (needs : Demand b.binder.text ss e) {m action want sizes t} :
    scanAt 16 s m (Sequential.locals h []) action want sizes (b.stmt :: ss) e ≠ some t := by
  intro run
  exact List.not_mem_nil (demanded (env := []) (h := h) b read needs run)

end

/-- Earlier numeric evidence still suffices for dead copies. A
demanded copy has no membership premise, including at entry. -/
inductive Body (s : Schema) (h : Header) : List String → List SStmt → SExpr → Prop where
  | done {ns e} (test : Many.Body ns [] e) : Body s h ns [] e
  | step (b : Sequential.Binding) {ns ss e} (anchor : Anchor ns b.value)
      (init : Many.Value none ns b.value) (rest : Body s h (b.binder.text :: ns) ss e) :
      Body s h ns (b.stmt :: ss) e
  | copy (b : Sequential.Binding) (r : LocalRef) {ns ss e} (read : Read r b.value)
      (used : Demand b.binder.text ss e ∨ NoFallback s h r ∨ r.use.text ∈ ns)
      (rest : Body s h (b.binder.text :: ns) ss e) : Body s h ns (b.stmt :: ss) e

inductive Init (s : Schema) (h : Header) (ns : List String) : SExpr → Writes → Nat → Prop where
  | value {e w flat n} (tree : Many.Layer (resolved s h) none ns e w flat n) : Init s h ns e w n
  | group {e w n} (body sp) (child : Init s h ns e w n) :
      Init s h ns (.mk (.block (.mk [] e body)) sp) (w.mark sp .number) (n+1)

inductive Checked (s : Schema) (h : Header) :
    List String → List SStmt → SExpr → Writes → Nat → Prop where
  | done {ns e w n} (test : Many.Test ns (resolved s h) e w n) : Checked s h ns [] e w n
  | step (b : Sequential.Binding) {ns ss e u v i j} (tree : Init s h ns b.value u i)
      (rest : Checked s h (b.binder.text :: ns) ss e v j) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v) (max i j + 1)

variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt} {e : SExpr}
  {x : String} {r : LocalRef} {w : Writes} {n : Nat} {outer : Span}

theorem Read.derive (read : Read r e) {m d t}
    (hit : r.use.text ∈ ns) (run : expr s m d (Sequential.locals h ns) false none e = some t) :
    t.ty = .int ∧ ∃ w n, Init s h ns e w n ∧ n ≤ t.size.nodes + 16 := by
  have num := (path_iff r (read.resolve run)).mpr hit
  refine ⟨num,?_⟩
  clear num
  induction read generalizing d t with
  | bare => exact ⟨_,_,.value (.base (.base (.use r hit))),by omega⟩
  | group body sp _ ih =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,child,_,small⟩ := group_input run
      obtain ⟨_,_,ok,lim⟩ := ih child
      exact ⟨_,_,.group body sp ok,by omega⟩

theorem Body.result (body : Body s h ns ss e) {env m action want sizes t}
    (run : scanAt 16 s m env action want sizes ss e = some t) : t.ty = .bool := by
  induction body generalizing env sizes with
  | done test =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    cases test with
    | compare _ cmp =>
      obtain ⟨i,_,_,_,_,_,ok⟩ := LocalTail.split last
      obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
      rcases cmp with rfl | ⟨rfl,_⟩ <;> cases il : i.ty <;> rw [il] at ret <;>
        first | contradiction | exact (Option.some.inj ret).symm
  | step b _ _ _ ih | copy b _ _ _ _ ih =>
    obtain ⟨_,_,rest⟩ := scanAt_step b run
    exact ih rest

theorem Body.derive (body : Body s h ns ss e) {sizes want t label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)])
    (run : scanAt 16 s h.1.isSome (Sequential.locals h ns) false want sizes ss e = some t) :
    ∃ w n, Checked s h ns ss e w n ∧ max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  induction body generalizing sizes with
  | @done ns e test =>
    obtain ⟨w,tree⟩ := test.scan (env := ns.map (·,SortTy.int)) (h := h)
      (by simp [List.map_map,Function.comp_def]) run
    obtain ⟨_,ok,lim⟩ := tree.derive placed sig kind fields run
    cases ok with
    | done test => exact ⟨_,_,.done test,lim⟩
  | step b anchor tree _ ih =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    obtain ⟨_,_,_,value⟩ := tree.traces
    obtain ⟨small,ty,build⟩ := value.derive placed sig kind fields (d := 16) (by decide) init
    rw [ty anchor] at rest
    obtain ⟨_,_,tail,bound⟩ := ih rest
    refine ⟨_,_,.step b (.value (build (ty anchor))) tail,?_⟩
    simp only [node,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at bound
    omega
  | @copy b r ns ss e read used _ ih =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    have hit : r.use.text ∈ ns := by
      rcases used with needs | absent | mem
      · exact (path_iff r (read.resolve init)).mp (needs.integer (by simp) rest)
      · exact local_only absent (read.resolve init)
      · exact mem
    obtain ⟨num,_,_,value,small⟩ := read.derive hit init
    rw [num] at rest
    obtain ⟨_,_,tail,bound⟩ := ih rest
    refine ⟨_,_,.step b value tail,?_⟩
    simp only [node,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at bound
    omega

theorem Body.entry (body : Body s h [] ss e) (shape : h.2.body = .mk ss e outer)
    (input : BodyInput s h) (placed : Syntax.Placed h.2) (sig : Signature s h) :
    h.2.kind = .fn ∧ ∀ label, s.fields = [(label,.int)] →
      ∃ w n, Checked s h [] ss e w n ∧ (Budget s h → n ≤ 272) := by
  obtain ⟨t,run,ty⟩ := input
  have lim := fun lim : Budget s h => lim t run
  rw [shape] at run
  change scanAt 16 s h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
    (some (resultSort h.2)) [] ss e = some t at run
  have bool := body.result run
  have kind : h.2.kind = .fn := by
    simp only [bool,resultSort] at ty
    cases k : h.2.kind <;> simp [k] at ty ⊢ <;> contradiction
  refine ⟨kind,fun _ fields => ?_⟩
  rw [kind] at run
  obtain ⟨_,_,ok,bound⟩ := body.derive placed sig kind fields run
  exact ⟨_,_,ok,fun b => by have := lim b; omega⟩

end Pipeline.Surface.Tr.Fragment.Copy
