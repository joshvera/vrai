import Pipeline.Surface.Tr.FragmentCopyRun

/-! # Experimental F0019 / #248, arithmetic demand through integer bindings -/

namespace Pipeline.Surface.Tr.Fragment.Flow
open _root_.Surface Mixed LocalTail Sequential
open Copy (Read NoFallback)
open Scope (Anchor)

/-- A binary occurrence either demands numbers directly or contains
a child that already demands one. Equality alone gives no such demand. -/
def Edge (op : _root_.Surface.BinaryOp) (forced : Bool) : Prop :=
  op = .add ∨ op = .sub ∨ op = .lt ∨ forced = true

/-- The flag distinguishes reading the name as the result from an
operation that forces it to be numeric regardless of the result. -/
inductive Use : String → SExpr → Bool → Prop where
  | read (r : LocalRef) : Use r.use.text r.name false
  | group {x e f} (body sp) (child : Use x e f) :
      Use x (.mk (.block (.mk [] e body)) sp) f
  | left {x l r op f} (sp) (edge : Edge op f) (child : Use x l f) :
      Use x (.mk (.binary op l r) sp) true
  | right {x l r op f} (sp) (edge : Edge op f) (child : Use x r f) :
      Use x (.mk (.binary op l r) sp) true

/-- A use in an initializer sees the old binding, even if the new
binding has the same name. Only a distinct binder may be skipped. -/
inductive Need : String → List SStmt → SExpr → Prop where
  | tail {x e} (use : Use x e true) : Need x [] e
  | init (b : Sequential.Binding) {x ss e} (use : Use x b.value true) :
      Need x (b.stmt :: ss) e
  | via (b : Sequential.Binding) (r : LocalRef) {ss e} (read : Read r b.value)
      (rest : Need b.binder.text ss e) : Need r.use.text (b.stmt :: ss) e
  | skip (b : Sequential.Binding) {x ss e} (other : x ≠ b.binder.text)
      (rest : Need x ss e) : Need x (b.stmt :: ss) e

/-- Grouping is transparent to the source sort. In a copy the demand
comes from the continuation, in an arithmetic RHS from the operator. -/
inductive Value (s : Schema) (h : Header) (ns : List String) (later : Prop) : SExpr → Prop where
  | old {e} (anchor : Anchor ns e) (value : Many.Value none ns e) : Value s h ns later e
  | copy (r : LocalRef) (used : later ∨ NoFallback s h r ∨ r.use.text ∈ ns) :
      Value s h ns later r.name
  | group {e} (body sp) (child : Value s h ns later e) :
      Value s h ns later (.mk (.block (.mk [] e body)) sp)

inductive Body (s : Schema) (h : Header) : List String → List SStmt → SExpr → Prop where
  | old {ns ss e} (body : Copy.Body s h ns ss e) : Body s h ns ss e
  | step (b : Sequential.Binding) {ns ss e}
      (init : Value s h ns (Need b.binder.text ss e) b.value)
      (rest : Body s h (b.binder.text :: ns) ss e) : Body s h ns (b.stmt :: ss) e

variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt} {e : SExpr}
  {x : String} {outer : Span} {f : Bool}

theorem Edge.operands {op a b t} (edge : Edge op f) (ok : binary op a b = some t) :
    f = true ∨ a = .int ∧ b = .int := by
  rcases edge with add | sub | rfl | forced
  · obtain ⟨l,r,_⟩ := ints (.inl add) ok
    exact .inr ⟨l,r⟩
  · obtain ⟨l,r,_⟩ := ints (.inr sub) ok
    exact .inr ⟨l,r⟩
  · have same := agree ok
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
    cases a <;> first | contradiction | exact .inr ⟨rfl,same.mp rfl⟩
  · exact .inl forced

theorem Use.integer (use : Use x e f) {env m d want t a}
    (found : List.lookup x env = some a)
    (run : expr s m d env false want e = some t)
    (force : f = true ∨ t.ty = .int) : a = .int := by
  induction use generalizing d want t with
  | read r =>
    have hit := (Read.bare (r := r)).resolve run
    rw [force.resolve_left (by decide)] at hit
    simpa only [resolveValue,found,pure,Option.some.injEq] using hit
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,child,ty,_⟩ := Copy.group_input run
      rw [ty] at force
      exact ih found child force
  | left _ edge _ ih | right _ edge _ ih =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,l,r,ok⟩ := LocalTail.split run
      first
      | exact ih found l ((edge.operands ok).imp_right And.left)
      | exact ih found r ((edge.operands ok).imp_right And.right)

theorem Need.integer (needs : Need x ss e) {env m d want sizes t a}
    (found : List.lookup x env = some a)
    (run : scanAt d s m env false want sizes ss e = some t) : a = .int := by
  induction needs generalizing env sizes a with
  | tail use =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,tail,_⟩ := run
    exact use.integer found tail (.inl rfl)
  | init b use =>
    obtain ⟨_,init,_⟩ := scanAt_step b run
    exact use.integer found init (.inl rfl)
  | via b r read _ ih =>
    obtain ⟨i,init,tail⟩ := scanAt_step b run
    have hit := read.resolve init
    rw [ih (a := i.ty) (by simp) tail] at hit
    simpa only [resolveValue,found,pure,Option.some.injEq] using hit
  | skip b other _ ih =>
    obtain ⟨_,_,tail⟩ := scanAt_step b run
    exact ih (by simp [List.lookup_cons,beq_eq_false_iff_ne.mpr other,found]) tail

theorem demanded (b : Sequential.Binding) (r : LocalRef) (read : Read r b.value)
    (needs : Need b.binder.text ss e) {env : Env} {m d want sizes t}
    (run : scanAt d s m (env ++ Sequential.locals h []) false want sizes (b.stmt :: ss) e =
      some t) : r.use.text ∈ env.map Prod.fst := by
  obtain ⟨i,init,tail⟩ := scanAt_step b run
  have hit := read.resolve init
  rw [needs.integer (a := i.ty) (by simp) tail] at hit
  exact Many.integer_path r hit

/-- The continuation constrains the sort before the local is installed.
The write trace is reconstructed from independent typing and syntax. -/
theorem Value.derive {later : Prop} (value : Value s h ns later e) {label d t}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) (depth : d ≤ 16)
    (run : expr s h.1.isSome d (Sequential.locals h ns) false none e = some t)
    (used : later → t.ty = .int) :
    t.ty = .int ∧ ∃ w n, Copy.Init s h ns e w n ∧ n ≤ t.size.nodes + 16 := by
  induction value generalizing d t with
  | old anchor value =>
    obtain ⟨_,_,_,tree⟩ := value.traces
    obtain ⟨small,ty,build⟩ := tree.derive placed sig kind fields depth run
    exact ⟨ty anchor,_,_,.value (build (ty anchor)),small⟩
  | copy r reason =>
    have read := Read.bare (r := r)
    refine read.derive ?_ run
    rcases reason with need | absent | mem
    · exact (path_iff r (read.resolve run)).mp (used need)
    · exact Copy.local_only absent (read.resolve run)
    · exact mem
  | group body sp _ ih =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,child,ty,small⟩ := Copy.group_input run
      rw [ty] at used ⊢
      obtain ⟨num,_,_,ok,lim⟩ := ih (by omega) child used
      exact ⟨num,_,_,.group body sp ok,by omega⟩

theorem Body.result (body : Body s h ns ss e) {env m action want sizes t}
    (run : scanAt 16 s m env action want sizes ss e = some t) : t.ty = .bool := by
  induction body generalizing env sizes with
  | old prior => exact prior.result run
  | step b _ _ ih =>
    obtain ⟨_,_,rest⟩ := scanAt_step b run
    exact ih rest

theorem Body.derive (body : Body s h ns ss e) {sizes want t label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)])
    (run : scanAt 16 s h.1.isSome (Sequential.locals h ns) false want sizes ss e = some t) :
    ∃ w n, Copy.Checked s h ns ss e w n ∧
      max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  induction body generalizing sizes with
  | old prior => exact prior.derive placed sig kind fields run
  | step b value _ ih =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    obtain ⟨num,_,_,ok,small⟩ := value.derive placed sig kind fields (by decide) init
      (fun need => need.integer (by simp) rest)
    rw [num] at rest
    obtain ⟨_,_,tail,bound⟩ := ih rest
    refine ⟨_,_,.step b ok tail,?_⟩
    simp only [node,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at bound
    omega

theorem Body.entry (body : Body s h [] ss e) (shape : h.2.body = .mk ss e outer)
    (input : BodyInput s h) (placed : Syntax.Placed h.2) (sig : Signature s h) :
    h.2.kind = .fn ∧ ∀ label, s.fields = [(label,.int)] →
      ∃ w n, Copy.Checked s h [] ss e w n ∧ (Budget s h → n ≤ 272) := by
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

end Pipeline.Surface.Tr.Fragment.Flow
