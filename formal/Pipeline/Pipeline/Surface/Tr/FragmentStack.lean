import Pipeline.Surface.Tr.FragmentDemand

/-! # Experimental F0019 / #248, demand across nested initializer scopes -/

namespace Pipeline.Surface.Tr.Fragment.Stack
open _root_.Surface Mixed LocalTail Sequential
open Many (Cases)

/-- Follow one occurrence through expressions and statement lists. A false
flag needs the result to be numeric. A true flag is self-sufficient.
Following a binding backwards visits its initializer in the old scope. -/
inductive PathTo : String → Option (List SStmt) → SExpr → Bool → Prop where
  | use {x e f} (hit : Flow.Use x e f) : PathTo x none e f
  | block {x ss e f} (body sp) (inside : PathTo x (some ss) e f) :
      PathTo x none (.mk (.block (.mk ss e body)) sp) f
  | left {x l r op f} (sp) (edge : Flow.Edge op f) (child : PathTo x none l f) :
      PathTo x none (.mk (.binary op l r) sp) true
  | right {x l r op f} (sp) (edge : Flow.Edge op f) (child : PathTo x none r f) :
      PathTo x none (.mk (.binary op l r) sp) true
  | tail {x e f} (hit : PathTo x none e f) : PathTo x (some []) e f
  | init (b : Sequential.Binding) {x ss e} (hit : PathTo x none b.value true) :
      PathTo x (some (b.stmt :: ss)) e true
  | via (b : Sequential.Binding) {x ss e f} (read : PathTo x none b.value false)
      (rest : PathTo b.binder.text (some ss) e f) : PathTo x (some (b.stmt :: ss)) e f
  | skip (b : Sequential.Binding) {x ss e f} (other : x ≠ b.binder.text)
      (rest : PathTo x (some ss) e f) : PathTo x (some (b.stmt :: ss)) e f

section
variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt} {e : SExpr}
  {x : String} {outer : Span} {f : Bool} {k : Option (List SStmt)} {later : Prop}

/-- All expression children have the same incoming environment. The
extension in the via and skip cases is local to the remaining statements. -/
theorem PathTo.integer (path : PathTo x k e f) (s : Schema) (m : Bool) :
    Cases k (∀ {env d want t a}, List.lookup x env = some a →
      expr s m d env false want e = some t → (f = true ∨ t.ty = .int) → a = .int)
    (fun ss => ∀ {env d want sizes t a}, List.lookup x env = some a →
      scanAt d s m env false want sizes ss e = some t → (f = true ∨ t.ty = .int) → a = .int) := by
  induction path with
  | use hit => exact fun found run force => hit.integer found run force
  | block body sp _ ih =>
    intro env d want t a found run force
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,inside,rfl⟩ := run
      exact ih found inside force
  | left _ edge _ ih | right _ edge _ ih =>
    intro env d want t a found run _
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,l,r,ok⟩ := LocalTail.split run
      first
      | exact ih found l ((edge.operands ok).imp_right And.left)
      | exact ih found r ((edge.operands ok).imp_right And.right)
  | tail _ ih =>
    intro env d want sizes t a found run force
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,tail,rfl⟩ := run
    exact ih found tail force
  | init b _ ih =>
    intro env d want sizes t a found run _
    obtain ⟨_,init,_⟩ := scanAt_step b run
    exact ih found init (.inl rfl)
  | via b _ _ il ir =>
    intro env d want sizes t a found run force
    obtain ⟨i,init,rest⟩ := scanAt_step b run
    simp only [Cases] at ir
    exact il found init (.inr (ir (a := i.ty) (by simp) rest force))
  | skip b other _ ih =>
    intro env d want sizes t a found run force
    obtain ⟨_,_,rest⟩ := scanAt_step b run
    exact ih (by simp [List.lookup_cons,beq_eq_false_iff_ne.mpr other,found]) rest force

/-- The demand can be local to this suffix, or can come from a consumer
of the enclosing block's result. -/
def Need (later : Prop) (x : String) (ss : List SStmt) (e : SExpr) :=
  ∃ f, PathTo x (some ss) e f ∧ (f = true ∨ later)

theorem Need.integer (need : Need later x ss e) {env d m want sizes t a}
    (found : List.lookup x env = some a)
    (run : scanAt d s m env false want sizes ss e = some t)
    (used : later → t.ty = .int) : a = .int := by
  obtain ⟨_,path,why⟩ := need
  exact path.integer s m found run (why.imp_right used)

end

/-- Both the initializer and the value returned from a nonempty block may
open further scopes. A binding extends the suffix, never its own RHS. -/
inductive Form (s : Schema) (h : Header) :
    Option (List SStmt) → List String → Prop → SExpr → Prop where
  | leaf {ns later e} (value : Flow.Value s h ns later e) : Form s h none ns later e
  | block {ns later st ss e} (body sp)
      (inner : Form s h (some (st :: ss)) ns later e) :
      Form s h none ns later (.mk (.block (.mk (st :: ss) e body)) sp)
  | last {ns later e} (value : Form s h none ns later e) : Form s h (some []) ns later e
  | step (b : Sequential.Binding) {ns later ss e}
      (init : Form s h none ns (Need later b.binder.text ss e) b.value)
      (rest : Form s h (some ss) (b.binder.text :: ns) later e) :
      Form s h (some (b.stmt :: ss)) ns later e

inductive Body (s : Schema) (h : Header) : List String → List SStmt → SExpr → Prop where
  | old {ns ss e} (body : Flow.Body s h ns ss e) : Body s h ns ss e
  | step (b : Sequential.Binding) {ns ss e}
      (init : Form s h none ns (Need False b.binder.text ss e) b.value)
      (rest : Body s h (b.binder.text :: ns) ss e) : Body s h ns (b.stmt :: ss) e

inductive Trace (s : Schema) (h : Header) :
    Option (List SStmt) → List String → SExpr → Writes → Nat → Prop where
  | leaf {ns e w n} (tree : Copy.Init s h ns e w n) : Trace s h none ns e w n
  | block {ns st ss e w n} (body sp) (inner : Trace s h (some (st :: ss)) ns e w n) :
      Trace s h none ns (.mk (.block (.mk (st :: ss) e body)) sp) (w.mark sp .number) (n+1)
  | last {ns e w n} (tree : Trace s h none ns e w n) : Trace s h (some []) ns e w n
  | step (b : Sequential.Binding) {ns ss e u v i j} (init : Trace s h none ns b.value u i)
      (rest : Trace s h (some ss) (b.binder.text :: ns) e v j) :
      Trace s h (some (b.stmt :: ss)) ns e (u.thenWrite v) (max i j + 1)

inductive Checked (s : Schema) (h : Header) :
    List String → List SStmt → SExpr → Writes → Nat → Prop where
  | old {ns ss e w n} (ok : Copy.Checked s h ns ss e w n) : Checked s h ns ss e w n
  | step (b : Sequential.Binding) {ns ss e u v i j} (init : Trace s h none ns b.value u i)
      (rest : Checked s h (b.binder.text :: ns) ss e v j) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v) (max i j + 1)

variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt} {e : SExpr}
  {x : String} {outer : Span} {f : Bool} {k : Option (List SStmt)} {later : Prop}

private theorem charge {a b total : Nat} {sz : Size} {sizes : List Size}
    (init : a ≤ sz.nodes + 16)
    (rest : max 16 b + ((node [leaf,sz] :: sizes).map (·.nodes)).sum ≤ total + 16) :
    max 16 (max a b + 1) + (sizes.map (·.nodes)).sum ≤ total + 16 := by
  simp only [node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at rest
  omega

theorem Form.derive (form : Form s h k ns later e) {label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) :
    Cases k (∀ {d t}, d ≤ 16 →
      expr s h.1.isSome d (Sequential.locals h ns) false none e = some t →
      (later → t.ty = .int) → t.ty = .int ∧ ∃ w n, Trace s h none ns e w n ∧ n ≤ t.size.nodes + 16)
    (fun ss => ∀ {d sizes t}, d ≤ 16 →
      scanAt d s h.1.isSome (Sequential.locals h ns) false none sizes ss e = some t →
      (later → t.ty = .int) → t.ty = .int ∧ ∃ w n, Trace s h (some ss) ns e w n ∧
        max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16) := by
  induction form with
  | leaf value =>
    intro d t lim run used
    obtain ⟨num,_,_,tree,bound⟩ := value.derive placed sig kind fields lim run used
    exact ⟨num,_,_,.leaf tree,bound⟩
  | block body sp _ ih =>
    intro d t lim run used
    obtain ⟨_,_,rfl,scan,ty,size⟩ := Nested.inner_input_at run
    rw [ty] at used ⊢
    simp only [Cases] at ih
    obtain ⟨num,_,_,tree,bound⟩ := ih (by omega) scan used
    exact ⟨num,_,_,.block body sp tree,by omega⟩
  | last _ ih =>
    intro d sizes t lim run used
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,tail,rfl⟩ := run
    simp only [Cases] at ih
    obtain ⟨num,_,_,tree,bound⟩ := ih lim tail used
    exact ⟨num,_,_,.last tree,by simp [node]; omega⟩
  | step b _ _ il ir =>
    intro d sizes t lim run used
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    simp only [Cases] at il ir
    obtain ⟨num,_,_,ok,small⟩ := il lim init (fun need => need.integer (by simp) rest used)
    rw [num] at rest
    obtain ⟨ty,_,_,tail,bound⟩ := ir lim rest used
    exact ⟨ty,_,_,.step b ok tail,charge small bound⟩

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
    ∃ w n, Checked s h ns ss e w n ∧
      max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  induction body generalizing sizes with
  | old prior =>
    obtain ⟨_,_,ok,small⟩ := prior.derive placed sig kind fields run
    exact ⟨_,_,.old ok,small⟩
  | step b value _ ih =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    obtain ⟨num,_,_,ok,small⟩ := value.derive placed sig kind fields (d := 16) (by decide) init
      (fun need => need.integer (by simp) rest False.elim)
    rw [num] at rest
    obtain ⟨_,_,tail,bound⟩ := ih rest
    exact ⟨_,_,.step b ok tail,charge small bound⟩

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

end Pipeline.Surface.Tr.Fragment.Stack
