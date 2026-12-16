import Pipeline.Surface.Tr.FragmentWrappedRun

/-! # Experimental F0019 / #248, grouped arithmetic across binding scopes -/

namespace Pipeline.Surface.Tr.Fragment.Grouped
open _root_.Surface Mixed LocalTail Sequential
open Operands (sizes_of charge)
open Stack (Need)
open Joint (Place Cases)
open Wrapped (Fixed order start)

/-- The same operand can be checked in an initializer or returned through
a block. Empty groups pass demand through unchanged. A nonempty block
computes each initializer's demand in the suffix and evaluates the
initializer in the preceding scope. -/
inductive Form (s : Schema) (h : Header) : Place → List String → Prop → SExpr → Prop where
  | base {ns e} (old : Wrapped.Form s h ns e) : Form s h .operand ns True e
  | init {ns later e} (old : Joint.Form s h .value ns later e) : Form s h .value ns later e
  | take {ns later e} (tree : Form s h .operand ns later e) : Form s h .value ns later e
  | group {ns later e} (body sp) (inner : Form s h .operand ns later e) :
      Form s h .operand ns later (.mk (.block (.mk [] e body)) sp)
  | arith {ns later l r} {op : _root_.Surface.BinaryOp} (sp : Span)
      (kind : op = .add ∨ op = .sub)
      (left : Form s h .operand ns True l) (right : Form s h .operand ns True r) :
      Form s h .operand ns later (.mk (.binary op l r) sp)
  | block {ns later st ss e} (body sp)
      (inner : Form s h (.steps (st :: ss)) ns later e) :
      Form s h .operand ns later (.mk (.block (.mk (st :: ss) e body)) sp)
  | last {ns later e} (value : Form s h .value ns later e) : Form s h (.steps []) ns later e
  | step (b : Sequential.Binding) {ns later ss e}
      (init : Form s h .value ns (Need later b.binder.text ss e) b.value)
      (rest : Form s h (.steps ss) (b.binder.text :: ns) later e) :
      Form s h (.steps (b.stmt :: ss)) ns later e

inductive Body (s : Schema) (h : Header) : List String → List SStmt → SExpr → Prop where
  | old {ns ss e} (body : Wrapped.Body s h ns ss e) : Body s h ns ss e
  | step (b : Sequential.Binding) {ns ss e}
      (init : Form s h .value ns (Need False b.binder.text ss e) b.value)
      (rest : Body s h (b.binder.text :: ns) ss e) : Body s h ns (b.stmt :: ss) e
  | compare {ns l r} {op : _root_.Surface.BinaryOp} (sp : Span)
      (cmp : op = .lt ∨ op = .eq ∧ (Fixed ns l ∨ Fixed ns r))
      (left : Form s h .operand ns True l) (right : Form s h .operand ns True r) :
      Body s h ns [] (.mk (.binary op l r) sp)

/-- The first natural is the source inference depth, the last pays for
visits. Statements keep the same source depth throughout one scan.
Only an empty group passes the probe on to its child. -/
inductive Trace (s : Schema) (h : Header) :
    Place → List String → Nat → SExpr → Writes → Writes → Nat → Prop where
  | base {ns d e w flat n} (old : Wrapped.Trace s h ns d e w flat n) :
      Trace s h .operand ns d e w flat n
  | init {ns d e w n} (old : Joint.Trace s h .value ns e w ⟨[],[]⟩ n) :
      Trace s h .value ns d e w ⟨[],[]⟩ n
  | take {ns d e w flat n} (tree : Trace s h .operand ns d e w flat n) :
      Trace s h .value ns d e w ⟨[],[]⟩ n
  | group {ns d e w flat n} (body sp) (inner : Trace s h .operand ns d e w flat n) :
      Trace s h .operand ns (d+1) (.mk (.block (.mk [] e body)) sp) (w.mark sp .number) ⟨[],[]⟩ (n+1)
  | pair {ns d l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
      (left : Trace s h .operand ns d l u lf a) (right : Trace s h .operand ns d r v rf b) :
      Trace s h .operand ns (d+1) (.mk (.binary op l r) sp) ((order d l r u v).mark sp .number)
        (start d op l r u v) (max a b + 1)
  | more {ns d l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
      (left : Trace s h .operand ns d l u lf a) (right : Trace s h .operand ns d r v rf b) :
      Trace s h .operand ns (d+1) (.mk (.binary op l r) sp) ((lf.thenWrite v).mark sp .number)
        (lf.thenWrite v) (max a b + 1)
  | block {ns d st ss e w n} (body sp) (inner : Trace s h (.steps (st :: ss)) ns d e w ⟨[],[]⟩ n) :
      Trace s h .operand ns (d+1) (.mk (.block (.mk (st :: ss) e body)) sp) (w.mark sp .number) ⟨[],[]⟩ (n+1)
  | last {ns d e w n} (tree : Trace s h .value ns d e w ⟨[],[]⟩ n) :
      Trace s h (.steps []) ns d e w ⟨[],[]⟩ n
  | step (b : Sequential.Binding) {ns d ss e u v i j}
      (init : Trace s h .value ns d b.value u ⟨[],[]⟩ i)
      (rest : Trace s h (.steps ss) (b.binder.text :: ns) d e v ⟨[],[]⟩ j) :
      Trace s h (.steps (b.stmt :: ss)) ns d e (u.thenWrite v) ⟨[],[]⟩ (max i j + 1)

inductive Test (s : Schema) (h : Header) (ns : List String) : SExpr → Writes → Nat → Prop where
  | compare {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (cmp : op = .lt ∨ op = .eq)
      (left : Trace s h .operand ns 15 l u lf a) (right : Trace s h .operand ns 15 r v rf b) :
      Test s h ns (.mk (.binary op l r) sp) ((order 15 l r u v).mark sp .flag) (max a b + 1)

inductive Checked (s : Schema) (h : Header) :
    List String → List SStmt → SExpr → Writes → Nat → Prop where
  | old {ns ss e w n} (ok : Wrapped.Checked s h ns ss e w n) : Checked s h ns ss e w n
  | done {ns e w n} (test : Test s h ns e w n) : Checked s h ns [] e w n
  | step (b : Sequential.Binding) {ns ss e u v i j} (init : Trace s h .value ns 16 b.value u ⟨[],[]⟩ i)
      (rest : Checked s h (b.binder.text :: ns) ss e v j) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v) (max i j + 1)

variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt}
  {e : SExpr} {outer : Span} {k : Place} {later : Prop}

/-- One calculation pays both for the binary depths and for every
statement in every scope. No bound on the number of alternations is
assumed beyond the independent depth and node bounds. -/
theorem Form.derive (form : Form s h k ns later e) {label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) :
    Cases k (∀ {d t}, d ≤ 16 →
      expr s h.1.isSome d (Sequential.locals h ns) false none e = some t →
      (later → t.ty = .int) → t.ty = .int ∧
        ∃ w flat n, Trace s h .operand ns d e w flat n ∧ n ≤ t.size.nodes + 16)
    (∀ {d t}, d ≤ 16 →
      expr s h.1.isSome d (Sequential.locals h ns) false none e = some t →
      (later → t.ty = .int) → t.ty = .int ∧
        ∃ w n, Trace s h .value ns d e w ⟨[],[]⟩ n ∧ n ≤ t.size.nodes + 16)
    (fun ss => ∀ {d sizes t}, d ≤ 16 →
      scanAt d s h.1.isSome (Sequential.locals h ns) false none sizes ss e = some t →
      (later → t.ty = .int) → t.ty = .int ∧ ∃ w n, Trace s h (.steps ss) ns d e w ⟨[],[]⟩ n ∧
        max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16) := by
  induction form with
  | base old =>
    intro d t lim run used
    obtain ⟨_,_,_,tree,small⟩ := old.derive placed sig kind fields lim run (used trivial)
    exact ⟨used trivial,_,_,_,.base tree,small⟩
  | init old =>
    intro d t lim run used
    obtain ⟨num,_,_,tree,small⟩ := old.derive placed sig kind fields lim run used
    exact ⟨num,_,_,.init tree,small⟩
  | take _ ih =>
    intro d t lim run used
    obtain ⟨num,_,_,_,tree,small⟩ := ih lim run used
    exact ⟨num,_,_,.take tree,small⟩
  | group body sp _ ih =>
    intro d t lim run used
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,child,ty,size⟩ := Copy.group_input run
      rw [ty] at used ⊢
      simp only [Cases] at ih
      obtain ⟨num,_,_,_,tree,small⟩ := ih (by omega) child used
      exact ⟨num,_,_,_,.group body sp tree,by omega⟩
  | @arith ns later l r op sp arith _ _ il ir =>
    intro d t lim run _
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,_,_,ok,size,both⟩ := sizes_of run
      obtain ⟨i,j,num⟩ := ints arith ok
      obtain ⟨left,right⟩ := both i j
      simp only [Cases] at il ir
      obtain ⟨_,_,_,_,a,p⟩ := il (by omega) left (fun _ => i)
      obtain ⟨_,_,_,_,b,q⟩ := ir (by omega) right (fun _ => j)
      cases chain : leftChain op l with
      | false => exact ⟨num,_,_,_,.pair sp arith chain a b,by simp [size,node]; omega⟩
      | true => exact ⟨num,_,_,_,.more sp arith chain a b,by simp [size,node]; omega⟩
  | block body sp _ ih =>
    intro d t lim run used
    obtain ⟨_,_,rfl,scan,ty,size⟩ := Nested.inner_input_at run
    rw [ty] at used ⊢
    simp only [Cases] at ih
    obtain ⟨num,_,_,tree,bound⟩ := ih (by omega) scan used
    exact ⟨num,_,_,_,.block body sp tree,by omega⟩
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
  | compare _ cmp _ _ =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨i,last,rfl⟩ := run
    obtain ⟨i,_,_,_,_,_,ok⟩ := LocalTail.split last
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
    rcases cmp with rfl | ⟨rfl,_⟩ <;> cases il : i.ty <;> rw [il] at ret <;>
      first | contradiction | exact (Option.some.inj ret).symm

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
  | compare sp cmp left right =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    obtain ⟨i,j,_,_,l,r,ok,size,both⟩ := sizes_of last
    have same := agree ok
    have lhs : i.ty = .int := by
      rcases cmp with rfl | ⟨_,fixed⟩
      · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
        cases il : i.ty <;> rw [il] at ret <;> first | rfl | contradiction
      · rcases fixed with a | b
        · exact a.integer placed sig kind fields (d := 15) (by decide) l
        · exact same.mpr (b.integer placed sig kind fields (d := 15) (by decide) r)
    obtain ⟨leftRun,rightRun⟩ := both lhs (same.mp lhs)
    obtain ⟨_,_,_,_,a,small⟩ := left.derive placed sig kind fields (d := 15) (by decide) leftRun (fun _ => lhs)
    obtain ⟨_,_,_,_,b,bound⟩ := right.derive placed sig kind fields (d := 15) (by decide)
      rightRun (fun _ => same.mp lhs)
    exact ⟨_,_,.done (.compare sp (cmp.imp_right And.left) a b),by simp [size,node]; omega⟩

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

end Pipeline.Surface.Tr.Fragment.Grouped
