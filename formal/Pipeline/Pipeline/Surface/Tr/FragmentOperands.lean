import Pipeline.Surface.Tr.FragmentStackRun

/-! # Experimental F0019 / #248, nested integer blocks as operands -/

namespace Pipeline.Surface.Tr.Fragment.Operands
open _root_.Surface Mixed LocalTail Sequential
open Scope (Anchor resolved)

/-- An integer expectation cannot choose a constructor owner. Through
a block it reaches the tail only, after exactly the same local pushes. -/
theorem int_context {s : Schema} {e : SExpr} {env m d} :
    expr s m d env false (some .int) e = expr s m d env false none e := by
  induction d generalizing env e with
  | zero => rfl
  | succ d ih =>
    have path (p : _root_.Surface.Path) :
        resolveValue s env p (some .int) = resolveValue s env p none := by
      unfold resolveValue constructor
      split <;> first | rfl | split <;> rfl
    have group (b : _root_.Surface.Block) :
        block s m (expr s m d) env false (some .int) b =
        block s m (expr s m d) env false none b := by
      cases b
      simp only [block,ih]
    obtain ⟨k,p⟩ := e
    simp only [expr]
    cases k <;> first | rfl | simp only [path,group] | split <;> rfl

/-- Operands can contain arbitrary arithmetic trees with nonempty
scopes at the leaves. A numeric use of the result discharges the
outer demand of the block. Its statements still need their own uses. -/
inductive Value (s : Schema) (h : Header) (ns : List String) : SExpr → Prop where
  | base {e} (old : Many.Value none ns e) : Value s h ns e
  | scope {st ss e} (body sp)
      (form : Stack.Form s h none ns True (.mk (.block (.mk (st :: ss) e body)) sp)) :
      Value s h ns (.mk (.block (.mk (st :: ss) e body)) sp)
  | arith {l r} {op : _root_.Surface.BinaryOp} (sp : Span) (kind : op = .add ∨ op = .sub)
      (left : Value s h ns l) (right : Value s h ns r) :
      Value s h ns (.mk (.binary op l r) sp)

/-- Equality itself does not force a numeric sort. Either an older
anchored operand or an arithmetic root can establish that sort. -/
inductive Fixed (ns : List String) : SExpr → Prop where
  | base {e} (old : Many.Value none ns e) (anchor : Anchor ns e) : Fixed ns e
  | arith {l r} {op : _root_.Surface.BinaryOp} (sp) (kind : op = .add ∨ op = .sub) :
      Fixed ns (.mk (.binary op l r) sp)

inductive Body (s : Schema) (h : Header) : List String → List SStmt → SExpr → Prop where
  | old {ns ss e} (body : Stack.Body s h ns ss e) : Body s h ns ss e
  | step (b : Sequential.Binding) {ns ss e}
      (init : Stack.Form s h none ns (Stack.Need False b.binder.text ss e) b.value)
      (rest : Body s h (b.binder.text :: ns) ss e) : Body s h ns (b.stmt :: ss) e
  | math (b : Sequential.Binding) {ns ss e} (fixed : Fixed ns b.value)
      (init : Value s h ns b.value) (rest : Body s h (b.binder.text :: ns) ss e) :
      Body s h ns (b.stmt :: ss) e
  | compare {ns l r} {op : _root_.Surface.BinaryOp} (sp : Span)
      (cmp : op = .lt ∨ op = .eq ∧ (Fixed ns l ∨ Fixed ns r))
      (left : Value s h ns l) (right : Value s h ns r) :
      Body s h ns [] (.mk (.binary op l r) sp)

/-- A scope is atomic for chain flattening. Its internal recordings
are consumed in full even when its parent skips an intermediate mark. -/
inductive Trace (s : Schema) (h : Header) (ns : List String) :
    SExpr → Writes → Writes → Nat → Prop where
  | base {e w flat n} (old : Many.Layer (resolved s h) none ns e w flat n) :
      Trace s h ns e w flat n
  | scope {st ss e w n} (body sp)
      (old : Stack.Trace s h none ns (.mk (.block (.mk (st :: ss) e body)) sp) w n) :
      Trace s h ns (.mk (.block (.mk (st :: ss) e body)) sp) w ⟨[],[]⟩ n
  | pair {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
      (left : Trace s h ns l u lf a) (right : Trace s h ns r v rf b) :
      Trace s h ns (.mk (.binary op l r) sp) ((visits l r u v).mark sp .number)
        (first op l r u v) (max a b + 1)
  | more {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
      (left : Trace s h ns l u lf a) (right : Trace s h ns r v rf b) :
      Trace s h ns (.mk (.binary op l r) sp) ((lf.thenWrite v).mark sp .number)
        (lf.thenWrite v) (max a b + 1)

inductive Test (s : Schema) (h : Header) (ns : List String) : SExpr → Writes → Nat → Prop where
  | compare {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (cmp : op = .lt ∨ op = .eq)
      (left : Trace s h ns l u lf a) (right : Trace s h ns r v rf b) :
      Test s h ns (.mk (.binary op l r) sp) ((visits l r u v).mark sp .flag) (max a b + 1)

def Init (s : Schema) (h : Header) (ns : List String) (e : SExpr) (w : Writes) (n : Nat) :=
  Stack.Trace s h none ns e w n ∨ ∃ flat, Trace s h ns e w flat n

inductive Checked (s : Schema) (h : Header) :
    List String → List SStmt → SExpr → Writes → Nat → Prop where
  | old {ns ss e w n} (ok : Stack.Checked s h ns ss e w n) : Checked s h ns ss e w n
  | done {ns e w n} (test : Test s h ns e w n) : Checked s h ns [] e w n
  | step (b : Sequential.Binding) {ns ss e u v i j} (init : Init s h ns b.value u i)
      (rest : Checked s h (b.binder.text :: ns) ss e v j) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v) (max i j + 1)

variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt}
  {l r e : SExpr} {outer : Span} {w flat : Writes} {n : Nat}

private theorem sizes_of {op sp env m d action want t}
    (run : expr s m (d+1) env action want (.mk (.binary op l r) sp) = some t) :
    ∃ i j wl wr, expr s m d env false wl l = some i ∧ expr s m d env false wr r = some j ∧
      binary op i.ty j.ty = some t.ty ∧ t.size = node [i.size,j.size] ∧
      (i.ty = .int → j.ty = .int →
        expr s m d env false none l = some i ∧ expr s m d env false none r = some j) := by
  rw [expr] at run
  dsimp only at run
  split at run <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  · obtain ⟨j,hj,i,hi,_,rfl,_,ok,rfl⟩ := run
    refine ⟨i,j,_,_,hi,hj,ok,rfl,fun _ num => ?_⟩
    rw [num,int_context] at hi
    exact ⟨hi,hj⟩
  · obtain ⟨i,hi,j,hj,_,rfl,_,ok,rfl⟩ := run
    refine ⟨i,j,_,_,hi,hj,ok,rfl,fun num _ => ?_⟩
    rw [num,int_context] at hj
    exact ⟨hi,hj⟩

theorem Fixed.integer (fixed : Fixed ns e) {label d want t}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) (lim : d ≤ 16)
    (run : expr s h.1.isSome d (Sequential.locals h ns) false want e = some t) :
    t.ty = .int := by
  cases fixed with
  | base old anchor =>
    obtain ⟨_,_,_,tree⟩ := old.traces
    exact (tree.derive placed sig kind fields lim run).2.1 anchor
  | arith sp arith =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,_,_,ok⟩ := LocalTail.split run
      exact (ints arith ok).2.2

theorem Value.derive (value : Value s h ns e) {label d t}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) (lim : d ≤ 16)
    (run : expr s h.1.isSome d (Sequential.locals h ns) false none e = some t)
    (num : t.ty = .int) : ∃ w flat n, Trace s h ns e w flat n ∧ n ≤ t.size.nodes + 16 := by
  induction value generalizing d t with
  | base old =>
    obtain ⟨_,_,_,tree⟩ := old.traces
    obtain ⟨small,_,build⟩ := tree.derive placed sig kind fields lim run
    exact ⟨_,_,_,.base (build num),small⟩
  | scope body sp form =>
    obtain ⟨_,_,_,tree,small⟩ := form.derive placed sig kind fields lim run (fun _ => num)
    exact ⟨_,_,_,.scope body sp tree,small⟩
  | @arith l r op sp arith _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,_,_,ok,size,both⟩ := sizes_of run
      obtain ⟨i,j,_⟩ := ints arith ok
      obtain ⟨left,right⟩ := both i j
      obtain ⟨_,_,_,a,p⟩ := il (by omega) left i
      obtain ⟨_,_,_,b,q⟩ := ir (by omega) right j
      cases chain : leftChain op l with
      | false => exact ⟨_,_,_,.pair sp arith chain a b,by simp [size,node]; omega⟩
      | true => exact ⟨_,_,_,.more sp arith chain a b,by simp [size,node]; omega⟩

private theorem charge {a b total : Nat} {sz : Size} {sizes : List Size}
    (init : a ≤ sz.nodes + 16)
    (rest : max 16 b + ((node [leaf,sz] :: sizes).map (·.nodes)).sum ≤ total + 16) :
    max 16 (max a b + 1) + (sizes.map (·.nodes)).sum ≤ total + 16 := by
  simp only [node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at rest
  omega

theorem Body.result (body : Body s h ns ss e) {env m action want sizes t}
    (run : scanAt 16 s m env action want sizes ss e = some t) : t.ty = .bool := by
  induction body generalizing env sizes with
  | old prior => exact prior.result run
  | step b _ _ ih | math b _ _ _ ih =>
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
    exact ⟨_,_,.step b (.inl ok) tail,charge small bound⟩
  | math b fixed value _ ih =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    have num := fixed.integer placed sig kind fields (d := 16) (by decide) init
    obtain ⟨_,_,_,ok,small⟩ := value.derive placed sig kind fields (by decide) init num
    rw [num] at rest
    obtain ⟨_,_,tail,bound⟩ := ih rest
    exact ⟨_,_,.step b (.inr ⟨_,ok⟩) tail,charge small bound⟩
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
    obtain ⟨_,_,_,a,small⟩ := left.derive placed sig kind fields (d := 15) (by decide) leftRun lhs
    obtain ⟨_,_,_,b,bound⟩ := right.derive placed sig kind fields (d := 15) (by decide)
      rightRun (same.mp lhs)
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

end Pipeline.Surface.Tr.Fragment.Operands
