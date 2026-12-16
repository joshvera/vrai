import Pipeline.Surface.Tr.FragmentInnerTr

/-! # Experimental F0019 / #248, recursive operands with sequential integer lets -/

namespace Pipeline.Surface.Tr.Fragment.Many
open _root_.Surface Mixed LocalTail Sequential
open Scope (Anchor resolved)
open Inner (Rules syntaxRules)

/-- One induction covers an expression (none) and the remaining
statements of a block (some). Only expressions have a second, flattened
trace. Each initializer sees the old names, even on a repeated binder. -/
inductive Layer (rule : Rules) :
    Option (List SStmt) → List String → SExpr → Writes → Writes → Nat → Prop where
  | base {ns e u flat n} (old : Inner.Number rule ns e u flat n) :
      Layer rule none ns e u flat n
  | block {ns stmt ss e w n} (body sp : Span)
      (steps : Layer rule (some (stmt :: ss)) ns e w ⟨[],[]⟩ n) :
      Layer rule none ns (.mk (.block (.mk (stmt :: ss) e body)) sp)
        (w.mark sp .number) ⟨[],[]⟩ (n+1)
  | pair {ns l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
      (left : Layer rule none ns l u lf a) (right : Layer rule none ns r v rf b) :
      Layer rule none ns (.mk (.binary op l r) sp) ((visits l r u v).mark sp .number)
        (first op l r u v) (max a b + 1)
  | more {ns l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
      (left : Layer rule none ns l u lf a) (right : Layer rule none ns r v rf b) :
      Layer rule none ns (.mk (.binary op l r) sp) ((lf.thenWrite v).mark sp .number)
        (lf.thenWrite v) (max a b + 1)
  | last {ns e w flat n} (anchor : Anchor ns e) (tail : Layer rule none ns e w flat n) :
      Layer rule (some []) ns e w ⟨[],[]⟩ n
  | step (b : Sequential.Binding) {ns ss e u v flat i j}
      (anchor : Anchor ns b.value) (init : Layer rule none ns b.value u flat i)
      (rest : Layer rule (some ss) (b.binder.text :: ns) e v ⟨[],[]⟩ j) :
      Layer rule (some (b.stmt :: ss)) ns e (u.thenWrite v) ⟨[],[]⟩ (max i j + 1)

def Cases (k : Option (List SStmt)) (one : Prop) (steps : List SStmt → Prop) : Prop :=
  match k with
  | none => one
  | some ss => steps ss

inductive Test (ns : List String) (rule : Rules) : SExpr → Writes → Nat → Prop where
  | compare {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (cmp : op = .lt ∨ op = .eq ∧ (Anchor ns l ∨ Anchor ns r))
      (left : Layer rule none ns l u lf a) (right : Layer rule none ns r v rf b) :
      Test ns rule (.mk (.binary op l r) sp) ((visits l r u v).mark sp .flag) (max a b + 1)

inductive Tree : List String → List SStmt → SExpr → Writes → Prop where
  | done {ns e w n} (test : Test ns syntaxRules e w n) : Tree ns [] e w
  | step (b : Sequential.Binding) {ns ss e u v flat n}
      (anchor : Anchor ns b.value) (tree : Layer syntaxRules none ns b.value u flat n)
      (rest : Tree (b.binder.text :: ns) ss e v) : Tree ns (b.stmt :: ss) e (u.thenWrite v)

inductive Checked (s : Schema) (h : Header) :
    List String → List SStmt → SExpr → Writes → Nat → Prop where
  | done {ns e w n} (test : Test ns (resolved s h) e w n) : Checked s h ns [] e w n
  | step (b : Sequential.Binding) {ns ss e u v flat i j}
      (tree : Layer (resolved s h) none ns b.value u flat i)
      (rest : Checked s h (b.binder.text :: ns) ss e v j) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v) (max i j + 1)

variable {l r e : SExpr} {w v lf : Writes} {n i : Nat} {s : Schema} {h : Header}
  {ns : List String} {ss : List SStmt} {ps qs : TypeWrites} {xs : LocalWrites}
  {p outer : Span} {rule : Rules}
  {k : Option (List SStmt)}

theorem of_inner (tree : Inner.Tree ns ss e w) : Tree ns ss e w := by
  induction tree with
  | done test =>
    cases test with
    | compare sp cmp l r => exact .done (.compare sp cmp (.base l) (.base r))
  | step b anchor old _ ih => exact .step b anchor (.base old) ih

private theorem sizes_of {op sp env m d action want t}
    (run : expr s m (d+1) env action want (.mk (.binary op l r) sp) = some t) :
    ∃ i j wl wr, expr s m d env false wl l = some i ∧ expr s m d env false wr r = some j ∧
      binary op i.ty j.ty = some t.ty ∧ t.size = node [i.size,j.size] := by
  rw [expr] at run
  dsimp only at run
  split at run <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  · obtain ⟨j,hj,i,hi,_,rfl,_,ok,rfl⟩ := run
    exact ⟨i,j,_,_,hi,hj,ok,rfl⟩
  · obtain ⟨i,hi,j,hj,_,rfl,_,ok,rfl⟩ := run
    exact ⟨i,j,_,_,hi,hj,ok,rfl⟩

/-- The floor at 16 keeps the prefix bounded by the entire node count
even when the remaining computation is short. This pays for either
branch of the maximum, including a long initializer before a short tail. -/
private theorem charge {a b total : Nat} {sz : Size} {sizes : List Size}
    (init : a ≤ sz.nodes + 16)
    (rest : max 16 b + ((node [leaf,sz] :: sizes).map (·.nodes)).sum ≤ total + 16) :
    max 16 (max a b + 1) + (sizes.map (·.nodes)).sum ≤ total + 16 := by
  simp only [node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at rest
  omega

/-- Depth alone does not pay for a long statement list. Charge each
step to its node in the independent size calculation, carrying forward
the cost of previously scanned statements. -/
theorem Layer.derive (tree : Layer syntaxRules k ns e w lf n) {label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) :
    Cases k (∀ {d want t}, d ≤ 16 →
      expr s h.1.isSome d (Sequential.locals h ns) false want e = some t →
      n ≤ t.size.nodes + 16 ∧ (Anchor ns e → t.ty = .int) ∧
        (t.ty = .int → Layer (resolved s h) none ns e w lf n))
    (fun ss => ∀ {d want sizes t}, d ≤ 16 →
      scanAt d s h.1.isSome (Sequential.locals h ns) false want sizes ss e = some t →
      max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 ∧ t.ty = .int ∧
        Layer (resolved s h) (some ss) ns e w lf n) := by
  induction tree with
  | base old =>
    intro d want t lim run
    obtain ⟨depth,ty,build⟩ := old.derive placed sig kind fields run
    exact ⟨by omega,ty,fun num => .base (build num)⟩
  | block body sp _ ih =>
    intro d want t lim run
    obtain ⟨_,_,rfl,scan,ty,size⟩ := Nested.inner_input_at run
    simp only [Cases] at ih
    obtain ⟨small,num,checked⟩ := ih (by omega) scan
    exact ⟨by omega,fun _ => ty.trans num,fun _ => .block body sp checked⟩
  | last anchor _ ih =>
    intro d want sizes t lim run
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,tail,rfl⟩ := run
    simp only [Cases] at ih
    obtain ⟨small,num,checked⟩ := ih lim tail
    exact ⟨by simp [node]; omega,num anchor,.last anchor (checked (num anchor))⟩
  | step b anchor _ _ il ir =>
    intro d want sizes t lim run
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    simp only [Cases] at il ir
    obtain ⟨small,num,checked⟩ := il lim init
    rw [num anchor] at rest
    obtain ⟨bound,ty,more⟩ := ir lim rest
    refine ⟨?_,ty,.step b anchor (checked (num anchor)) more⟩
    exact charge small bound
  | pair sp arith single _ _ il ir | more sp arith single _ _ il ir =>
    intro d want t lim run
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,left,right,ok,size⟩ := sizes_of run
      obtain ⟨i,j,k⟩ := ints arith ok
      simp only [Cases] at il ir
      obtain ⟨p,_,bl⟩ := il (by omega) left
      obtain ⟨q,_,br⟩ := ir (by omega) right
      refine ⟨by simp [size,node]; omega,fun _ => k,fun _ => ?_⟩
      first | exact .pair sp arith single (bl i) (br j) | exact .more sp arith single (bl i) (br j)

private theorem result (more : Tree ns ss e w) {m env action want sizes t}
    (run : scanAt 16 s m env action want sizes ss e = some t) :
    t.ty = .bool := by
  induction more generalizing env sizes with
  | done test =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨i,last,rfl⟩ := run
    cases test with
    | compare _ cmp =>
      obtain ⟨i,_,_,_,_,_,ok⟩ := LocalTail.split last
      obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
      rcases cmp with rfl | ⟨rfl,_⟩ <;> cases il : i.ty <;> rw [il] at ret <;>
        first | contradiction | exact (Option.some.inj ret).symm
  | step b _ _ _ ih =>
    obtain ⟨_,_,rest⟩ := scanAt_step b run
    exact ih rest

theorem Tree.derive (more : Tree ns ss e w) {want sizes t label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)])
    (run : scanAt 16 s h.1.isSome (Sequential.locals h ns) false want sizes ss e = some t) :
    ∃ n, Checked s h ns ss e w n ∧ max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  induction more generalizing sizes with
  | done test =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    cases test with
    | compare sp cmp left right =>
      obtain ⟨i,j,_,_,l,r,ok,size⟩ := sizes_of last
      obtain ⟨a,li,bl⟩ := left.derive placed sig kind fields (d := 15) (by decide) l
      obtain ⟨b,rj,br⟩ := right.derive placed sig kind fields (d := 15) (by decide) r
      have same := agree ok
      have lhs : i.ty = .int := by
        rcases cmp with rfl | ⟨_,anchor⟩
        · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
          cases il : i.ty <;> rw [il] at ret <;> first | rfl | contradiction
        · exact anchor.elim li (fun hit => same.mpr (rj hit))
      exact ⟨_,.done (.compare sp cmp (bl lhs) (br (same.mp lhs))),by simp [size,node]; omega⟩
  | step b anchor tree _ ih =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    obtain ⟨small,ty,build⟩ := tree.derive placed sig kind fields (d := 16) (by decide) init
    rw [ty anchor] at rest
    obtain ⟨_,tail,bound⟩ := ih rest
    refine ⟨_,.step b (build (ty anchor)) tail,?_⟩
    exact charge small bound

/-- At entry there are no integer locals. Independent typing fixes the
kind even before the scalar layout is known. The whole body, including
its first initializer, shares the same node budget. -/
theorem Tree.entry (tree : Tree [] ss e w) (shape : h.2.body = .mk ss e outer)
    (input : BodyInput s h) (placed : Syntax.Placed h.2) (sig : Signature s h) :
    h.2.kind = .fn ∧ ∀ label, s.fields = [(label,.int)] →
      ∃ n, Checked s h [] ss e w n ∧ (Budget s h → n ≤ 272) := by
  obtain ⟨t,run,ty⟩ := input
  have lim := fun lim : Budget s h => lim t run
  rw [shape] at run
  change scanAt 16 s h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
    (some (resultSort h.2)) [] ss e = some t at run
  have bool := result tree run
  have kind : h.2.kind = .fn := by
    simp only [bool,resultSort] at ty
    cases k : h.2.kind <;> simp [k] at ty ⊢ <;> contradiction
  refine ⟨kind,fun _ fields => ?_⟩
  rw [kind] at run
  obtain ⟨n,ok,bound⟩ := tree.derive placed sig kind fields run
  exact ⟨n,ok,fun b => by have := lim b; omega⟩

variable (f : Sequential.Form)

theorem inputs (tree : BlockMath.Tree f.first.value ps qs xs i)
    (more : Tree [f.first.binder.text] f.rest f.test v)
    (shape : h.2.body = f.body) (input : BodyInput s h)
    (placed : Syntax.Placed h.2) (sig : Signature s h) :
    h.2.kind = .fn ∧ ∀ label, s.fields = [(label,.int)] →
      BlockMath.Typed s h f.first.value ps qs xs i ∧
      ∃ n, Checked s h [f.first.binder.text] f.rest f.test v n ∧
      (Budget s h → i ≤ 273 ∧ n ≤ 272) := by
  obtain ⟨t,run,ty⟩ := input
  have lim := fun lim : Budget s h => lim t run
  rw [shape] at run
  obtain ⟨_,first,rest⟩ := scanAt_step (d := 16) (s := s) (m := h.1.isSome)
    (env := Sequential.locals h []) (action := h.2.kind == .action)
    (want := some (resultSort h.2)) (sizes := []) (ss := f.rest) (e := f.test) (t := t) f.first run
  have bool := result more rest
  have kind : h.2.kind = .fn := by
    simp only [bool,resultSort] at ty
    cases k : h.2.kind <;> simp [k] at ty ⊢ <;> contradiction
  refine ⟨kind,fun _ fields => ?_⟩
  obtain ⟨init,num,cost⟩ := tree.derive placed sig kind fields (d := 16) (by decide) first
  rw [num,kind] at rest
  obtain ⟨_,ok,depth⟩ := more.derive placed sig kind fields rest
  refine ⟨init,_,ok,fun b => ?_⟩
  have := lim b
  simp only [node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at depth
  omega

theorem Layer.ranges (tree : Layer rule k ns e w lf n) :
    Cases k (∀ {outer}, Syntax.Located outer e → Fits e.sp w ∧ Fits e.sp lf)
      (fun ss => ∀ {d p}, Syntax.SuffixAt d p ss e → Fits p w) := by
  have empty : ∀ p, Fits p ⟨[],[]⟩ := fun _ => ⟨⟨by simp,by simp [Distinct]⟩,by simp [LocalRange]⟩
  induction tree with
  | base old => exact fun loc => old.ranges loc
  | block body sp _ ih =>
    intro outer loc
    obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
    exact ⟨Nested.enclose (ih inside) sub lt,empty _⟩
  | last _ _ ih =>
    intro d p loc
    exact widen (ih loc.nil).1 (within loc.nil)
  | step b _ _ _ il ir =>
    intro d p loc
    obtain ⟨l,_,r,sep,tail⟩ := binding_at (b := b) loc
    exact (il l).1.concat (ir tail) (within l) r sep
  | pair _ _ _ _ _ il ir =>
    intro outer loc
    obtain ⟨a,b⟩ := operands loc
    have both := pair_fit loc (il a).1 (ir b).1 .number
    refine ⟨both.1,?_⟩
    unfold first
    split <;> first | exact LocalTail.drop both.2 | exact LocalTail.drop both.1
  | more _ _ _ _ _ il ir =>
    intro outer loc
    obtain ⟨a,b⟩ := operands loc
    have both := pair_fit loc (il a).2 (ir b).1 .number
    exact ⟨both.2,LocalTail.drop both.2⟩

theorem Test.ranges (test : Test ns rule e w n) (loc : Syntax.Located outer e) : Fits e.sp w := by
  cases test with
  | compare _ _ left right =>
    obtain ⟨a,b⟩ := operands loc
    exact (pair_fit loc (left.ranges a).1 (right.ranges b).1 .flag).1

theorem Tree.ranges (more : Tree ns ss e w) (loc : Syntax.Suffix p ss e) : Fits p w := by
  induction more generalizing p with
  | done test => exact widen (test.ranges loc.nil) (within loc.nil)
  | step b _ tree _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_location (b := b) loc
    exact (tree.ranges l).1.concat (ih r) (within l) sub sep

theorem ranges (tree : BlockMath.Tree f.first.value ps qs xs i)
    (more : Tree [f.first.binder.text] f.rest f.test v)
    (shape : h.2.body = f.body) (placed : Syntax.Placed h.2) :
    Range h.2.span (v.types ++ ps) ∧ LocalRange h.2.span (v.names ++ xs) := by
  obtain ⟨loc,_,sub,sep,tail⟩ := f.locations shape placed
  have fit : Fits f.first.value.sp ⟨ps,xs⟩ := ⟨(tree.ranges loc).1,(tree.ranges loc).2.2⟩
  exact fit.concat (more.ranges tail) (within loc) sub sep

end Pipeline.Surface.Tr.Fragment.Many
