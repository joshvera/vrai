import Pipeline.Surface.Tr.FragmentScopeTr

/-! # Experimental F0019 / #248, nested expressions under live integer bindings -/

namespace Pipeline.Surface.Tr.Fragment.Inner
open _root_.Surface Mixed LocalTail Sequential
open Scope (Anchor resolved)

/-- The rule is reapplied to the current names at each leaf. A block
extends them only for its tail. Both the initializer and the tail can
themselves contain blocks, including in a flattened arithmetic chain. -/
abbrev Rules := List String → Scope.Rule
def syntaxRules : Rules := fun _ => Scope.syntaxRule

inductive Number (rule : Rules) : List String → SExpr → Writes → Writes → Nat → Prop where
  | base {ns e u flat n} (old : Scope.Number (rule ns) e u flat n) :
      Number rule ns e u flat n
  | block (b : Sequential.Binding) {ns e u v lf rf i j} (body sp : Span)
      (first : Anchor ns b.value) (last : Anchor (b.binder.text :: ns) e)
      (init : Number rule ns b.value u lf i)
      (tail : Number rule (b.binder.text :: ns) e v rf j) :
      Number rule ns (.mk (.block (.mk [b.stmt] e body)) sp)
        ((u.thenWrite v).mark sp .number) ⟨[],[]⟩ (max i j + 1)
  | pair {ns l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
      (left : Number rule ns l u lf a) (right : Number rule ns r v rf b) :
      Number rule ns (.mk (.binary op l r) sp) ((visits l r u v).mark sp .number)
        (first op l r u v) (max a b + 1)
  | more {ns l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
      (left : Number rule ns l u lf a) (right : Number rule ns r v rf b) :
      Number rule ns (.mk (.binary op l r) sp) ((lf.thenWrite v).mark sp .number)
        (lf.thenWrite v) (max a b + 1)

inductive Test (ns : List String) (rule : Rules) : SExpr → Writes → Nat → Prop where
  | compare {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (cmp : op = .lt ∨ op = .eq ∧ (Anchor ns l ∨ Anchor ns r))
      (left : Number rule ns l u lf a) (right : Number rule ns r v rf b) :
      Test ns rule (.mk (.binary op l r) sp) ((visits l r u v).mark sp .flag) (max a b + 1)

inductive Tree : List String → List SStmt → SExpr → Writes → Prop where
  | done {ns e w n} (test : Test ns syntaxRules e w n) : Tree ns [] e w
  | step (b : Sequential.Binding) {ns ss e u v flat n}
      (anchor : Anchor ns b.value) (tree : Number syntaxRules ns b.value u flat n)
      (rest : Tree (b.binder.text :: ns) ss e v) : Tree ns (b.stmt :: ss) e (u.thenWrite v)

inductive Checked (s : Schema) (h : Header) : List String → List SStmt → SExpr → Writes → Prop where
  | done {ns e w n} (test : Test ns (resolved s h) e w n) (small : n ≤ 16) :
      Checked s h ns [] e w
  | step (b : Sequential.Binding) {ns ss e u v flat n}
      (tree : Number (resolved s h) ns b.value u flat n) (small : n ≤ 16)
      (rest : Checked s h (b.binder.text :: ns) ss e v) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v)

variable {l r e : SExpr} {w u v lf rf : Writes} {n a b i : Nat} {s : Schema} {h : Header}
  {ns : List String} {ss : List SStmt} {ps qs : TypeWrites} {xs : LocalWrites} {p : Span} {rule : Rules} {outer : Span}

theorem of_scope (tree : Scope.Tree ns ss e w) : Tree ns ss e w := by
  induction tree with
  | done test =>
    cases test with
    | compare sp cmp l r => exact .done (.compare sp cmp (.base l) (.base r))
  | step b anchor old _ ih => exact .step b anchor (.base old) ih

theorem Number.derive (tree : Number syntaxRules ns e w lf n) {d want t label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)])
    (run : expr s h.1.isSome d (Sequential.locals h ns) false want e = some t) :
    n ≤ d ∧ (Anchor ns e → t.ty = .int) ∧ (t.ty = .int → Number (resolved s h) ns e w lf n) := by
  induction tree generalizing d want t with
  | base old =>
    obtain ⟨depth,ty,build⟩ := old.derive placed sig kind fields run
    exact ⟨depth,ty,fun num => .base (build num)⟩
  | block b body sp first last _ _ il ir =>
    obtain ⟨_,_,rfl,scan,ty,_⟩ := Nested.inner_input_at run
    obtain ⟨_,init,rest⟩ := scanAt_step b scan
    obtain ⟨small,num,checked⟩ := il init
    rw [num first] at rest
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at rest
    obtain ⟨_,tail,rfl⟩ := rest
    obtain ⟨depth,out,more⟩ := ir tail
    exact ⟨by omega,fun _ => ty.trans (out last),fun _ =>
      .block b body sp first last (checked (num first)) (more (out last))⟩
  | pair sp arith single _ _ il ir | more sp arith single _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,left,right,ok⟩ := LocalTail.split run
      obtain ⟨i,j,k⟩ := ints arith ok
      obtain ⟨p,_,bl⟩ := il left
      obtain ⟨q,_,br⟩ := ir right
      refine ⟨by omega,fun _ => k,fun _ => ?_⟩
      first | exact .pair sp arith single (bl i) (br j) | exact .more sp arith single (bl i) (br j)

private theorem result (more : Tree ns ss e w) {m env action want sizes t}
    (run : scanAt 16 s m env action want sizes ss e = some t) :
    t.ty = .bool ∧ ss.length + (sizes.map (·.nodes)).sum ≤ t.size.nodes := by
  induction more generalizing env sizes with
  | done test =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨i,last,rfl⟩ := run
    refine ⟨?_,by simp [node]; omega⟩
    cases test with
    | compare _ cmp =>
      obtain ⟨i,_,_,_,_,_,ok⟩ := LocalTail.split last
      obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
      rcases cmp with rfl | ⟨rfl,_⟩ <;> cases il : i.ty <;> rw [il] at ret <;>
        first | contradiction | exact (Option.some.inj ret).symm
  | step b _ _ _ ih =>
    obtain ⟨_,_,rest⟩ := scanAt_step b run
    obtain ⟨ty,len⟩ := ih rest
    refine ⟨ty,?_⟩
    simp only [node,List.map_cons,List.sum_cons,List.length_cons] at len ⊢
    omega

theorem Tree.derive (more : Tree ns ss e w) {action want sizes t label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)])
    (run : scanAt 16 s h.1.isSome (Sequential.locals h ns) action want sizes ss e = some t) :
    Checked s h ns ss e w := by
  induction more generalizing sizes with
  | done test =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    cases test with
    | compare sp cmp left right =>
      obtain ⟨i,j,_,_,l,r,ok⟩ := LocalTail.split last
      obtain ⟨a,li,bl⟩ := left.derive placed sig kind fields l
      obtain ⟨b,rj,br⟩ := right.derive placed sig kind fields r
      have same := agree ok
      have lhs : i.ty = .int := by
        rcases cmp with rfl | ⟨_,anchor⟩
        · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
          cases il : i.ty <;> rw [il] at ret <;> first | rfl | contradiction
        · exact anchor.elim li (fun hit => same.mpr (rj hit))
      exact .done (.compare sp cmp (bl lhs) (br (same.mp lhs))) (by omega)
  | step b anchor tree _ ih =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    obtain ⟨small,ty,build⟩ := tree.derive placed sig kind fields init
    rw [ty anchor] at rest
    exact .step b (build (ty anchor)) small (ih rest)

variable (f : Sequential.Form)

theorem inputs (tree : BlockMath.Tree f.first.value ps qs xs i)
    (more : Tree [f.first.binder.text] f.rest f.test v)
    (shape : h.2.body = f.body) (input : BodyInput s h)
    (placed : Syntax.Placed h.2) (sig : Signature s h) :
    h.2.kind = .fn ∧ ∀ label, s.fields = [(label,.int)] →
      BlockMath.Typed s h f.first.value ps qs xs i ∧ Checked s h [f.first.binder.text] f.rest f.test v ∧
      (Budget s h → i + f.rest.length ≤ 273) := by
  obtain ⟨t,run,ty⟩ := input
  have lim := fun lim : Budget s h => lim t run
  rw [shape] at run
  obtain ⟨_,first,rest⟩ := scanAt_step (d := 16) (s := s) (m := h.1.isSome)
    (env := Sequential.locals h []) (action := h.2.kind == .action)
    (want := some (resultSort h.2)) (sizes := []) (ss := f.rest) (e := f.test) (t := t) f.first run
  obtain ⟨bool,bound⟩ := result more rest
  have kind : h.2.kind = .fn := by
    simp only [bool,resultSort] at ty
    cases k : h.2.kind <;> simp [k] at ty ⊢ <;> contradiction
  refine ⟨kind,fun _ fields => ?_⟩
  obtain ⟨init,num,cost⟩ := tree.derive placed sig kind fields (d := 16) (by decide) first
  rw [num] at rest
  have ok := more.derive placed sig kind fields rest
  refine ⟨init,ok,fun b => ?_⟩
  have := lim b
  simp only [node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at bound
  omega

theorem Number.ranges (tree : Number rule ns e w lf n) (loc : Syntax.Located outer e) :
    Fits e.sp w ∧ Fits e.sp lf := by
  have empty : ∀ p, Fits p ⟨[],[]⟩ := fun _ => ⟨⟨by simp,by simp [Distinct]⟩,by simp [LocalRange]⟩
  induction tree generalizing outer with
  | base old => exact old.ranges loc
  | block b body sp _ _ _ _ il ir =>
    obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
    obtain ⟨l,_,r,sep,tail⟩ := binding_at (b := b) inside
    have rest := widen (ir tail.nil).1 (within tail.nil)
    exact ⟨Nested.enclose ((il l).1.concat rest (within l) r sep) sub lt,empty _⟩
  | pair _ _ _ _ _ il ir =>
    obtain ⟨a,b⟩ := operands loc
    have both := pair_fit loc (il a).1 (ir b).1 .number
    refine ⟨both.1,?_⟩
    unfold first
    split <;> first | exact LocalTail.drop both.2 | exact LocalTail.drop both.1
  | more _ _ _ _ _ il ir =>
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

end Pipeline.Surface.Tr.Fragment.Inner
