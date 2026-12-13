import Pipeline.Surface.Tr.FragmentLetTr

/-! # Experimental F0019 / #248, arithmetic under a single integer binder -/

namespace Pipeline.Surface.Tr.Fragment.LocalTail
open _root_.Surface Mixed

/-- Both tables can change order. For example, a local named None
defers to a sum on the right, even if the sum itself reads that local. -/
structure Writes where
  types : TypeWrites
  names : LocalWrites

def Writes.thenWrite (a b : Writes) : Writes := ⟨b.types ++ a.types,b.names ++ a.names⟩
def Writes.mark (w : Writes) (sp : Span) (ty : TypeMark) : Writes := ⟨(sp,ty)::w.types,w.names⟩

def context : SExpr → Bool
  | .mk (.path ⟨[u],_⟩) _ => u.text == "None"
  | _ => false

def defer (l r : SExpr) := literalForm l && !literalForm r && !context r
def reverseVisit (l r : SExpr) := context l && !context r

def visits (l r : SExpr) (u v : Writes) :=
  if defer l r || reverseVisit l r then v.thenWrite u else u.thenWrite v

def first (op : _root_.Surface.BinaryOp) (l r : SExpr) (u v : Writes) :=
  if op == .add then u.thenWrite v else visits l r u v

/-- Direct and flattened traces, plus independent expression depth.
An occurrence has its own spelling and spans. Arithmetic imposes no name agreement. -/
inductive Operand : SExpr → Writes → Writes → Nat → Prop where
  | use (p : LocalRef) : Operand p.name ⟨[(p.ref,.number)],p.names⟩ ⟨[],[]⟩ 1
  | lit (v : Int) (sp : Span) : Operand (.mk (.int v) sp) ⟨[(sp,.number)],[]⟩ ⟨[],[]⟩ 1
  | negative (v : Int) (p sp : Span) :
      Operand (.mk (.unary .neg (.mk (.int v) p)) sp) ⟨[(sp,.number),(p,.number)],[]⟩ ⟨[],[]⟩ 1
  | pair {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span) (arith : op = .add ∨ op = .sub)
      (single : leftChain op l = false) (left : Operand l u lf a) (right : Operand r v rf b) :
      Operand (.mk (.binary op l r) sp) ((visits l r u v).mark sp .number)
        (first op l r u v) (max a b + 1)
  | more {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span) (arith : op = .add ∨ op = .sub)
      (same : leftChain op l = true) (left : Operand l u lf a) (right : Operand r v rf b) :
      Operand (.mk (.binary op l r) sp) ((lf.thenWrite v).mark sp .number)
        (lf.thenWrite v) (max a b + 1)

/-- The checker selects direct or flattened traces from the left syntax. -/
theorem Operand.binary {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
    (arith : op = .add ∨ op = .sub) (left : Operand l u lf a) (right : Operand r v rf b) :
    ∃ w flat, Operand (.mk (.binary op l r) sp) w flat (max a b + 1) := by
  cases chain : leftChain op l with
  | false => exact ⟨_,_,.pair sp arith chain left right⟩
  | true => exact ⟨_,_,.more sp arith chain left right⟩

/-- Among Operand trees, a path spelling the binder or a numeric
operation fixes the sort of an equality independently of the other side. -/
def numeric (x : String) : SExpr → Bool
  | .mk (.path ⟨[u],_⟩) _ => u.text == x
  | _ => true

/-- Less-than forces both sorts. For equality a literal, arithmetic
operand or occurrence of the binder distinguishes an integer comparison
from a pair of enum tags. -/
inductive Test (x : String) : SExpr → Writes → Nat → Prop where
  | compare {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (cmp : op = .lt ∨ op = .eq ∧ (numeric x l = true ∨ numeric x r = true))
      (left : Operand l u lf a) (right : Operand r v rf b) :
      Test x (.mk (.binary op l r) sp) ((visits l r u v).mark sp .flag) (max a b + 1)

structure Form where
  binder : Ident
  lhs : Span
  pat : Span
  stmt : Span
  value : SExpr
  test : SExpr
  outer : Span

def Form.binding (f : Form) : SStmt := .let_ (.mk (.path ⟨[f.binder],f.lhs⟩) f.pat) none f.value f.stmt
def Form.body (f : Form) : _root_.Surface.Block := .mk [f.binding] f.test f.outer

variable {l r e : SExpr} {w u v lf rf : Writes} {n a b : Nat} {x : String} {s : Schema} {h : Header}

def Bound (x : String) (w : Writes) := ∀ p ∈ w.names, p.2 = x

private theorem split {op sp env m d action want t}
    (run : expr s m (d+1) env action want (.mk (.binary op l r) sp) = some t) :
    ∃ i j wl wr, expr s m d env false wl l = some i ∧ expr s m d env false wr r = some j ∧
      binary op i.ty j.ty = some t.ty := by
  rw [expr] at run
  dsimp only at run
  split at run <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  · obtain ⟨j,hj,i,hi,_,rfl,_,ok,rfl⟩ := run
    exact ⟨i,j,_,_,hi,hj,ok⟩
  · obtain ⟨i,hi,j,hj,_,rfl,_,ok,rfl⟩ := run
    exact ⟨i,j,_,_,hi,hj,ok⟩

private theorem agree {op i j t} (ok : binary op i j = some t) : i = .int ↔ j = .int := by
  obtain ⟨_,same,_⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at same
  split at same <;> cases i <;> cases j <;> first | contradiction | simp

private theorem ints {op i j t} (arith : op = _root_.Surface.BinaryOp.add ∨ op = .sub)
    (ok : binary op i j = some t) : i = .int ∧ j = .int ∧ t = .int := by
  have same := agree ok
  obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
  rcases arith with rfl | rfl <;> cases i <;> cases ret <;> exact ⟨rfl,same.mp rfl,rfl⟩

private theorem bound_pair (hu : Bound x u) (hv : Bound x v) :
    Bound x (u.thenWrite v) ∧ Bound x (v.thenWrite u) :=
  ⟨List.forall_mem_append.mpr ⟨hv,hu⟩,List.forall_mem_append.mpr ⟨hu,hv⟩⟩

private theorem bound_visits (l r) (hu : Bound x u) (hv : Bound x v) : Bound x (visits l r u v) := by
  unfold visits
  split <;> first | exact (bound_pair hu hv).2 | exact (bound_pair hu hv).1

theorem Operand.input (tree : Operand e w lf n) {m d t want y}
    (run : expr s m d ((x,y) :: (formalNames h.2).map (·,SortTy.state)) false want e = some t) :
    n ≤ d ∧ (y = .int → numeric x e = true → t.ty = .int) ∧
      (t.ty = .int → Bound x w ∧ Bound x lf) := by
  induction tree generalizing d t want with
  | use p =>
    cases d with
    | zero => contradiction
    | succ d =>
      refine ⟨by omega,?_,fun ty =>
        ⟨List.forall_mem_singleton.mpr (p.path_int x (h := h) run ty),by simp [Bound]⟩⟩
      intro ty eq
      change (p.use.text == x) = true at eq
      unfold LocalRef.name at run
      rw [expr] at run
      simp only [resolveValue,List.lookup_cons,eq,ty,pure,
        Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at run
      cases run
      rfl
  | lit | negative =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,_,rfl⟩ := run
      exact ⟨by omega,fun _ _ => rfl,by simp [Bound]⟩
  | pair _ arith _ _ _ il ir | more _ arith _ _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,left,right,ok⟩ := split run
      obtain ⟨i,j,k⟩ := ints arith ok
      obtain ⟨p,_,bl⟩ := il left
      obtain ⟨q,_,br⟩ := ir right
      refine ⟨by omega,fun _ _ => k,fun _ => ?_⟩
      first
      | refine ⟨bound_visits _ _ (bl i).1 (br j).1,?_⟩
        unfold first
        split
        · exact (bound_pair (bl i).1 (br j).1).1
        · exact bound_visits _ _ (bl i).1 (br j).1
      | exact ⟨(bound_pair (bl i).2 (br j).1).1,(bound_pair (bl i).2 (br j).1).1⟩

theorem Test.input (tree : Test x e w n) {m action want t y}
    (run : expr s m 16 ((x,y) :: (formalNames h.2).map (·,SortTy.state)) action want e = some t) :
    n ≤ 16 ∧ t.ty = .bool ∧ (y = .int → Bound x w) := by
  cases tree with
  | compare sp cmp left right =>
    obtain ⟨i,j,_,_,a,b,ok⟩ := split run
    obtain ⟨p,li,bl⟩ := left.input (h := h) a
    obtain ⟨q,rj,br⟩ := right.input (h := h) b
    have same := agree ok
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
    refine ⟨by omega,?_,?_⟩
    · rcases cmp with rfl | ⟨rfl,_⟩ <;> cases il : i.ty <;> rw [il] at ret <;>
        first | contradiction | exact (Option.some.inj ret).symm
    · intro init
      have lhs : i.ty = .int := by
        rcases cmp with rfl | ⟨_,anchor⟩
        · cases il : i.ty <;> rw [il] at ret <;> first | rfl | contradiction
        · exact anchor.elim (li init) (fun r => same.mpr (rj init r))
      exact bound_visits _ _ (bl lhs).1 (br (same.mp lhs)).1

/-- The action initializer supplies this layout independently of the
predicate. A bare field initializer uses its sole field's declared sort. -/
theorem init_int {ps qs xs d m env action want t label}
    (tree : GroupedOperand e ps qs xs a) (fields : s.fields = [(label,.int)])
    (typed : expr s m d env action want e = some t) : t.ty = .int := by
  induction tree generalizing d action want t with
  | plain p =>
    cases d with
    | zero => contradiction
    | succ d =>
      cases p with
      | lit | negative =>
        rw [expr] at typed
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at typed
        obtain ⟨_,_,rfl⟩ := typed
        rfl
      | field =>
        rw [expr] at typed
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at typed
        obtain ⟨_,_,_,_,_,hit,rfl⟩ := typed
        rw [fields,List.lookup_cons] at hit
        split at hit <;> cases hit
        rfl
      | pair _ arith | more _ arith =>
        obtain ⟨_,_,_,_,_,_,ok⟩ := split typed
        exact (ints arith ok).2.2
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at typed
      simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq] at typed
      obtain ⟨_,⟨_,sub,rfl⟩,rfl⟩ := typed
      have ty := ih sub
      exact ty
  | pair _ arith | more _ arith =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨_,_,_,_,_,_,ok⟩ := split typed
      exact (ints arith ok).2.2

theorem Form.inputs (f : Form) {ps qs xs}
    (tree : GroupedOperand f.value ps qs xs a) (test : Test f.binder.text f.test w n)
    (shape : h.2.body = f.body) (input : BodyInput s h)
    (placed : Syntax.Placed h.2) (sig : Signature s h) :
    Input s h f.value ∧ a ≤ 16 ∧ n ≤ 16 ∧
      ∀ label, s.fields = [(label,.int)] → Bound f.binder.text w := by
  obtain ⟨_, run, result⟩ := input
  simp only [shape, body, binding, block, List.forIn_cons, List.forIn_nil, Option.mapM_none,
    pure, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨_, ⟨_, ⟨_, name, _, init, _, _, rfl⟩, eq⟩, _, last, rfl⟩ := run
  cases eq
  simp only [one, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at name
  obtain ⟨_, _, rfl⟩ := name
  obtain ⟨small,ty,same⟩ := test.input (h := h) last
  refine ⟨⟨placed,sig,?_,16,_,_,_,init⟩,grouped_bound (s := s) (h := h) tree init,small,
    fun _ fields => same (init_int tree fields init)⟩
  simp only [ty,resultSort] at result
  cases k : h.2.kind <;> simp [k] at result ⊢ <;> contradiction

end Pipeline.Surface.Tr.Fragment.LocalTail
