import Pipeline.Surface.Tr.FragmentMixedTr

/-! # Experimental F0019 / #248, one scoped integer let in a predicate -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check Mixed

/-- The two identifiers are independent. The source judgment must force
the use to refer to this binder, even when it shadows the parameter. -/
structure IntLet where
  binder : Ident
  lhs : Span
  pat : Span
  stmt : Span
  value : _root_.Surface.Expr
  use : Ident
  path : Span
  ref : Span
  num : Int
  lit : Span
  root : Span
  outer : Span
  literalLeft : Bool
  equality : Bool

namespace IntLet
variable (r : IntLet) {s : Schema} {h : Header} {ps qs : TypeWrites} {xs : LocalWrites} {n : Nat}

def op : _root_.Surface.BinaryOp := if r.equality then .eq else .lt
def name : SExpr := .mk (.path ⟨[r.use],r.path⟩) r.ref
def number : SExpr := .mk (.int r.num) r.lit
def test : SExpr := .mk (if r.literalLeft then .binary r.op r.number r.name
  else .binary r.op r.name r.number) r.root
def binding : SStmt := .let_ (.mk (.path ⟨[r.binder],r.lhs⟩) r.pat) none r.value r.stmt
def body : _root_.Surface.Block := .mk [r.binding] r.test r.outer

/-- Reverse visit order. None asks for context even as a local, so
the literal goes first in that case, regardless of its source side. -/
def pair : TypeWrites :=
  if r.use.text == "None" then [(r.ref,.number),(r.lit,.number)]
  else [(r.lit,.number),(r.ref,.number)]

def marks : TypeWrites := (r.root,.flag) :: r.pair
def names : LocalWrites := [(r.path,r.use.text)]

end IntLet

structure LocalRef where
  use : Ident
  path : Span
  ref : Span

namespace LocalRef
variable (r : LocalRef) {s : Schema} {h : Header}

def name : SExpr := .mk (.path ⟨[r.use],r.path⟩) r.ref
def names : LocalWrites := [(r.path,r.use.text)]

private theorem resolved (x : String) {t : SortTy} {env : List (String × SortTy)} {want}
    (hit : resolveValue s ((x,t) :: env) ⟨[r.use],r.path⟩ want = some .int)
    (formals : ∀ x, env.lookup x ≠ some .int) : r.use.text = x := by
  by_cases same : r.use.text = x
  · exact same
  simp only [resolveValue,List.lookup_cons,beq_eq_false_iff_ne.mpr same] at hit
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

theorem path_int (x : String) {d} {v t want method}
    (typed : expr s method (d+1) ((x,t) :: (formalNames h.2).map (·,SortTy.state))
      false want r.name = some v) (ty : v.ty = .int) : r.use.text = x := by
  unfold name at typed
  rw [expr] at typed
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at typed
  obtain ⟨_,hit,rfl⟩ := typed
  apply r.resolved x (hit.trans (congrArg some ty))
  intro x
  induction formalNames h.2 with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons,List.lookup_cons]; split <;> simp_all

end LocalRef

namespace IntLet
variable (r : IntLet) {s : Schema} {h : Header} {ps qs : TypeWrites} {xs : LocalWrites} {n : Nat}

def occurrence : LocalRef := ⟨r.use,r.path,r.ref⟩

private theorem literal {v env want method}
    (typed : expr s method 15 env false want r.number = some v) : v.ty = .int := by
  unfold number at typed
  rw [expr] at typed
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at typed
  obtain ⟨_,_,rfl⟩ := typed
  rfl

private theorem compare {a b c} (ok : binary r.op a b = some c) : (a = .int ↔ b = .int) ∧ c = .bool := by
  obtain ⟨_,same,ret⟩ := Option.bind_eq_some_iff.mp ok
  constructor
  · unfold guard at same
    split at same <;> cases a <;> cases b <;> first | contradiction | simp
  · unfold op at ret
    cases k : r.equality <;> rw [k] at ret <;> cases a <;> cases ret <;> rfl

/-- Either inference order gives an Int on both sides. In particular
the path cannot have resolved to a state parameter or a tag. -/
private theorem tail {v t action want method}
    (typed : expr s method 16 ((r.binder.text,t) :: (formalNames h.2).map (·,SortTy.state))
      action want r.test = some v) : r.use.text = r.binder.text ∧ v.ty = .bool := by
  unfold test at typed
  split at typed <;> rw [expr] at typed
  · have closed : needsContext 15 r.number = false := rfl
    simp only [closed,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte,
      Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at typed
    obtain ⟨l,hl,u,hu,_,rfl,_,ok,rfl⟩ := typed
    obtain ⟨same,bool⟩ := r.compare ok
    exact ⟨r.occurrence.path_int r.binder.text (h := h) (d := 14) hu (same.mp (r.literal hl)),bool⟩
  · dsimp only at typed
    split at typed <;>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at typed
    · obtain ⟨u,hu,l,hl,_,rfl,_,ok,rfl⟩ := typed
      obtain ⟨same,bool⟩ := r.compare ok
      exact ⟨r.occurrence.path_int r.binder.text (h := h) (d := 14) hl (same.mpr (r.literal hu)),bool⟩
    · obtain ⟨l,hl,u,hu,_,rfl,_,ok,rfl⟩ := typed
      obtain ⟨same,bool⟩ := r.compare ok
      exact ⟨r.occurrence.path_int r.binder.text (h := h) (d := 14) hl (same.mpr (r.literal hu)),bool⟩

theorem inputs (tree : GroupedOperand r.value ps qs xs n) (shape : h.2.body = r.body)
    (input : BodyInput s h) (placed : Syntax.Placed h.2) (sig : Signature s h) :
    Input s h r.value ∧ n ≤ 16 ∧ r.use.text = r.binder.text := by
  obtain ⟨_, run, result⟩ := input
  simp only [shape, body, binding, block, List.forIn_cons, List.forIn_nil, Option.mapM_none,
    pure, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨_, ⟨_, ⟨_, name, _, init, _, _, rfl⟩, eq⟩, _, last, rfl⟩ := run
  cases eq
  simp only [one, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at name
  obtain ⟨_, _, rfl⟩ := name
  obtain ⟨same,ty⟩ := r.tail (h := h) last
  refine ⟨⟨placed,sig,?_,16,_,_,_,init⟩,grouped_bound (s := s) (h := h) tree init,same⟩
  simp only [ty,resultSort] at result
  cases k : h.2.kind <;> simp [k] at result ⊢ <;> contradiction

theorem locations (shape : h.2.body = r.body) (placed : Syntax.Placed h.2) :
    Syntax.Located h.2.span r.value ∧ r.value.sp.hi ≤ r.root.lo ∧
    Syntax.Inside h.2.span r.root ∧ Syntax.Inside r.root r.path ∧
    Syntax.Inside r.root r.ref ∧ Syntax.Inside r.root r.lit ∧
    (r.ref.hi ≤ r.lit.lo ∨ r.lit.hi ≤ r.ref.lo) := by
  have tail := placed.tail shape
  unfold body binding test at shape
  have init : Syntax.Located h.2.span r.value ∧ r.value.sp.hi ≤ r.root.lo := by
    cases e : r.value with
    | mk k sp =>
      rw [e] at shape
      exact placed.let_value shape
  refine ⟨init.1, init.2, tail.span, ?_⟩
  have inner := tail.tight
  unfold test at inner
  split at inner
  · obtain ⟨a,b,_,sep,_⟩ := inner.binary
    exact ⟨b.pathSpan,b.span,a.span,.inr sep⟩
  · obtain ⟨a,b,_,sep,_⟩ := inner.binary
    exact ⟨a.pathSpan,a.span,b.span,.inl sep⟩

private theorem apart {a b p q : Span} (u : Syntax.Inside a p) (v : Syntax.Inside b q)
    (sep : a.hi ≤ b.lo) : q ≠ p := by
  rintro rfl
  obtain ⟨_,_,x⟩ := u
  obtain ⟨y,z,_⟩ := v
  omega

theorem ranges (tree : GroupedOperand r.value ps qs xs n)
    (shape : h.2.body = r.body) (placed : Syntax.Placed h.2) :
    Range h.2.span (r.marks ++ ps) ∧ LocalRange h.2.span (r.names ++ xs) := by
  obtain ⟨loc,sep,root,path,ref,lit,order⟩ := r.locations shape placed
  have sub := (grouped_positions tree loc).1
  have inside := within loc
  have uses : LocalRange r.value.sp xs := by
    cases e : r.value with
    | mk k sp =>
      rw [e] at tree loc
      exact grouped_locals tree loc.tight
  have marks : Range r.root r.marks := by
    have rr : Syntax.Inside r.root r.root := ⟨Nat.le_refl _,root.2.1,Nat.le_refl _⟩
    have far : r.root ≠ r.ref ∧ r.root ≠ r.lit ∧ r.ref ≠ r.lit := by
      obtain ⟨a,b,c⟩ := ref
      obtain ⟨d,e,f⟩ := lit
      refine ⟨?_,?_,?_⟩ <;> intro eq
      all_goals
        have := congrArg Span.lo eq
        have := congrArg Span.hi eq
        omega
    obtain ⟨a,b,c⟩ := far
    unfold IntLet.marks pair
    split <;> constructor <;>
      simp [Distinct,rr,ref,lit,a,b,c,Ne.symm c]
  constructor
  · exact ⟨List.forall_mem_append.mpr
      ⟨fun w m => root.trans (marks.inside w m),fun w m => inside.trans (sub.inside w m)⟩,
      List.pairwise_append.mpr ⟨marks.unique,sub.unique,
        fun w i v j => apart (sub.inside v j) (marks.inside w i) sep⟩⟩
  · exact ⟨List.forall_mem_cons.mpr ⟨root.trans path,fun w m => inside.trans (uses.1 w m)⟩,
      List.pairwise_cons.mpr ⟨fun w m => apart (uses.1 w m) path sep,uses.2⟩⟩

end IntLet
end Pipeline.Surface.Tr.Fragment
