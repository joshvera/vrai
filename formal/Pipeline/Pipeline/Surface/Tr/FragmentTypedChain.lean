import Pipeline.Surface.Tr.FragmentClassify
import Pipeline.Surface.Tr.FragmentScanInduction

/-! # Experimental F0019 / #248, typed path bindings with a common continuation -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain
open _root_.Surface Variant
open Sequential (scanAt scan_induction)

/-- Source coverage mentions names and syntax only. A bare initializer
can read a previous binding or a non-formal name. -/
def PathEnd (h : Header) (ns : List String) (e : SExpr) :=
  ∃ p sp, e = .mk (.path p) sp ∧
    ∀ x, p.segments = [x] → x.text ∈ ns ∨ x.text ∉ formalNames h.2

inductive Prefix (h : Header) (K : List String → SExpr → Prop) :
    List String → List SStmt → SExpr → Prop where
  | done {ns e} (tail : K ns e) : Prefix h K ns [] e
  | step (b : Sequential.Binding) {ns ss e}
      (path : PathEnd h ns b.value)
      (rest : Prefix h K (b.binder.text :: ns) ss e) : Prefix h K ns (b.stmt :: ss) e

inductive Side (h : Header) (ns : List String) : SExpr → Prop where
  | direct {e} (path : PathEnd h ns e) : Side h ns e
  | block {ss e p sp} (body : Prefix h (PathEnd h) ns ss e) :
      Side h ns (.mk (.block (.mk ss e p)) sp)

def Shape (h : Header) :=
  h.2.kind = .fn ∧ ∃ ss l r sp p, h.2.body = .mk ss (.mk (.binary .eq l r) sp) p ∧
    Prefix h (fun ns _ => Side h ns l ∧ Side h ns r) [] ss (.mk (.binary .eq l r) sp)

/-- In source order, independent of which sibling the checker visits first. -/
inductive Mark where
  | ctor (owner : String) (path : _root_.Surface.Path) (sp : Span)
  | use (owner : String) (r : LocalRef)
  | root (owner : String) (sp : Span)
  | number (sp : Span)
  | copy (r : LocalRef)

inductive Atom (s : Schema) (ρ : Env) (sel : Bool) : SExpr → String → Mark → Prop where
  | ctor {owner path sp} (hit : Trace s ρ owner sel path) :
      Atom s ρ sel (.mk (.path path) sp) owner (.ctor owner path sp)
  | use (r : LocalRef) {owner} (hit : ρ.lookup r.use.text = some (.tag owner)) :
      Atom s ρ sel r.name owner (.use owner r)

abbrev End := Env → List Mark → Nat → Prop

inductive Chain (s : Schema) (K : End) : Env → List SStmt → List Mark → Nat → Prop where
  | done {ρ n ps} (tail : K ρ ps n) : Chain s K ρ [] ps n
  | step (b : Sequential.Binding) {ρ n o p ps ss}
      (name : one ⟨[b.binder],b.lhs⟩ = some b.binder.text)
      (init : Atom s ρ false b.value o p)
      (rest : Chain s K ((b.binder.text,.tag o) :: ρ) ss ps n) :
      Chain s K ρ (b.stmt :: ss) (p :: ps) (n+1)

def Return (s : Schema) (sel : Bool) (e : SExpr) (o : String) : End := fun ρ ps n =>
  ∃ p, Atom s ρ sel e o p ∧ ps = [p] ∧ n = 1

inductive Operand (s : Schema) (ρ : Env) (o : String) (sel : Bool) :
    SExpr → List Mark → Nat → Prop where
  | direct {e p} (hit : Atom s ρ sel e o p) : Operand s ρ o sel e [p] 1
  | block {ss e p sp ps n} (body : Chain s (Return s sel e o) ρ ss ps n) :
      Operand s ρ o sel (.mk (.block (.mk ss e p)) sp) (.root o sp :: ps) (n+1)

/-- Both sides start in the same lexical environment. In particular the
first side's additions cannot influence the other's constructor fallback. -/
def Equal (s : Schema) (l r : SExpr) (o : String) : End := fun ρ ps n =>
  ∃ xs ys a b, Operand s ρ o (rhsFirst 15 l r) l xs a ∧
    Operand s ρ o (!rhsFirst 15 l r) r ys b ∧ ps = xs ++ ys ∧ n = max a b + 1

structure Matches (h : Header) (ns : List String) (ρ : Env) : Prop where
  bound : ∀ x ∈ ns, ∃ o, ρ.lookup x = some (.tag o)
  other : ∀ x, x ∉ ns → ρ.lookup x = (Sequential.locals h []).lookup x

variable {s : Schema} {h : Header} {ρ : Env} {ns : List String} {ss : List SStmt}
  {t : Typed} {e : SExpr} {d : Nat}

theorem Matches.push (a : Matches h ns ρ) (x o : String) :
    Matches h (x :: ns) ((x,.tag o) :: ρ) := by
  constructor
  · intro y mem
    by_cases eq : y = x
    · exact ⟨o,by simp [eq]⟩
    obtain ⟨w,hit⟩ := a.bound y ((List.mem_cons.mp mem).resolve_left eq)
    exact ⟨w,by simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,hit]⟩
  · intro y miss
    obtain ⟨ne,no⟩ := not_or.mp (mt List.mem_cons.mpr miss)
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,a.other _ no]

/-- Separate the single-name lexical test from constructor inversion.
The miss case also excludes a state formal. -/
theorem path_atom {want sel} (path : ∃ p sp, e = .mk (.path p) sp ∧
    ∀ x, p.segments = [x] → (∃ o, ρ.lookup x.text = some (.tag o)) ∨
      (ρ.lookup x.text = none ∧ (Sequential.locals h []).lookup x.text = none))
    (run : expr s h.1.isSome d ρ false want e = some t)
    (ctx : want = expect sel t.ty) :
    ∃ o p, t.ty = .tag o ∧ Atom s ρ sel e o p := by
  obtain ⟨path,sp,rfl,allowed⟩ := path
  cases d with
  | zero => contradiction
  | succ d =>
    obtain ⟨xs,q⟩ := path
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil =>
        rcases allowed x rfl with ⟨o,hit⟩ | ⟨free,miss⟩
        · refine ⟨o,_,?_,.use ⟨x,q,sp⟩ hit⟩
          rw [expr] at run
          simp [resolveValue,hit] at run
          cases run; rfl
        rw [expr] at run
        simp only [resolveValue,free,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
        obtain ⟨_,ctor,rfl⟩ := run
        obtain ⟨o,rfl⟩ := Classify.constructor_tag ctor
        have old : Trace s (Sequential.locals h []) o sel ⟨[x],q⟩ := by
          apply of_expr (h := h) (d := 1) (t := ⟨.tag o,leaf⟩) (sp := sp) _ rfl
          rw [expr,show expect sel (.tag o) = want from ctx.symm]
          simp only [resolveValue,miss,ctor]
          rfl
        cases old with
        | bare b => exact ⟨o,_,rfl,.ctor (.bare ⟨free,b.member,b.unique⟩)⟩
      | cons y ys =>
        cases ys with
        | cons => contradiction
        | nil =>
          rw [expr] at run
          simp only [resolveValue,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
          obtain ⟨_,ctor,rfl⟩ := run
          obtain ⟨o,rfl⟩ := Classify.constructor_tag ctor
          have old : Trace s (Sequential.locals h []) o sel ⟨[x,y],q⟩ := by
            apply of_expr (h := h) (d := 1) (t := ⟨.tag o,leaf⟩) (sp := sp) _ rfl
            rw [expr,show expect sel (.tag o) = want from ctx.symm]
            simp only [resolveValue,ctor]
            rfl
          cases old with
          | qualified name mem => exact ⟨o,_,rfl,.ctor (.qualified name mem)⟩

/-- Only use the old constructor inversion after a miss or qualification.
A lexical hit records a local even when its spelling names a constructor. -/
theorem Matches.atom {want sel} (a : Matches h ns ρ) (path : PathEnd h ns e)
    (run : expr s h.1.isSome d ρ false want e = some t)
    (ctx : want = expect sel t.ty) :
    ∃ o p, t.ty = .tag o ∧ Atom s ρ sel e o p := by
  apply path_atom (h := h) _ run ctx
  obtain ⟨p,sp,rfl,allowed⟩ := path
  refine ⟨p,sp,rfl,?_⟩
  intro x hx
  by_cases mem : x.text ∈ ns
  · exact .inl (a.bound _ mem)
  have no := (allowed x hx).resolve_left mem
  have miss : (Sequential.locals h []).lookup x.text = none := by
    apply List.lookup_eq_none_iff.mpr
    simp [Sequential.locals]
    grind
  exact .inr ⟨(a.other _ mem).trans miss,miss⟩

/-- One pass over the successful source loop for both kinds of terminal.
The terminal determines the owner. No caller supplies that owner, a list
of inferred sorts, or a successful checker traversal. -/
theorem derivePrefix {K : List String → SExpr → Prop} {Q : String → End}
    {want sizes} {R : String → Prop}
    (finish : ∀ {ys env v}, Matches h ys env → K ys e →
      expr s h.1.isSome d env false want e = some v → v.ty = t.ty →
      ∃ o ps n, R o ∧ Q o env ps n ∧ n ≤ v.size.nodes + 16)
    (run : scanAt d s h.1.isSome ρ false want sizes ss e = some t)
    (a : Matches h ns ρ) (form : Prefix h K ns ss e) :
    ∃ o ps n, R o ∧ Chain s (Q o) ρ ss ps n ∧
      max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  refine scan_induction (fun env zs stmts => ∀ ys, Matches h ys env → Prefix h K ys stmts e →
    ∃ o ps n, R o ∧ Chain s (Q o) env stmts ps n ∧
      max 16 n + (zs.map (·.nodes)).sum ≤ t.size.nodes + 16) run ?_ ?_ ns a form
  · intro env zs v last eq ys ag empty
    cases empty with
    | done endpt =>
      obtain ⟨_,_,_,res,ok,bound⟩ := finish ag endpt last (by rw [eq])
      exact ⟨_,_,_,res,.done ok,by rw [eq]; simp [node]; omega⟩
  · intro env zs st rest binding _ ys ag step
    cases step with
    | step b path later =>
      obtain ⟨i,name,init,ih⟩ := binding b rfl
      obtain ⟨o,_,ty,atom⟩ := ag.atom (sel := false) path init rfl
      rw [ty] at ih
      obtain ⟨_,_,_,res,next,bound⟩ := ih _ (ag.push _ _) later
      exact ⟨_,_,_,res,.step b name atom next,by simp [node] at bound; omega⟩

theorem Side.derive {want sel} (a : Matches h ns ρ) (side : Side h ns e)
    (run : expr s h.1.isSome d ρ false want e = some t)
    (ctx : want = expect sel t.ty) :
    ∃ o ps n, t.ty = .tag o ∧ Operand s ρ o sel e ps n ∧ n ≤ t.size.nodes + 16 := by
  cases side with
  | direct path =>
    obtain ⟨_,_,ty,atom⟩ := a.atom path run ctx
    exact ⟨_,_,_,ty,.direct atom,by omega⟩
  | @block ss tail p sp body =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨v,scan,rfl⟩ := run
      have endpt : ∀ {ys env u}, Matches h ys env → PathEnd h ys tail →
          expr s h.1.isSome d env false want tail = some u → u.ty = v.ty →
          ∃ o ps n, v.ty = .tag o ∧ Return s sel tail o env ps n ∧ n ≤ u.size.nodes + 16 := by
        intro ys env u ag path read eq
        obtain ⟨o,_,ty,atom⟩ := ag.atom (sel := sel) path read (by rw [eq]; exact ctx)
        exact ⟨o,_,_,eq.symm.trans ty,⟨_,atom,rfl,rfl⟩,by omega⟩
      obtain ⟨_,_,_,ty,chain,bound⟩ :=
        derivePrefix (sizes := []) (t := v) endpt scan a body
      exact ⟨_,_,_,ty,.block chain,by simp [node]; omega⟩

theorem equality {l r : SExpr} {sp want} (a : Matches h ns ρ)
    (left : Side h ns l) (right : Side h ns r)
    (run : expr s h.1.isSome 16 ρ false want (.mk (.binary .eq l r) sp) = some t) :
    ∃ o ps n, Equal s l r o ρ ps n ∧ n ≤ t.size.nodes + 16 := by
  rw [expr] at run
  dsimp only at run
  simp only [show (_root_.Surface.BinaryOp.eq == .eq) = true from rfl,Bool.true_and] at run
  unfold Equal rhsFirst
  cases dir : needsContext 15 l && !needsContext 15 r <;>
    simp only [dir,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
      Option.bind_eq_some_iff,pure,Option.some.injEq] at run ⊢
  · obtain ⟨i,hi,j,hj,_,rfl,_,ok,rfl⟩ := run
    have same := same_sort ok
    obtain ⟨o,_,_,li,x,boundX⟩ := left.derive (sel := false) a hi rfl
    obtain ⟨w,_,_,rj,y,boundY⟩ := right.derive (sel := true) a hj (by rw [same]; rfl)
    rw [li,rj] at same
    cases same
    exact ⟨_,_,_,⟨_,_,_,_,x,y,rfl,rfl⟩,by simp [node]; omega⟩
  · obtain ⟨j,hj,i,hi,_,rfl,_,ok,rfl⟩ := run
    have same := same_sort ok
    obtain ⟨w,_,_,rj,y,boundY⟩ := right.derive (sel := false) a hj rfl
    obtain ⟨o,_,_,li,x,boundX⟩ := left.derive (sel := true) a hi (by rw [same]; rfl)
    rw [li,rj] at same
    cases same
    exact ⟨_,_,_,⟨_,_,_,_,x,y,rfl,rfl⟩,by simp [node]; omega⟩

/-- The cost counts source paths, scopes and the longer branch at an
equality. This bound alone says nothing about checker or translator fuel. -/
def Plan (s : Schema) (h : Header) (ps : List Mark) :=
  ∃ ss l r sp p o n, h.2.body = .mk ss (.mk (.binary .eq l r) sp) p ∧
    Chain s (Equal s l r o) (Sequential.locals h []) ss ps n ∧ n ≤ 272

theorem derive {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : g.files = [f]) (mem : h ∈ f.ast.items.flatMap headers)
    (shape : Shape h) : ∃ ps, Plan src.layout h ps := by
  obtain ⟨kind,ss,l,r,sp,p,body,form⟩ := shape
  obtain ⟨t,run,_⟩ := body_inputs v hf h mem
  have bound := Sequential.budgets v hf h mem t run
  rw [body] at run
  change scanAt 16 src.layout h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
    (some (resultSort h.2)) [] ss (.mk (.binary .eq l r) sp) = some t at run
  rw [kind] at run
  have start : Matches h [] (Sequential.locals h []) := ⟨by simp,fun _ _ => rfl⟩
  obtain ⟨o,ps,n,_,chain,small⟩ :=
    derivePrefix (Q := Equal src.layout l r) (R := fun _ => True)
      (fun a sides last _ => by
        obtain ⟨_,_,_,ok,lim⟩ := equality a sides.1 sides.2 last
        exact ⟨_,_,_,trivial,ok,lim⟩) run start form
  exact ⟨ps,ss,l,r,sp,p,o,n,body,chain,by omega⟩

end Pipeline.Surface.Tr.Fragment.TypedChain
