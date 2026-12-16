import Pipeline.Surface.Tr.FragmentScopeTree

/-! # Experimental F0019 / #248, typed initializer segments -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Branch
open _root_.Surface Variant
open Sequential (scanAt scan_induction)

abbrev Test := List String → SExpr → Prop

/-- Both the initializer and the return descend at the depth of the
enclosing list. Only the rest of the list sees the new name. -/
inductive Steps (I K : Test) : List String → List SStmt → SExpr → Prop where
  | done {ns e} (tail : K ns e) : Steps I K ns [] e
  | step (b : Sequential.Binding) {ns ss e} (init : I ns b.value)
      (rest : Steps I K (b.binder.text :: ns) ss e) : Steps I K ns (b.stmt :: ss) e

def Form (h : Header) : Nat → Test
  | 0 => fun _ _ => False
  | d+1 => fun ns e => PathEnd h ns e ∨ ∃ ss t p sp,
      e = .mk (.block (.mk ss t p)) sp ∧ Steps (Form h d) (Form h d) ns ss t

def Shape (h : Header) :=
  h.2.kind = .fn ∧ ∃ ss l r sp p, h.2.body = .mk ss (.mk (.binary .eq l r) sp) p ∧
    Steps (Form h 16) (fun ns _ => Form h 15 ns l ∧ Form h 15 ns r) [] ss (.mk (.binary .eq l r) sp)

abbrev TraceEnd := Env → List Mark → List Mark → Nat → Prop
abbrev Init := String → SExpr → TraceEnd

/-- The first list is in source order, the second in execution order.
Concatenate complete segments before extending either with the suffix. -/
inductive Spine (I : Init) (K : TraceEnd) :
    Env → List SStmt → List Mark → List Mark → Nat → Prop where
  | done {ρ n ps ws} (tail : K ρ ps ws n) : Spine I K ρ [] ps ws n
  | step (b : Sequential.Binding) {ρ n o xs us ps ws ss a}
      (name : one ⟨[b.binder],b.lhs⟩ = some b.binder.text)
      (init : I o b.value ρ xs us a)
      (rest : Spine I K ((b.binder.text,.tag o) :: ρ) ss ps ws n) :
      Spine I K ρ (b.stmt :: ss) (xs ++ ps) (us ++ ws) (max a n + 1)

def Value (s : Schema) : Nat → Bool → Init
  | 0 => fun _ _ _ _ _ _ _ => False
  | d+1 => fun sel o e ρ ps ws n =>
      (∃ m, Atom s ρ sel e o m ∧ ps = [m] ∧ ws = [m] ∧ n = 1) ∨
      ∃ ss t p sp qs us a, e = .mk (.block (.mk ss t p)) sp ∧
        Spine (Value s d false) (Value s d sel o t) ρ ss qs us a ∧
        ps = .root o sp :: qs ∧ ws = us ++ [.root o sp] ∧ n = a+1

def Equal (s : Schema) (l r : SExpr) (o : String) : TraceEnd := fun ρ ps ws n =>
  ∃ xs us ys vs a b, Value s 15 (rhsFirst 15 l r) o l ρ xs us a ∧
    Value s 15 (!rhsFirst 15 l r) o r ρ ys vs b ∧ ps = xs ++ ys ∧
    ws = (if rhsFirst 15 l r then vs ++ us else us ++ vs) ∧ n = max a b + 1

variable {s : Schema} {h : Header} {ρ : Env} {ns : List String} {ss : List SStmt}
  {t : Typed} {e : SExpr} {d : Nat}

/-- One inversion of the independent loop, including the size accumulator.
The terminal may require a selected owner. An initializer never receives one. -/
theorem scan {A K : Test} {I : Init} {Q : String → TraceEnd} {want sizes} {R : String → Prop}
    (start : ∀ {ys env u v}, Matches h ys env → A ys u →
      expr s h.1.isSome d env false none u = some v →
      ∃ o ps ws n, v.ty = .tag o ∧ I o u env ps ws n ∧ n ≤ v.size.nodes + 16)
    (finish : ∀ {ys env v}, Matches h ys env → K ys e →
      expr s h.1.isSome d env false want e = some v → v.ty = t.ty →
      ∃ o ps ws n, R o ∧ Q o env ps ws n ∧ n ≤ v.size.nodes + 16)
    (run : scanAt d s h.1.isSome ρ false want sizes ss e = some t)
    (a : Matches h ns ρ) (form : Steps A K ns ss e) :
    ∃ o ps ws n, R o ∧ Spine I (Q o) ρ ss ps ws n ∧
      max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  refine scan_induction (fun env zs stmts => ∀ ys, Matches h ys env → Steps A K ys stmts e →
    ∃ o ps ws n, R o ∧ Spine I (Q o) env stmts ps ws n ∧
      max 16 n + (zs.map (·.nodes)).sum ≤ t.size.nodes + 16) run ?_ ?_ ns a form
  · intro env zs v last eq ys ag empty
    cases empty with
    | done endpt =>
      obtain ⟨_,_,_,_,res,ok,bound⟩ := finish ag endpt last (by rw [eq])
      exact ⟨_,_,_,_,res,.done ok,by rw [eq]; simp [node]; omega⟩
  · intro env zs st rest binding _ ys ag step
    cases step with
    | step b form later =>
      obtain ⟨i,name,init,ih⟩ := binding b rfl
      obtain ⟨o,_,_,_,ty,value,small⟩ := start ag form init
      rw [ty] at ih
      obtain ⟨_,_,_,_,res,next,bound⟩ := ih _ (ag.push _ _) later
      exact ⟨_,_,_,_,res,.step b name value next,by simp [node] at bound; omega⟩

theorem Form.derive {want sel} (a : Matches h ns ρ) (side : Form h d ns e)
    (run : expr s h.1.isSome d ρ false want e = some t)
    (ctx : want = expect sel t.ty) :
    ∃ o ps ws n, t.ty = .tag o ∧ Value s d sel o e ρ ps ws n ∧ n ≤ t.size.nodes + 16 := by
  induction d generalizing ns ρ e t want sel with
  | zero => contradiction
  | succ d ih =>
    rcases side with path | ⟨ss,tail,p,sp,rfl,body⟩
    · obtain ⟨_,_,ty,atom⟩ := a.atom path run ctx
      exact ⟨_,_,_,_,ty,Or.inl ⟨_,atom,rfl,rfl,rfl⟩,by omega⟩
    rw [expr] at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨v,loop,rfl⟩ := run
    obtain ⟨o,ps,ws,n,ty,chain,bound⟩ :=
      scan (sizes := []) (t := v) (I := Value s d false)
        (Q := fun o => Value s d sel o tail) (R := fun o => v.ty = .tag o)
        (fun ag inner read => ih ag inner read rfl)
        (fun ag inner read eq => by
          obtain ⟨_,_,_,_,ty,tr,b⟩ := ih (sel := sel) ag inner read (by rw [eq]; exact ctx)
          exact ⟨_,_,_,_,eq.symm.trans ty,tr,b⟩) loop a body
    exact ⟨o,_,_,_,ty,Or.inr ⟨_,_,_,_,_,_,_,rfl,chain,rfl,rfl,rfl⟩,by simp [node]; omega⟩

theorem equality {l r : SExpr} {sp want} (a : Matches h ns ρ)
    (left : Form h 15 ns l) (right : Form h 15 ns r)
    (run : expr s h.1.isSome 16 ρ false want (.mk (.binary .eq l r) sp) = some t) :
    ∃ o ps ws n, Equal s l r o ρ ps ws n ∧ n ≤ t.size.nodes + 16 := by
  rw [expr] at run
  dsimp only at run
  simp only [show (_root_.Surface.BinaryOp.eq == .eq) = true from rfl,Bool.true_and] at run
  unfold Equal rhsFirst
  cases dir : needsContext 15 l && !needsContext 15 r <;>
    simp only [dir,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
      Option.bind_eq_some_iff,pure,Option.some.injEq] at run ⊢
  · obtain ⟨i,hi,j,hj,_,rfl,_,ok,rfl⟩ := run
    have same := same_sort ok
    obtain ⟨o,_,_,_,li,x,boundX⟩ := left.derive (sel := false) a hi rfl
    obtain ⟨w,_,_,_,rj,y,boundY⟩ := right.derive (sel := true) a hj (by rw [same]; rfl)
    rw [li,rj] at same
    cases same
    exact ⟨_,_,_,_,⟨_,_,_,_,_,_,x,y,rfl,rfl,rfl⟩,by simp [node]; omega⟩
  · obtain ⟨j,hj,i,hi,_,rfl,_,ok,rfl⟩ := run
    have same := same_sort ok
    obtain ⟨w,_,_,_,rj,y,boundY⟩ := right.derive (sel := false) a hj rfl
    obtain ⟨o,_,_,_,li,x,boundX⟩ := left.derive (sel := true) a hi (by rw [same]; rfl)
    rw [li,rj] at same
    cases same
    exact ⟨_,_,_,_,⟨_,_,_,_,_,_,x,y,rfl,rfl,rfl⟩,by simp [node]; omega⟩

/-- Charge the longer child at each binding and equality, plus one
for each enclosing node. This bound alone says nothing about checker or translator fuel. -/
def Plan (s : Schema) (h : Header) (ps ws : List Mark) :=
  ∃ ss l r sp p o n, h.2.body = .mk ss (.mk (.binary .eq l r) sp) p ∧
    Spine (Value s 16 false) (Equal s l r o) (Sequential.locals h []) ss ps ws n ∧ n ≤ 272

theorem derive {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : g.files = [f]) (mem : h ∈ f.ast.items.flatMap headers)
    (shape : Shape h) : ∃ ps ws, Plan src.layout h ps ws := by
  obtain ⟨kind,ss,l,r,sp,p,body,form⟩ := shape
  obtain ⟨t,run,_⟩ := body_inputs v hf h mem
  have bound := Sequential.budgets v hf h mem t run
  rw [body] at run
  change scanAt 16 src.layout h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
    (some (resultSort h.2)) [] ss (.mk (.binary .eq l r) sp) = some t at run
  rw [kind] at run
  have start : Matches h [] (Sequential.locals h []) := ⟨by simp,fun _ _ => rfl⟩
  obtain ⟨o,ps,ws,n,_,chain,small⟩ :=
    scan (I := Value src.layout 16 false) (Q := Equal src.layout l r) (R := fun _ => True)
      (fun a form read => form.derive (sel := false) a read rfl)
      (fun a sides last _ => by
        obtain ⟨_,_,_,_,ok,lim⟩ := equality a sides.1 sides.2 last
        exact ⟨_,_,_,_,trivial,ok,lim⟩) run start form
  exact ⟨ps,ws,ss,l,r,sp,p,o,n,body,chain,by omega⟩

/-- Permutation includes multiplicities, independently of placement
or freshness. The defining equations fix the exact order as well. -/
theorem Spine.perm {I K ps ws n} (c : Spine I K ρ ss ps ws n)
    (init : ∀ {o e ρ xs us i}, I o e ρ xs us i → xs.Perm us)
    (tail : ∀ {ρ xs us i}, K ρ xs us i → xs.Perm us) : ps.Perm ws := by
  induction c with
  | done t => exact tail t
  | step _ _ value _ ih => exact (init value).append ih

theorem Value.perm {sel o ps ws n} (v : Value s d sel o e ρ ps ws n) : ps.Perm ws := by
  induction d generalizing sel o e ρ ps ws n with
  | zero => contradiction
  | succ d ih =>
    rcases v with ⟨_,_,rfl,rfl,_⟩ | ⟨_,_,_,sp,_,_,_,_,c,rfl,rfl,_⟩
    · exact .refl _
    have sub := c.perm (fun t => ih t) (fun t => ih t)
    exact (sub.cons _).trans (List.perm_append_comm (l₁ := [Mark.root o sp]))

theorem Plan.perm {ps ws} (plan : Plan s h ps ws) : ps.Perm ws := by
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := plan
  apply c.perm (fun v => v.perm)
  rintro _ _ _ _ ⟨_,_,_,_,_,_,l,r,rfl,rfl,_⟩
  have both := l.perm.append r.perm
  split
  · exact both.trans List.perm_append_comm
  · exact both

end Pipeline.Surface.Tr.Fragment.TypedChain.Branch
