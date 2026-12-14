import Pipeline.Surface.Tr.FragmentInterleave

/-! # Experimental F0019 / #248, source inversion for mixed prefixes -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Branch
open _root_.Surface Variant
open Sequential (scanAt scan_induction)

/-- Lexical classification leaves the nominal owner to source inference. -/
inductive Kind where
  | variant
  | number

abbrev Kinds := List (String × Kind)
abbrev Site := Kinds → SExpr → Prop

inductive Code (I K : Site) : Kinds → List SStmt → SExpr → Prop where
  | done {ns e} (tail : K ns e) : Code I K ns [] e
  | step (b : Sequential.Binding) {ns ss e} (init : I ns b.value)
      (rest : Code I K ((b.binder.text,.variant) :: ns) ss e) : Code I K ns (b.stmt :: ss) e
  | number (b : Sequential.Binding) {ns ss e}
      (init : (∃ v sp, b.value = .mk (.int v) sp) ∨
        ∃ r : LocalRef, b.value = r.name ∧ ns.lookup r.use.text = some .number)
      (rest : Code I K ((b.binder.text,.number) :: ns) ss e) : Code I K ns (b.stmt :: ss) e

def Allowed (h : Header) : Nat → Site
  | 0 => fun _ _ => False
  | d+1 => fun ns e =>
    (∃ p sp, e = .mk (.path p) sp ∧ ∀ x, p.segments = [x] →
      ns.lookup x.text = some .variant ∨ (ns.lookup x.text = none ∧ x.text ∉ formalNames h.2)) ∨
    ∃ ss t p sp, e = .mk (.block (.mk ss t p)) sp ∧ Code (Allowed h d) (Allowed h d) ns ss t

def Interleaved (h : Header) :=
  h.2.kind = .fn ∧ ∃ ss l r sp p, h.2.body = .mk ss (.mk (.binary .eq l r) sp) p ∧
    Code (Allowed h 16) (fun ns _ => Allowed h 15 ns l ∧ Allowed h 15 ns r)
      [] ss (.mk (.binary .eq l r) sp)

def Tracks (h : Header) (ns : Kinds) (ρ : Env) :=
  ∀ x, match ns.lookup x with
  | none => ρ.lookup x = (Sequential.locals h []).lookup x
  | some .number => ρ.lookup x = some .int
  | some .variant => ∃ o, ρ.lookup x = some (.tag o)

variable {s : Schema} {h : Header} {ρ : Env} {ns : Kinds} {ss : List SStmt}
  {t : Typed} {e : SExpr} {d : Nat}

theorem Tracks.push {σ} {b : Kind} (a : Tracks h ns ρ) (x : String)
    (sort : (b = .variant ∧ ∃ o, σ = SortTy.tag o) ∨ (b = .number ∧ σ = .int)) :
    Tracks h ((x,b) :: ns) ((x,σ) :: ρ) := by
  intro y
  by_cases eq : y = x
  · rcases sort with ⟨rfl,_,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [eq]
  simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
  exact a y

/-- Scan both terminal shapes with the inferred sort. Each initializer
uses the old scope. The suffix sees precisely one new binding. -/
theorem scan_mixed {A K : Site} {I : Init} {Q : String → TraceEnd} {want sizes} {R : String → Prop}
    (start : ∀ {ys env u v}, Tracks h ys env → A ys u →
      expr s h.1.isSome d env false none u = some v →
      ∃ o ps ws n, v.ty = .tag o ∧ I o u env ps ws n ∧ n ≤ v.size.nodes + 16)
    (finish : ∀ {ys env v}, Tracks h ys env → K ys e →
      expr s h.1.isSome d env false want e = some v → v.ty = t.ty →
      ∃ o ps ws n, R o ∧ Q o env ps ws n ∧ n ≤ v.size.nodes + 16)
    (run : scanAt d s h.1.isSome ρ false want sizes ss e = some t)
    (a : Tracks h ns ρ) (form : Code A K ns ss e) :
    ∃ o ps ws n, R o ∧ Line true I (Q o) ρ ss ps ws n ∧
      max 16 n + (sizes.map (·.nodes)).sum ≤ t.size.nodes + 16 := by
  refine scan_induction (fun env zs stmts => ∀ ys, Tracks h ys env → Code A K ys stmts e →
    ∃ o ps ws n, R o ∧ Line true I (Q o) env stmts ps ws n ∧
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
      obtain ⟨_,_,_,_,res,next,bound⟩ := ih _ (ag.push _ (.inl ⟨rfl,o,rfl⟩)) later
      exact ⟨_,_,_,_,res,.step b name (.variant value) next,by simp [node] at bound; omega⟩
    | number b form later =>
      obtain ⟨i,name,init,ih⟩ := binding b rfl
      have fact : i.ty = .int ∧ ∃ m n, Entry true I .int b.value env [m] [m] n ∧ n ≤ 2 := by
        cases d with
        | zero => contradiction
        | succ =>
          rcases form with ⟨v,sp,eq⟩ | ⟨r,eq,found⟩
          · rw [eq,expr] at init
            simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at init
            obtain ⟨_,_,rfl⟩ := init
            rw [eq]
            exact ⟨rfl,_,1,.literal v sp,by decide⟩
          · have hit := ag r.use.text
            rw [found] at hit
            change env.lookup r.use.text = some .int at hit
            rw [eq,LocalRef.name,expr] at init
            simp [resolveValue,hit] at init
            rw [eq]
            exact ⟨by cases init; rfl,_,2,.copy r rfl hit,by decide⟩
      obtain ⟨ty,_,_,value,small⟩ := fact
      rw [ty] at ih
      obtain ⟨_,_,_,_,res,next,bound⟩ := ih _ (ag.push _ (.inr ⟨rfl,rfl⟩)) later
      exact ⟨_,_,_,_,res,.step b name value next,by simp [node] at bound; omega⟩

def PairOf (copies : Bool) (s : Schema) (l r : SExpr) (o : String) : TraceEnd := fun ρ ps ws n =>
  ∃ xs us ys vs a b, Tree copies s 15 (rhsFirst 15 l r) o l ρ xs us a ∧
    Tree copies s 15 (!rhsFirst 15 l r) o r ρ ys vs b ∧ ps = xs ++ ys ∧
    ws = (if rhsFirst 15 l r then vs ++ us else us ++ vs) ∧ n = max a b + 1

abbrev Comparison := PairOf true

theorem Equal.pairOf {l r o ps ws n} (c : Equal s l r o ρ ps ws n) :
    PairOf false s l r o ρ ps ws n := by
  obtain ⟨_,_,_,_,_,_,x,y,rfl,rfl,rfl⟩ := c
  exact ⟨_,_,_,_,_,_,x.tree,y.tree,rfl,rfl,rfl⟩

theorem Allowed.derive {want sel} (a : Tracks h ns ρ) (side : Allowed h d ns e)
    (run : expr s h.1.isSome d ρ false want e = some t)
    (ctx : want = expect sel t.ty) :
    ∃ o ps ws n, t.ty = .tag o ∧ Tree true s d sel o e ρ ps ws n ∧ n ≤ t.size.nodes + 16 := by
  induction d generalizing ns ρ e t want sel with
  | zero => contradiction
  | succ d ih =>
    rcases side with path | ⟨ss,tail,p,sp,rfl,body⟩
    · obtain ⟨p,sp,rfl,allowed⟩ := path
      have ok : ∀ x, p.segments = [x] → (∃ o, ρ.lookup x.text = some (.tag o)) ∨
          (ρ.lookup x.text = none ∧ (Sequential.locals h []).lookup x.text = none) := by
        intro x eq
        have ag := a x.text
        rcases allowed x eq with hit | ⟨miss,no⟩
        · rw [hit] at ag
          exact .inl ag
        rw [miss] at ag
        have free : (Sequential.locals h []).lookup x.text = none := by
          apply List.lookup_eq_none_iff.mpr
          simp [Sequential.locals]
          grind
        exact .inr ⟨Eq.trans ag free,free⟩
      obtain ⟨_,_,ty,atom⟩ := path_atom (h := h) ⟨p,sp,rfl,ok⟩ run ctx
      exact ⟨_,_,_,_,ty,Or.inl ⟨_,atom,rfl,rfl,rfl⟩,by omega⟩
    rw [expr] at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨v,loop,rfl⟩ := run
    obtain ⟨o,ps,ws,n,ty,chain,bound⟩ :=
      scan_mixed (sizes := []) (t := v) (I := Tree true s d false)
        (Q := fun o => Tree true s d sel o tail) (R := fun o => v.ty = .tag o)
        (fun ag inner read => ih ag inner read rfl)
        (fun ag inner read eq => by
          obtain ⟨_,_,_,_,ty,tr,b⟩ := ih (sel := sel) ag inner read (by rw [eq]; exact ctx)
          exact ⟨_,_,_,_,eq.symm.trans ty,tr,b⟩) loop a body
    exact ⟨o,_,_,_,ty,Or.inr ⟨_,_,_,_,_,_,_,rfl,chain,rfl,rfl,rfl⟩,by simp [node]; omega⟩

theorem mixed_equality {l r : SExpr} {sp want} (a : Tracks h ns ρ)
    (left : Allowed h 15 ns l) (right : Allowed h 15 ns r)
    (run : expr s h.1.isSome 16 ρ false want (.mk (.binary .eq l r) sp) = some t) :
    ∃ o ps ws n, Comparison s l r o ρ ps ws n ∧ n ≤ t.size.nodes + 16 := by
  rw [expr] at run
  dsimp only at run
  simp only [show (_root_.Surface.BinaryOp.eq == .eq) = true from rfl,Bool.true_and] at run
  unfold Comparison PairOf rhsFirst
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
def Schedule (s : Schema) (h : Header) (ps ws : List Mark) :=
  ∃ ss l r sp p o n, h.2.body = .mk ss (.mk (.binary .eq l r) sp) p ∧
    Line true (Tree true s 16 false) (Comparison s l r o) (Sequential.locals h []) ss ps ws n ∧ n ≤ 272

theorem schedule {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : g.files = [f]) (mem : h ∈ f.ast.items.flatMap headers)
    (shape : Interleaved h) : ∃ ps ws, Schedule src.layout h ps ws := by
  obtain ⟨kind,ss,l,r,sp,p,body,form⟩ := shape
  obtain ⟨t,run,_⟩ := body_inputs v hf h mem
  have bound := Sequential.budgets v hf h mem t run
  rw [body] at run
  change scanAt 16 src.layout h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
    (some (resultSort h.2)) [] ss (.mk (.binary .eq l r) sp) = some t at run
  rw [kind] at run
  have start : Tracks h [] (Sequential.locals h []) := fun _ => rfl
  obtain ⟨o,ps,ws,n,_,chain,small⟩ :=
    scan_mixed (I := Tree true src.layout 16 false) (Q := Comparison src.layout l r) (R := fun _ => True)
      (fun a form read => form.derive (sel := false) a read rfl)
      (fun a sides last _ => by
        obtain ⟨_,_,_,_,ok,lim⟩ := mixed_equality a sides.1 sides.2 last
        exact ⟨_,_,_,_,trivial,ok,lim⟩) run start form
  exact ⟨ps,ws,ss,l,r,sp,p,o,n,body,chain,by omega⟩

theorem Schedule.perm {ps ws} (plan : Schedule s h ps ws) : ps.Perm ws := by
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := plan
  apply c.perm (fun v => v.perm)
  rintro _ _ _ _ ⟨_,_,_,_,_,_,l,r,rfl,rfl,_⟩
  have both := l.perm.append r.perm
  split
  · exact both.trans List.perm_append_comm
  · exact both

end Pipeline.Surface.Tr.Fragment.TypedChain.Branch
