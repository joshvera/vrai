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

inductive Series (N I K : Site) : Kinds → List SStmt → SExpr → Prop where
  | done {ns e} (tail : K ns e) : Series N I K ns [] e
  | step (b : Sequential.Binding) {ns ss e} (init : I ns b.value)
      (rest : Series N I K ((b.binder.text,.variant) :: ns) ss e) : Series N I K ns (b.stmt :: ss) e
  | number (b : Sequential.Binding) {ns ss e}
      (init : N ns b.value)
      (rest : Series N I K ((b.binder.text,.number) :: ns) ss e) : Series N I K ns (b.stmt :: ss) e

def Basic : Site := fun ns e =>
  (∃ v sp, e = .mk (.int v) sp) ∨
  ∃ r : LocalRef, e = r.name ∧ ns.lookup r.use.text = some .number

/-- Integer blocks have arbitrary sequential integer prefixes. Each new
binder is classified only in the suffix. There is no expected sort. -/
inductive Numeric : Site where
  | atom {ns e} (form : Basic ns e) : Numeric ns e
  | block {ns ss t p sp} (body : Series Numeric (fun _ _ => False) Numeric ns ss t) :
      Numeric ns (.mk (.block (.mk ss t p)) sp)

def Side (N : Site) (h : Header) : Nat → Site
  | 0 => fun _ _ => False
  | d+1 => fun ns e =>
    (∃ p sp, e = .mk (.path p) sp ∧ ∀ x, p.segments = [x] →
      ns.lookup x.text = some .variant ∨ (ns.lookup x.text = none ∧ x.text ∉ formalNames h.2)) ∨
    ∃ ss t p sp, e = .mk (.block (.mk ss t p)) sp ∧ Series N (Side N h d) (Side N h d) ns ss t

def SiteShape (N : Site) (h : Header) :=
  h.2.kind = .fn ∧ ∃ ss l r sp p, h.2.body = .mk ss (.mk (.binary .eq l r) sp) p ∧
    Series N (Side N h 16) (fun ns _ => Side N h 15 ns l ∧ Side N h 15 ns r)
      [] ss (.mk (.binary .eq l r) sp)

abbrev Code := Series Basic
abbrev Allowed := Side Basic
abbrev Interleaved := SiteShape Basic
abbrev BlockShape := SiteShape Numeric

def Tracks (h : Header) (ns : Kinds) (ρ : Env) :=
  ∀ x, match ns.lookup x with
  | none => ρ.lookup x = (Sequential.locals h []).lookup x
  | some .number => ρ.lookup x = some .int
  | some .variant => ∃ o, ρ.lookup x = some (.tag o)

variable {s : Schema} {h : Header} {ρ : Env} {ns : Kinds} {ss : List SStmt}
  {t : Typed} {e : SExpr} {d : Nat}

theorem Series.map {N I K N' I' K'}
    (code : Series N I K ns ss e) (num : ∀ {ys u}, N ys u → N' ys u)
    (init : ∀ {ys u}, I ys u → I' ys u) (tail : ∀ {ys u}, K ys u → K' ys u) :
    Series N' I' K' ns ss e := by
  induction code with
  | done v => exact .done (tail v)
  | step b i _ ih => exact .step b (init i) ih
  | number b i _ ih => exact .number b (num i) ih

theorem Allowed.blocks (side : Allowed h d ns e) : Side Numeric h d ns e := by
  induction d generalizing ns e with
  | zero => contradiction
  | succ d ih =>
    rcases side with path | ⟨_,_,_,_,rfl,body⟩
    · exact .inl path
    exact .inr ⟨_,_,_,_,rfl,body.map Numeric.atom (fun t => ih t) (fun t => ih t)⟩

theorem Interleaved.blocks (form : Interleaved h) : BlockShape h := by
  obtain ⟨kind,ss,l,r,sp,p,body,code⟩ := form
  exact ⟨kind,ss,l,r,sp,p,body,code.map Numeric.atom (fun v => Allowed.blocks (d := 16) (h := h) v)
    (fun both => ⟨Allowed.blocks (d := 15) (h := h) both.1,
      Allowed.blocks (d := 15) (h := h) both.2⟩)⟩

theorem Tracks.push {σ} {b : Kind} (a : Tracks h ns ρ) (x : String)
    (sort : (b = .variant ∧ ∃ o, σ = SortTy.tag o) ∨ (b = .number ∧ σ = .int)) :
    Tracks h ((x,b) :: ns) ((x,σ) :: ρ) := by
  intro y
  by_cases eq : y = x
  · rcases sort with ⟨rfl,_,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [eq]
  simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
  exact a y

def Numbers (N : Site) (h : Header) (s : Schema) (d : Nat) (I : Init) :=
  ∀ {ys env u v}, Tracks h ys env → N ys u → expr s h.1.isSome d env false none u = some v →
    v.ty = .int ∧ ∃ ps ws n, Entry true I .int u env ps ws n ∧ n ≤ v.size.nodes + 16

def NumericSite (N : Site) := ∀ {h s d I}, Numbers N h s d I

theorem basic : NumericSite Basic := by
  intro h s d I ns env u i ag form init
  cases d with
  | zero => contradiction
  | succ =>
    rcases form with ⟨v,sp,eq⟩ | ⟨r,eq,found⟩
    · rw [eq,expr] at init
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at init
      obtain ⟨_,_,rfl⟩ := init
      rw [eq]
      exact ⟨rfl,_,_,1,.literal v sp,by omega⟩
    · have hit := ag r.use.text
      rw [found] at hit
      change env.lookup r.use.text = some .int at hit
      rw [eq,LocalRef.name,expr] at init
      simp [resolveValue,hit] at init
      rw [eq]
      exact ⟨by cases init; rfl,_,_,2,.copy r rfl hit,by omega⟩

/-- Scan all three terminal shapes at a common index. Each initializer
uses the old scope. The suffix sees precisely one new binding. -/
theorem scanWith {α : Type} {N A K : Site} {I : Init} {Q : α → TraceEnd} {want sizes} {R : α → Prop}
    (number : Numbers N h s d I)
    (start : ∀ {ys env u v}, Tracks h ys env → A ys u →
      expr s h.1.isSome d env false none u = some v →
      ∃ o ps ws n, v.ty = .tag o ∧ I o u env ps ws n ∧ n ≤ v.size.nodes + 16)
    (finish : ∀ {ys env v}, Tracks h ys env → K ys e →
      expr s h.1.isSome d env false want e = some v → v.ty = t.ty →
      ∃ o ps ws n, R o ∧ Q o env ps ws n ∧ n ≤ v.size.nodes + 16)
    (run : scanAt d s h.1.isSome ρ false want sizes ss e = some t)
    (a : Tracks h ns ρ) (form : Series N A K ns ss e) :
    ∃ o ps ws n, R o ∧ Line true I (Q o) ρ ss ps ws n ∧
      max 16 n + (sizes.map (·.nodes)).sum < t.size.nodes + 16 := by
  refine scan_induction (fun env zs stmts => ∀ ys, Tracks h ys env → Series N A K ys stmts e →
    ∃ o ps ws n, R o ∧ Line true I (Q o) env stmts ps ws n ∧
      max 16 n + (zs.map (·.nodes)).sum < t.size.nodes + 16) run ?_ ?_ ns a form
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
      obtain ⟨ty,_,_,_,value,small⟩ := number ag form init
      rw [ty] at ih
      obtain ⟨_,_,_,_,res,next,bound⟩ := ih _ (ag.push _ (.inr ⟨rfl,rfl⟩)) later
      exact ⟨_,_,_,_,res,.step b name value next,by simp [node] at bound; omega⟩

/-- Scan a mixed prefix at any terminal index. Each initializer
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
  obtain ⟨o,ps,ws,n,r,c,b⟩ := scanWith basic start finish run a form
  exact ⟨o,ps,ws,n,r,c,Nat.le_of_lt b⟩

/-- The inner scan leaves one strict unit for the block node. Together
with the enclosing expression node it pays both translator calls. -/
theorem number_block {N A : Site} {I : Init} {p sp}
    (num : Numbers N h s d I)
    (tag : ∀ {ys env u v}, Tracks h ys env → A ys u →
      expr s h.1.isSome d env false none u = some v →
      ∃ o ps ws n, v.ty = .tag o ∧ I o u env ps ws n ∧ n ≤ v.size.nodes + 16)
    (ag : Tracks h ns ρ) (body : Series N A N ns ss e)
    (init : expr s h.1.isSome (d+1) ρ false none (.mk (.block (.mk ss e p)) sp) = some t) :
    t.ty = .int ∧ ∃ ps ws n, Entry true I .int (.mk (.block (.mk ss e p)) sp) ρ ps ws n ∧
      n ≤ t.size.nodes + 16 := by
  rw [expr] at init
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at init
  obtain ⟨v,loop,rfl⟩ := init
  obtain ⟨_,ps,ws,n,ty,line,bound⟩ :=
    scanWith (sizes := []) (t := v) (I := I) (want := none)
      (Q := fun _ : Unit => Entry true I .int e) (R := fun _ => v.ty = .int)
      num tag (fun a shape read eq => by
        obtain ⟨ty,_,_,_,tr,b⟩ := num a shape read
        exact ⟨(),_,_,_,eq.symm.trans ty,tr,b⟩) loop ag body
  exact ⟨ty,_,_,_,.block (Line.atTail (K := Entry true I .int) (e := e) line),
    by simp [node]; omega⟩

theorem numeric : NumericSite Numeric := by
  intro h s d I
  induction d with
  | zero => intro _ _ _ _ _ _ bad; contradiction
  | succ d ih =>
    intro ns env u i ag form init
    cases form with
    | atom b => exact basic ag b init
    | @block ns ss t p sp body =>
      exact number_block ih (fun _ bad => bad.elim) ag body init

def PairOf (copies : Bool) (s : Schema) (l r : SExpr) (o : String) : TraceEnd := fun ρ ps ws n =>
  ∃ xs us ys vs a b, Tree copies s 15 (rhsFirst 15 l r) o l ρ xs us a ∧
    Tree copies s 15 (!rhsFirst 15 l r) o r ρ ys vs b ∧ ps = xs ++ ys ∧
    ws = (if rhsFirst 15 l r then vs ++ us else us ++ vs) ∧ n = max a b + 1

abbrev Comparison := PairOf true

theorem Equal.pairOf {l r o ps ws n} (c : Equal s l r o ρ ps ws n) :
    PairOf false s l r o ρ ps ws n := by
  obtain ⟨_,_,_,_,_,_,x,y,rfl,rfl,rfl⟩ := c
  exact ⟨_,_,_,_,_,_,x.tree,y.tree,rfl,rfl,rfl⟩

/-- A source depth and a trace index need not agree inside an integer
initializer. The integer block consumes depth but keeps its enclosing tree. -/
def Tags (V : Site) (h : Header) (s : Schema) (d k : Nat) :=
  ∀ {ys env u v want sel}, Tracks h ys env → V ys u →
    expr s h.1.isSome d env false want u = some v → want = expect sel v.ty →
    ∃ o ps ws n, v.ty = .tag o ∧ Tree true s k sel o u env ps ws n ∧ n ≤ v.size.nodes + 16

def TagPath (h : Header) : Site := fun ns e =>
  ∃ p sp, e = .mk (.path p) sp ∧ ∀ x, p.segments = [x] →
    ns.lookup x.text = some .variant ∨ (ns.lookup x.text = none ∧ x.text ∉ formalNames h.2)

theorem path_tags {k} : Tags (TagPath h) h s (d+1) (k+1) := by
  intro ns ρ e t want sel a path run ctx
  obtain ⟨p,sp,rfl,allowed⟩ := path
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

theorem tag_block {N V : Site} {k want sel p sp}
    (number : Numbers N h s d (Tree true s k false)) (tag : Tags V h s d k)
    (a : Tracks h ns ρ) (body : Series N V V ns ss e)
    (run : expr s h.1.isSome (d+1) ρ false want (.mk (.block (.mk ss e p)) sp) = some t)
    (ctx : want = expect sel t.ty) :
    ∃ o ps ws n, t.ty = .tag o ∧ Tree true s (k+1) sel o (.mk (.block (.mk ss e p)) sp) ρ ps ws n ∧
      n ≤ t.size.nodes + 16 := by
  rw [expr] at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨v,loop,rfl⟩ := run
  obtain ⟨o,ps,ws,n,ty,chain,bound⟩ :=
    scanWith (sizes := []) (t := v) (I := Tree true s k false)
      (Q := fun o => Tree true s k sel o e) (R := fun o => v.ty = .tag o)
      number (fun ag inner read => tag (sel := false) ag inner read rfl)
      (fun ag inner read eq => by
        obtain ⟨_,_,_,_,ty,tr,b⟩ := tag (sel := sel) ag inner read (by rw [eq]; exact ctx)
        exact ⟨_,_,_,_,eq.symm.trans ty,tr,b⟩) loop a body
  exact ⟨o,_,_,_,ty,Or.inr ⟨_,_,_,_,_,_,_,rfl,chain,rfl,rfl,rfl⟩,by simp [node]; omega⟩

theorem Side.deriveWith {N} (number : NumericSite N) {want sel} (a : Tracks h ns ρ) (side : Side N h d ns e)
    (run : expr s h.1.isSome d ρ false want e = some t)
    (ctx : want = expect sel t.ty) :
    ∃ o ps ws n, t.ty = .tag o ∧ Tree true s d sel o e ρ ps ws n ∧ n ≤ t.size.nodes + 16 := by
  induction d generalizing ns ρ e t want sel with
  | zero => contradiction
  | succ d ih =>
    rcases side with path | ⟨ss,tail,p,sp,rfl,body⟩
    · exact path_tags a path run ctx
    exact tag_block number (fun ag inner read ctx => ih ag inner read ctx) a body run ctx

theorem Allowed.derive {want sel} (a : Tracks h ns ρ) (side : Allowed h d ns e)
    (run : expr s h.1.isSome d ρ false want e = some t)
    (ctx : want = expect sel t.ty) :
    ∃ o ps ws n, t.ty = .tag o ∧ Tree true s d sel o e ρ ps ws n ∧ n ≤ t.size.nodes + 16 :=
  side.deriveWith basic a run ctx

theorem equalityBy {V} (tags : Tags V h s 15 15) {l r : SExpr} {sp want} (a : Tracks h ns ρ)
    (left : V ns l) (right : V ns r)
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
    obtain ⟨o,_,_,_,li,x,boundX⟩ := tags (sel := false) a left hi rfl
    obtain ⟨w,_,_,_,rj,y,boundY⟩ := tags (sel := true) a right hj (by rw [same]; rfl)
    rw [li,rj] at same
    cases same
    exact ⟨_,_,_,_,⟨_,_,_,_,_,_,x,y,rfl,rfl,rfl⟩,by simp [node]; omega⟩
  · obtain ⟨j,hj,i,hi,_,rfl,_,ok,rfl⟩ := run
    have same := same_sort ok
    obtain ⟨w,_,_,_,rj,y,boundY⟩ := tags (sel := false) a right hj rfl
    obtain ⟨o,_,_,_,li,x,boundX⟩ := tags (sel := true) a left hi (by rw [same]; rfl)
    rw [li,rj] at same
    cases same
    exact ⟨_,_,_,_,⟨_,_,_,_,_,_,x,y,rfl,rfl,rfl⟩,by simp [node]; omega⟩

theorem equalityWith {N} (number : NumericSite N) {l r : SExpr} {sp want} (a : Tracks h ns ρ)
    (left : Side N h 15 ns l) (right : Side N h 15 ns r)
    (run : expr s h.1.isSome 16 ρ false want (.mk (.binary .eq l r) sp) = some t) :
    ∃ o ps ws n, Comparison s l r o ρ ps ws n ∧ n ≤ t.size.nodes + 16 :=
  equalityBy (V := Side N h 15) (fun ag side run ctx => side.deriveWith number ag run ctx)
    a left right run

theorem mixed_equality {l r : SExpr} {sp want} (a : Tracks h ns ρ)
    (left : Allowed h 15 ns l) (right : Allowed h 15 ns r)
    (run : expr s h.1.isSome 16 ρ false want (.mk (.binary .eq l r) sp) = some t) :
    ∃ o ps ws n, Comparison s l r o ρ ps ws n ∧ n ≤ t.size.nodes + 16 :=
  equalityWith basic a left right run

/-- Charge the longer child at each binding and equality, plus one
for each enclosing node. This bound alone says nothing about checker or translator fuel. -/
def Schedule (s : Schema) (h : Header) (ps ws : List Mark) :=
  ∃ ss l r sp p o n, h.2.body = .mk ss (.mk (.binary .eq l r) sp) p ∧
    Line true (Tree true s 16 false) (Comparison s l r o) (Sequential.locals h []) ss ps ws n ∧ n ≤ 272

theorem scheduleBy {N V W : Site} {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : g.files = [f]) (mem : h ∈ f.ast.items.flatMap headers)
    (num : Numbers N h src.layout 16 (Tree true src.layout 16 false))
    (init : Tags V h src.layout 16 16) (side : Tags W h src.layout 15 15)
    (shape : h.2.kind = .fn ∧ ∃ ss l r sp p, h.2.body = .mk ss (.mk (.binary .eq l r) sp) p ∧
      Series N V (fun ns _ => W ns l ∧ W ns r) [] ss (.mk (.binary .eq l r) sp)) :
    ∃ ps ws, Schedule src.layout h ps ws := by
  obtain ⟨kind,ss,l,r,sp,p,body,form⟩ := shape
  obtain ⟨t,run,_⟩ := body_inputs v hf h mem
  have bound := Sequential.budgets v hf h mem t run
  rw [body] at run
  change scanAt 16 src.layout h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
    (some (resultSort h.2)) [] ss (.mk (.binary .eq l r) sp) = some t at run
  rw [kind] at run
  have start : Tracks h [] (Sequential.locals h []) := fun _ => rfl
  obtain ⟨o,ps,ws,n,_,chain,small⟩ :=
    scanWith (I := Tree true src.layout 16 false) (Q := Comparison src.layout l r) (R := fun _ => True)
      num (fun a form read => init (sel := false) a form read rfl)
      (fun a sides last _ => by
        obtain ⟨_,_,_,_,ok,lim⟩ := equalityBy side a sides.1 sides.2 last
        exact ⟨_,_,_,_,trivial,ok,lim⟩) run start form
  exact ⟨ps,ws,ss,l,r,sp,p,o,n,body,chain,by omega⟩

theorem scheduleWith {N} (number : NumericSite N) {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : g.files = [f]) (mem : h ∈ f.ast.items.flatMap headers)
    (shape : SiteShape N h) : ∃ ps ws, Schedule src.layout h ps ws :=
  scheduleBy (V := Side N h 16) (W := Side N h 15) v hf mem number
    (fun a form run ctx => form.deriveWith number a run ctx)
    (fun a form run ctx => form.deriveWith number a run ctx) shape

theorem schedule {g : Graph} {m : String} {src : Source} {f : SourceFile}
    (v : Valid g m src) (hf : g.files = [f]) (mem : h ∈ f.ast.items.flatMap headers)
    (shape : Interleaved h) : ∃ ps ws, Schedule src.layout h ps ws :=
  scheduleWith basic v hf mem shape

theorem Schedule.perm {ps ws} (plan : Schedule s h ps ws) : ps.Perm ws := by
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := plan
  apply c.perm (fun v => v.perm)
  rintro _ _ _ _ ⟨_,_,_,_,_,_,l,r,rfl,rfl,_⟩
  have both := l.perm.append r.perm
  split
  · exact both.trans List.perm_append_comm
  · exact both

end Pipeline.Surface.Tr.Fragment.TypedChain.Branch
