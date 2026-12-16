import Pipeline.Surface.Tr.FragmentTypedChain

/-! # Experimental F0019 / #248, recursive typed variant returns -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Scoped
open _root_.Surface Variant
open Sequential (scanAt)

/-- Lists use the same source scan at every level. Only entering
a block costs one level of independent expression depth. -/
def Form (h : Header) : Nat → List String → SExpr → Prop
  | 0 => fun _ _ => False
  | d+1 => fun ns e => PathEnd h ns e ∨ ∃ ss t p sp,
      e = .mk (.block (.mk ss t p)) sp ∧ Prefix h (Form h d) ns ss t

def Shape (h : Header) :=
  h.2.kind = .fn ∧ ∃ ss l r sp p, h.2.body = .mk ss (.mk (.binary .eq l r) sp) p ∧
    Prefix h (fun ns _ => Form h 15 ns l ∧ Form h 15 ns r) [] ss (.mk (.binary .eq l r) sp)

/-- Pure source evidence. A block keeps its own mark first, with its
terminal chain checked in the environment at the end of that prefix. -/
def Tree (s : Schema) (o : String) (sel : Bool) : Nat → SExpr → End
  | 0 => fun _ _ _ _ => False
  | d+1 => fun e ρ ps n => Return s sel e o ρ ps n ∨
      ∃ ss t p sp qs m, e = .mk (.block (.mk ss t p)) sp ∧
        Chain s (Tree s o sel d t) ρ ss qs m ∧ ps = .root o sp :: qs ∧ n = m+1

def Pair (d : Nat) (s : Schema) (l r : SExpr) (o : String) : End := fun ρ ps n =>
  ∃ xs ys a b, Tree s o (rhsFirst 15 l r) d l ρ xs a ∧
    Tree s o (!rhsFirst 15 l r) d r ρ ys b ∧ ps = xs ++ ys ∧ n = max a b + 1

abbrev Equal := Pair 15

variable {s : Schema} {h : Header} {ρ : Env} {ns : List String}
  {t : Typed} {e : SExpr} {d : Nat}

theorem Form.derive {want sel} (a : Matches h ns ρ) (side : Form h d ns e)
    (run : expr s h.1.isSome d ρ false want e = some t)
    (ctx : want = expect sel t.ty) :
    ∃ o ps n, t.ty = .tag o ∧ Tree s o sel d e ρ ps n ∧ n ≤ t.size.nodes + 16 := by
  induction d generalizing ns ρ e t with
  | zero => contradiction
  | succ d ih =>
    rw [Form] at side
    rcases side with path | ⟨ss,tail,p,sp,rfl,body⟩
    · obtain ⟨_,_,ty,atom⟩ := a.atom path run ctx
      exact ⟨_,_,_,ty,Or.inl ⟨_,atom,rfl,rfl⟩,by omega⟩
    rw [expr] at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨v,scan,rfl⟩ := run
    have endpt : ∀ {ys env u}, Matches h ys env → Form h d ys tail →
        expr s h.1.isSome d env false want tail = some u → u.ty = v.ty →
        ∃ o ps n, v.ty = .tag o ∧ Tree s o sel d tail env ps n ∧ n ≤ u.size.nodes + 16 := by
      intro ys env u ag inner read eq
      obtain ⟨o,_,_,ty,tr,b⟩ := ih ag inner read (by rw [eq]; exact ctx)
      exact ⟨o,_,_,eq.symm.trans ty,tr,b⟩
    obtain ⟨o,ps,n,ty,chain,bound⟩ :=
      derivePrefix (sizes := []) (t := v) endpt scan a body
    exact ⟨o,_,_,ty,Or.inr ⟨_,_,_,_,_,_,rfl,chain,rfl,rfl⟩,by simp [node]; omega⟩

theorem equality {l r : SExpr} {sp want} (a : Matches h ns ρ)
    (left : Form h 15 ns l) (right : Form h 15 ns r)
    (run : expr s h.1.isSome 16 ρ false want (.mk (.binary .eq l r) sp) = some t) :
    ∃ o ps n, Equal s l r o ρ ps n ∧ n ≤ t.size.nodes + 16 := by
  rw [expr] at run
  dsimp only at run
  simp only [show (_root_.Surface.BinaryOp.eq == .eq) = true from rfl,Bool.true_and] at run
  unfold Equal Pair rhsFirst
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

end Pipeline.Surface.Tr.Fragment.TypedChain.Scoped
