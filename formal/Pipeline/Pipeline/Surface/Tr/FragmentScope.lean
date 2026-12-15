import Pipeline.Surface.Tr.FragmentDirectTr

/-! # Experimental F0019 / #248, integer locals and state projections in one scope -/

namespace Pipeline.Surface.Tr.Fragment.Scope
open _root_.Surface Mixed LocalTail Sequential

/-- The syntax instance imposes no restriction on the names at a leaf.
The resolved instance records the origin of each name, including whether
a named state parameter is still accessible at a projection. -/
structure Rule where
  localName : String → Prop
  projection : FieldCopy.Base → SExpr → Prop

def syntaxRule : Rule := ⟨fun _ => True,fun _ _ => True⟩

def resolved (s : Schema) (h : Header) (ns : List String) : Rule :=
  ⟨(· ∈ ns),fun ref e => Input s h e ∧ ∀ p ∈ ref.paths, p.2 ∉ ns⟩

inductive Number (rule : Rule) : SExpr → Writes → Writes → Nat → Prop where
  | use (r : LocalRef) (hit : rule.localName r.use.text) :
      Number rule r.name ⟨[(r.ref,.number)],r.names⟩ ⟨[],[]⟩ 1
  | lit (v : Int) (sp : Span) :
      Number rule (.mk (.int v) sp) ⟨[(sp,.number)],[]⟩ ⟨[],[]⟩ 1
  | negative (v : Int) (p sp : Span) :
      Number rule (.mk (.unary .neg (.mk (.int v) p)) sp) ⟨[(sp,.number),(p,.number)],[]⟩ ⟨[],[]⟩ 1
  | field (ref : FieldCopy.Base) (base f sp)
      (hit : rule.projection ref (.mk (.field (.mk ref.kind base) f) sp)) :
      Number rule (.mk (.field (.mk ref.kind base) f) sp)
        ⟨[(sp,.number),(base,.state)],ref.paths⟩ ⟨[],[]⟩ 2
  | pair {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (single : leftChain op l = false)
      (left : Number rule l u lf a) (right : Number rule r v rf b) :
      Number rule (.mk (.binary op l r) sp) ((visits l r u v).mark sp .number)
        (first op l r u v) (max a b + 1)
  | more {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (arith : op = .add ∨ op = .sub) (same : leftChain op l = true)
      (left : Number rule l u lf a) (right : Number rule r v rf b) :
      Number rule (.mk (.binary op l r) sp) ((lf.thenWrite v).mark sp .number)
        (lf.thenWrite v) (max a b + 1)

/-- Only bare copies and equality between two bare paths need a
syntactic integer anchor. A bare path alone could denote a constructor. -/
def Anchor (ns : List String) : SExpr → Prop
  | .mk (.path ⟨[x],_⟩) _ => x.text ∈ ns
  | _ => True

inductive Test (ns : List String) (rule : Rule) : SExpr → Writes → Nat → Prop where
  | compare {l r u v lf rf a b} {op : _root_.Surface.BinaryOp} (sp : Span)
      (cmp : op = .lt ∨ op = .eq ∧ (Anchor ns l ∨ Anchor ns r))
      (left : Number rule l u lf a) (right : Number rule r v rf b) :
      Test ns rule (.mk (.binary op l r) sp) ((visits l r u v).mark sp .flag) (max a b + 1)

inductive Tree : List String → List SStmt → SExpr → Writes → Prop where
  | done {ns e w n} (test : Test ns syntaxRule e w n) : Tree ns [] e w
  | step (b : Sequential.Binding) {ns ss e u v flat n}
      (anchor : Anchor ns b.value) (tree : Number syntaxRule b.value u flat n)
      (rest : Tree (b.binder.text :: ns) ss e v) : Tree ns (b.stmt :: ss) e (u.thenWrite v)

inductive Checked (s : Schema) (h : Header) : List String → List SStmt → SExpr → Writes → Prop where
  | done {ns e w n} (test : Test ns (resolved s h ns) e w n) (small : n ≤ 16) :
      Checked s h ns [] e w
  | step (b : Sequential.Binding) {ns ss e u v flat n}
      (tree : Number (resolved s h ns) b.value u flat n) (small : n ≤ 16)
      (rest : Checked s h (b.binder.text :: ns) ss e v) :
      Checked s h ns (b.stmt :: ss) e (u.thenWrite v)

variable {l r e : SExpr} {w u v lf rf : Writes} {n a b i : Nat} {s : Schema} {h : Header}
  {ns : List String} {ss : List SStmt} {ps qs : TypeWrites} {xs : LocalWrites} {p : Span} {rule : Rule} {outer : Span}

/-- Strip one earlier integer binding at a time. A shadowed name
would give an integer where independent typing requires state. -/
theorem state_base {d p t} {ref : FieldCopy.Base}
    (run : expr s h.1.isSome d (Sequential.locals h ns) false (some .state) (.mk ref.kind p) = some t)
    (ty : t.ty = .state) :
    infer s h d false (some .state) (.mk ref.kind p) = some t ∧
      ∀ z ∈ ref.paths, z.2 ∉ ns := by
  cases d with
  | zero => contradiction
  | succ d =>
    induction ns with
    | nil => exact ⟨run,by simp⟩
    | cons x ns ih =>
      change expr s _ _ ((x,.int) :: Sequential.locals h ns) _ _ _ = _ at run
      cases ref with
      | receiver =>
        by_cases eq : "self" = x
        · simp [expr,FieldCopy.Base.kind,eq,pure] at run
          subst t; contradiction
        · apply And.intro _ (by simp [FieldCopy.Base.paths])
          apply And.left ∘ ih
          simpa only [expr,FieldCopy.Base.kind,List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using run
      | named use path =>
        by_cases eq : use.text = x
        · simp [expr,FieldCopy.Base.kind,resolveValue,eq,pure] at run
          subst t; contradiction
        · obtain ⟨base,free⟩ := ih (by
            simpa only [expr,FieldCopy.Base.kind,resolveValue,List.lookup_cons,
              beq_eq_false_iff_ne.mpr eq] using run)
          exact ⟨base,List.forall_mem_singleton.mpr
            (fun m => (List.mem_cons.mp m).elim eq (free _ (.head _)))⟩

theorem Number.derive (tree : Number syntaxRule e w lf n) {d want t label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)])
    (run : expr s h.1.isSome d (Sequential.locals h ns) false want e = some t) :
    n ≤ d ∧ (Anchor ns e → t.ty = .int) ∧ (t.ty = .int → Number (resolved s h ns) e w lf n) := by
  induction tree generalizing d want t with
  | use p =>
    cases d with
    | zero => contradiction
    | succ d =>
      unfold LocalRef.name at run
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,hit,rfl⟩ := run
      have iff := path_iff (h := h) (ns := ns) p hit
      exact ⟨by omega,iff.mpr,fun ty => .use p (iff.mp ty)⟩
  | lit | negative =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,_,rfl⟩ := run
      refine ⟨by omega,fun _ => rfl,fun _ => ?_⟩
      first | exact .lit _ _ | exact .negative _ _ _
  | field ref p f sp =>
    obtain ⟨d,rfl⟩ : ∃ j, d = j+2 := by
      match d with
      | 0 | 1 => simp [expr] at run
      | j+2 => exact ⟨j,rfl⟩
    have num := init_int (.plain (.field ref p f sp)) fields run
    rw [expr] at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨i,base,_,ok,sort,lookup,rfl⟩ := run
    have state : i.ty = .state := by
      cases ht : i.ty <;> rw [ht] at ok <;> first | rfl | contradiction
    obtain ⟨original,free⟩ := state_base (ref := ref) base state
    refine ⟨by omega,fun _ => num,fun _ => .field ref p f sp
      ⟨⟨placed,sig,kind,d+2,false,want,⟨sort,node [i.size]⟩,?_⟩,free⟩⟩
    unfold infer
    rw [expr]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq]
    exact ⟨i,original,_,ok,sort,lookup,rfl⟩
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

theorem Tree.resultAt {level : Nat} (more : Tree ns ss e w) {m env action want sizes t}
    (run : scanAt (level+1) s m env action want sizes ss e = some t) :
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

/-- Nested guards consume a level before the statement scan. The same
induction checks predicate bodies at the full independent depth. -/
theorem Tree.deriveAt {level : Nat} (lim : level+1 ≤ 16) (more : Tree ns ss e w) {action want sizes t label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)])
    (run : scanAt (level+1) s h.1.isSome (Sequential.locals h ns) action want sizes ss e = some t) :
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
    exact .step b (build (ty anchor)) (by omega) (ih rest)

theorem Tree.derive (more : Tree ns ss e w) {action want sizes t label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)])
    (run : scanAt 16 s h.1.isSome (Sequential.locals h ns) action want sizes ss e = some t) :
    Checked s h ns ss e w :=
  more.deriveAt (level := 15) (by decide) placed sig kind fields run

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
  obtain ⟨bool,bound⟩ := more.resultAt (level := 15) rest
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

theorem Number.ranges (tree : Number rule e w lf n) (loc : Syntax.Located outer e) :
    Fits e.sp w ∧ Fits e.sp lf := by
  have empty : ∀ p, Fits p ⟨[],[]⟩ := fun _ => ⟨⟨by simp,by simp [Distinct]⟩,by simp [LocalRange]⟩
  induction tree with
  | use p =>
    exact ⟨⟨⟨List.forall_mem_singleton.mpr loc.tight.span,List.pairwise_singleton _ _⟩,
      List.forall_mem_singleton.mpr loc.tight.pathSpan,List.pairwise_singleton _ _⟩,empty _⟩
  | lit v sp =>
    exact ⟨⟨(operand_positions (.lit v sp) loc).1,by simp [LocalRange]⟩,empty _⟩
  | negative v p sp =>
    exact ⟨⟨(operand_positions (.negative v p sp) loc).1,by simp [LocalRange]⟩,empty _⟩
  | field ref p f sp =>
    have leaf := ArithOperand.field ref p f sp
    exact ⟨⟨(operand_positions leaf loc).1,operand_locals leaf loc.tight⟩,empty _⟩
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

theorem Tree.rangesAt {level : Nat} (more : Tree ns ss e w) (loc : Syntax.SuffixAt level p ss e) : Fits p w := by
  induction more generalizing p with
  | done test => exact widen (test.ranges loc.nil) (within loc.nil)
  | step b _ tree _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    exact (tree.ranges l).1.concat (ih r) (within l) sub sep

theorem Tree.ranges (more : Tree ns ss e w) (loc : Syntax.Suffix p ss e) : Fits p w :=
  more.rangesAt loc

theorem ranges (tree : BlockMath.Tree f.first.value ps qs xs i)
    (more : Tree [f.first.binder.text] f.rest f.test v)
    (shape : h.2.body = f.body) (placed : Syntax.Placed h.2) :
    Range h.2.span (v.types ++ ps) ∧ LocalRange h.2.span (v.names ++ xs) := by
  obtain ⟨loc,_,sub,sep,tail⟩ := f.locations shape placed
  have fit : Fits f.first.value.sp ⟨ps,xs⟩ := ⟨(tree.ranges loc).1,(tree.ranges loc).2.2⟩
  exact fit.concat (more.ranges tail) (within loc) sub sep


end Pipeline.Surface.Tr.Fragment.Scope
