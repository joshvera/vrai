import Pipeline.Surface.Tr.FragmentNestedTr

/-! # Experimental F0019 / #248, entering blocks before the first integer binding -/

namespace Pipeline.Surface.Tr.Fragment.First
open _root_.Surface Mixed LocalTail Sequential

/-- The first initializer in a fresh block can see the incoming state
parameter. Each continuation starts with just its own result name.
The last index charges for descent and for each continuation. -/
inductive Tree : SExpr → Writes → Nat → Prop where
  | base {e ps qs xs n} (tree : GroupedOperand e ps qs xs n) : Tree e ⟨ps,xs⟩ 0
  | block (b : Sequential.Binding) {ss e u v i c} (body sp : Span)
      (init : Tree b.value u i)
      (rest : Nested.Tree false [b.binder.text] ss e v c) :
      Tree (.mk (.block (.mk (b.stmt :: ss) e body)) sp) ((u.thenWrite v).mark sp .number) (i+c+3)

/-- Independent leaf typing and local membership for every continuation. -/
inductive Typed (s : Schema) (h : Header) : SExpr → Writes → Nat → Prop where
  | base {e ps qs xs n} (tree : GroupedOperand e ps qs xs n) (small : n ≤ 16)
      (input : Input s h e) : Typed s h e ⟨ps,xs⟩ 0
  | block (b : Sequential.Binding) {ss e u v i c} (body sp : Span)
      (init : Typed s h b.value u i)
      (rest : Nested.Checked false [b.binder.text] ss e v c) :
      Typed s h (.mk (.block (.mk (b.stmt :: ss) e body)) sp)
        ((u.thenWrite v).mark sp .number) (i+c+3)

variable {s : Schema} {h : Header} {e : SExpr} {u v : Writes} {i c : Nat} {p : Span}

theorem Tree.derive (tree : Tree e u i) {d t label}
    (placed : Syntax.Placed h.2) (sig : Signature s h) (kind : h.2.kind = .fn)
    (fields : s.fields = [(label,.int)]) (depth : d ≤ 16)
    (run : infer s h d false none e = some t) :
    Typed s h e u i ∧ t.ty = .int ∧ i ≤ t.size.nodes := by
  induction tree generalizing d t with
  | base tree =>
    exact ⟨.base tree (Nat.le_trans (grouped_bound tree run) depth)
      ⟨placed,sig,kind,d,false,none,t,run⟩, init_int tree fields run, Nat.zero_le _⟩
  | block b body sp _ rest ih =>
    obtain ⟨j,_,rfl,scan,ty,sz⟩ := Nested.inner_input run
    obtain ⟨_,first,tail⟩ := scanAt_step b scan
    obtain ⟨init,num,cost⟩ := ih (by omega) first
    rw [num] at tail
    obtain ⟨ok,out,bound⟩ := rest.derive (h := h) tail (by omega) (by simp) (by simp)
    refine ⟨.block b body sp init ok,ty.trans (out rfl),?_⟩
    simp only [node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at bound
    have unit : leaf.nodes = 1 := rfl
    omega

theorem Tree.ranges (tree : Tree e u i) (loc : Syntax.Located p e) : Fits e.sp u := by
  induction tree generalizing p with
  | base tree =>
    refine ⟨(grouped_positions tree loc).1,?_⟩
    rename_i e _ _ _ _
    cases e
    exact grouped_locals tree loc.tight
  | block b body sp _ rest ih =>
    obtain ⟨_,_,sub,lt,inside⟩ := loc.suffix
    obtain ⟨l,_,r,sep,tail⟩ := binding_at (b := b) inside
    exact Nested.enclose ((ih l).concat (rest.ranges tail) (within l) r sep) sub lt

variable (f : Sequential.Form)

theorem inputs (tree : Tree f.first.value u i)
    (more : Nested.Tree true [f.first.binder.text] f.rest f.test v c)
    (shape : h.2.body = f.body) (input : BodyInput s h)
    (placed : Syntax.Placed h.2) (sig : Signature s h) :
    h.2.kind = .fn ∧ ∀ label, s.fields = [(label,.int)] →
      Typed s h f.first.value u i ∧ Nested.Checked true [f.first.binder.text] f.rest f.test v c ∧
      (Budget s h → i + c ≤ 256) := by
  obtain ⟨t,run,ty⟩ := input
  have lim := fun lim : Budget s h => lim t run
  rw [shape] at run
  obtain ⟨_,first,rest⟩ := scanAt_step (d := 16) (s := s) (m := h.1.isSome)
    (env := Sequential.locals h []) (action := h.2.kind == .action)
    (want := some (resultSort h.2)) (sizes := []) (ss := f.rest) (e := f.test) (t := t) f.first run
  have kind : h.2.kind = .fn := by
    simp only [Nested.result more rest rfl,resultSort] at ty
    cases k : h.2.kind <;> simp [k] at ty ⊢ <;> contradiction
  refine ⟨kind,fun _ fields => ?_⟩
  obtain ⟨init,num,cost⟩ := tree.derive placed sig kind fields (d := 16) (by decide) first
  rw [num] at rest
  obtain ⟨ok,_,bound⟩ := more.derive (h := h) rest (by decide) (by simp) (by simp)
  refine ⟨init,ok,fun b => ?_⟩
  have := lim b
  simp only [node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at bound
  omega

theorem ranges (tree : Tree f.first.value u i)
    (more : Nested.Tree true [f.first.binder.text] f.rest f.test v c)
    (shape : h.2.body = f.body) (placed : Syntax.Placed h.2) :
    Range h.2.span (v.types ++ u.types) ∧ LocalRange h.2.span (v.names ++ u.names) := by
  obtain ⟨loc,_,sub,sep,tail⟩ := f.locations shape placed
  exact (tree.ranges loc).concat (more.ranges tail) (within loc) sub sep

end Pipeline.Surface.Tr.Fragment.First
