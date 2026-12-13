import Pipeline.Surface.Tr.FragmentSeqTr

/-! # Experimental F0019 / #248, nested integer initializers -/

namespace Pipeline.Surface.Tr.Fragment.Nested
open _root_.Surface Mixed LocalTail Sequential

variable {s : Schema} {h : Header} {ns : List String} {ss : List SStmt} {e : SExpr}
  {w : Writes} {c a : Nat} {pred : Bool}

/-- The flag distinguishes the outer comparison from an integer block.
The last index counts one per plain binding and three per nested binding,
paying for descent through the statement, value and block. -/
inductive Tree : Bool → List String → List SStmt → SExpr → Writes → Nat → Prop where
  | test {ns x e w n} (mem : x ∈ ns) (cmp : Test x e w n) : Tree true ns [] e w 0
  | value {ns x e w flat n} (mem : x ∈ ns) (anchor : numeric x e = true)
      (tree : Operand e w flat n) : Tree false ns [] e w 0
  | step (b : Sequential.Binding) {pred ns x ss e u v flat n c}
      (mem : x ∈ ns) (anchor : numeric x b.value = true) (tree : Operand b.value u flat n)
      (rest : Tree pred (b.binder.text :: ns) ss e v c) :
      Tree pred ns (b.stmt :: ss) e (u.thenWrite v) (c+1)
  | inner (b : Sequential.Binding) {pred ns ss e u v i c st more tail block sp}
      (shape : b.value = .mk (.block (.mk (st :: more) tail block)) sp)
      (init : Tree false ns (st :: more) tail u i)
      (rest : Tree pred (b.binder.text :: ns) ss e v c) :
      Tree pred ns (b.stmt :: ss) e ((u.mark sp .number).thenWrite v) (i+c+3)

/-- Both branches start from the same outer names. Only the result
binder of the initializer extends the continuation's environment. -/
inductive Checked : Bool → List String → List SStmt → SExpr → Writes → Nat → Prop where
  | test {ns x e w n} (cmp : Test x e w n) (small : n ≤ 16) (hit : Known ns w) :
      Checked true ns [] e w 0
  | value {ns e w flat n} (tree : Operand e w flat n) (small : n ≤ 16) (hit : Known ns w) :
      Checked false ns [] e w 0
  | step (b : Sequential.Binding) {pred ns ss e u v flat n c}
      (tree : Operand b.value u flat n) (small : n ≤ 16) (hit : Known ns u)
      (rest : Checked pred (b.binder.text :: ns) ss e v c) :
      Checked pred ns (b.stmt :: ss) e (u.thenWrite v) (c+1)
  | inner (b : Sequential.Binding) {pred ns ss e u v i c st more tail block sp}
      (shape : b.value = .mk (.block (.mk (st :: more) tail block)) sp)
      (init : Checked false ns (st :: more) tail u i)
      (rest : Checked pred (b.binder.text :: ns) ss e v c) :
      Checked pred ns (b.stmt :: ss) e ((u.mark sp .number).thenWrite v) (i+c+3)

theorem result (tree : Tree pred ns ss e w c) {m action env sizes want t}
    (run : scanAt 16 s m env action want sizes ss e = some t) (flag : pred = true) :
    t.ty = .bool := by
  induction tree generalizing env sizes with
  | value => contradiction
  | test _ cmp =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    cases cmp with
    | compare _ cmp =>
      obtain ⟨i,_,_,_,_,_,ok⟩ := LocalTail.split last
      obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
      rcases cmp with rfl | ⟨rfl,_⟩ <;> cases il : i.ty <;> rw [il] at ret <;>
        first | contradiction | exact (Option.some.inj ret).symm
  | step b _ _ _ _ ih | inner b _ _ _ _ ih =>
    obtain ⟨_,_,rest⟩ := scanAt_step b run
    exact ih rest flag

theorem inner_input_at {m d env want st more tail block sp i}
    (run : expr s m d env false want (.mk (.block (.mk (st :: more) tail block)) sp) = some i) :
    ∃ j t, d = j+1 ∧ scanAt j s m env false want [] (st :: more) tail = some t ∧
      i.ty = t.ty ∧ i.size.nodes = 1 + t.size.nodes := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expr] at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨t,body,rfl⟩ := run
    exact ⟨d,t,rfl,body,rfl,by simp [node]⟩

theorem inner_input {m d env st more tail block sp i}
    (run : expr s m d env false none (.mk (.block (.mk (st :: more) tail block)) sp) = some i) :
    ∃ j t, d = j+1 ∧ scanAt j s m env false none [] (st :: more) tail = some t ∧
      i.ty = t.ty ∧ i.size.nodes = 1 + t.size.nodes := by
  exact inner_input_at run

/-- The source node sum pays for both the nested body and the rest
of the current block. No per-scope size or depth budget is assumed. -/
theorem Tree.derive (tree : Tree pred ns ss e w c) {m d action sizes want t}
    (run : scanAt d s m (Sequential.locals h ns) action want sizes ss e = some t)
    (depth : d ≤ 16) (outer : pred = true → d = 16) (mode : pred = false → action = false) :
    Checked pred ns ss e w c ∧ (pred = false → t.ty = .int) ∧
      c + (sizes.map (·.nodes)).sum ≤ t.size.nodes := by
  induction tree generalizing d action sizes want t with
  | test mem cmp =>
    obtain rfl := outer rfl
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    obtain ⟨small,_,hit⟩ := test_input cmp mem last
    exact ⟨.test cmp small hit,by simp,by simp [node]; omega⟩
  | value mem anchor tree =>
    obtain rfl := mode rfl
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨_,last,rfl⟩ := run
    obtain ⟨small,ty,hit⟩ := operand_input tree mem last
    exact ⟨.value tree (by omega) (hit (ty anchor)).1,fun _ => ty anchor,by simp [node]; omega⟩
  | step b mem anchor tree _ ih =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    obtain ⟨small,ty,hit⟩ := operand_input tree mem init
    rw [ty anchor] at rest
    obtain ⟨ok,out,bound⟩ := ih rest depth outer mode
    refine ⟨.step b tree (by omega) (hit (ty anchor)).1 ok,out,?_⟩
    simp only [node,List.map_cons,List.sum_cons] at bound
    omega
  | inner b shape _ _ ii ir =>
    obtain ⟨_,init,rest⟩ := scanAt_step b run
    rw [shape] at init
    obtain ⟨j,_,rfl,body,ty,sz⟩ := inner_input init
    obtain ⟨inside,num,used⟩ := ii body (by omega) (by simp) (by simp)
    rw [ty,num rfl] at rest
    obtain ⟨ok,out,bound⟩ := ir rest depth outer mode
    refine ⟨.inner b shape inside ok,out,?_⟩
    simp only [node,List.map_cons,List.sum_cons] at bound
    simp only [List.map_nil,List.sum_nil,Nat.add_zero] at used
    have unit : leaf.nodes = 1 := rfl
    omega

theorem inputs (f : Sequential.Form) {ps qs xs}
    (init : GroupedOperand f.first.value ps qs xs a)
    (tree : Tree true [f.first.binder.text] f.rest f.test w c)
    (shape : h.2.body = f.body) (input : BodyInput s h)
    (placed : Syntax.Placed h.2) (sig : Signature s h) :
    Input s h f.first.value ∧ a ≤ 16 ∧ ∀ label, s.fields = [(label,.int)] →
      Checked true [f.first.binder.text] f.rest f.test w c ∧ (Budget s h → c ≤ 256) := by
  obtain ⟨t,run,ty⟩ := input
  have lim := fun lim : Budget s h => lim t run
  rw [shape] at run
  obtain ⟨i,first,rest⟩ := scanAt_step (d := 16) (s := s) (m := h.1.isSome)
    (env := Sequential.locals h []) (action := h.2.kind == .action)
    (want := some (resultSort h.2)) (sizes := []) (ss := f.rest) (e := f.test) (t := t) f.first run
  have bool := result tree rest rfl
  refine ⟨⟨placed,sig,?_,16,_,_,_,first⟩,grouped_bound (s := s) (h := h) init first,?_⟩
  · simp only [bool,resultSort] at ty
    cases k : h.2.kind <;> simp [k] at ty ⊢ <;> contradiction
  · intro label fields
    rw [init_int init fields first] at rest
    obtain ⟨ok,_,le⟩ := tree.derive (h := h) rest (by decide) (by simp) (by simp)
    exact ⟨ok,fun b => by have := lim b; omega⟩

end Pipeline.Surface.Tr.Fragment.Nested
