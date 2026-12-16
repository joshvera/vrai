import Pipeline.Surface.Tr.Preservation.NestedLet

/-!
# Experimental #249, inputs to a variable sequence of lets

Keep the sizes returned by the independent file and block checks. In
particular the negative-literal operand rule needs an extra source descent.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface LocalTail

variable {s : Schema} {src : Source} {ss : List SStmt} {e : SExpr} {d : Nat}

theorem child_depth {x : Size} {xs : List Size} (mem : x ∈ xs) :
    x.depth < (node xs).depth := by
  let f := fun (h : Nat) (s : Size) => max h s.depth
  have mono (ys : List Size) (n : Nat) : n ≤ ys.foldl f n := by
    induction ys generalizing n with
    | nil => exact Nat.le_refl _
    | cons y ys ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih (f n y))
  have bound (ys : List Size) (n : Nat) (h : x ∈ ys) : x.depth ≤ ys.foldl f n := by
    induction ys generalizing n with
    | nil => contradiction
    | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | rest
      · exact Nat.le_trans (Nat.le_max_right _ _) (mono ys (f n x))
      · exact ih (f n y) rest
  change x.depth < 1 + xs.foldl f 0
  have := bound xs 0 mem
  omega

theorem sized_member {α : Type} {xs : List α} {ys : List Size} {f : α → Option Size}
    (run : xs.mapM f = some ys) : ∀ x ∈ xs, ∃ y, f x = some y ∧ y.depth < (node ys).depth := by
  suffices ∀ x ∈ xs, ∃ y, f x = some y ∧ y ∈ ys by
    intro x mem
    obtain ⟨y,hit,h⟩ := this x mem
    exact ⟨y,hit,child_depth h⟩
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq] at run
    obtain ⟨a,ha,bs,hb,rfl⟩ := run
    refine List.forall_mem_cons.mpr ⟨⟨_,ha,.head _⟩,?_⟩
    intro z mem
    obtain ⟨b,h,m⟩ := ih hb z mem
    exact ⟨b,h,.tail _ m⟩

def SmallBlock (s : Schema) (d : Nat) (ss : List SStmt) (tail : SExpr) (outer : Span) :=
  ∃ t, block s true (expr s true d) [("self",.state)] true (some .state)
    (.mk ss tail outer) = some t ∧ t.size.depth ≤ d

theorem step_depth {req : InputFile} (v : Valid (graphAt req ss e) req.key src) :
    src.layout.enums = [("E",["A","B"])] ∧
    ∃ t, block src.layout true (expr src.layout true 16) [("self",.state)] true (some .state)
      (.mk ss e ⟨112,233⟩) = some t ∧ t.size.depth + 3 ≤ 16 := by
  obtain ⟨run,_,_,depth⟩ := template v
  unfold Witness.withMethods read at run
  simp only [List.filterMap_cons,List.filterMap_nil,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,_,s,schemaOk,_,_,_,_,_,parts,rfl⟩ := run
  have eq := congrArg (Option.map Schema.enums) schemaOk
  refine ⟨(Option.some.inj (show some [("E",["A","B"])] = some s.enums from eq)).symm,?_⟩
  obtain ⟨_,impl,a⟩ := sized_member parts (.impl (implementation ss e)) (.tail _ (.tail _ (.head _)))
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at impl
  obtain ⟨_,_,_,methods,rfl⟩ := impl
  obtain ⟨_,step,b⟩ := sized_member methods (stepHeader ss e).2 (.tail _ (.head _))
  simp only [functionSize,stepHeader,Witness.step,Witness.receiver,Option.bind_eq_bind,Option.bind_eq_some_iff,
    pure,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,rfl,_,_,t,hit,_,_,rfl⟩ := step
  have inner := child_depth (x := t.size) (xs := [leaf,t.size,leaf]) (.tail _ (.head _))
  dsimp only at depth b
  exact ⟨t,hit,by omega⟩

theorem step_size {req : InputFile} (v : Valid (graphAt req ss e) req.key src) :
    src.layout.enums = [("E",["A","B"])] ∧
    SmallBlock src.layout 16 ss e ⟨112,233⟩ := by
  obtain ⟨enums,t,run,depth⟩ := step_depth v
  exact ⟨enums,t,run,by omega⟩

theorem choice_size (input : SmallBlock s 16 [] (withSiblings ss) ⟨112,233⟩) :
    SmallBlock s 14 ss useX ⟨116,181⟩ := by
  obtain ⟨t,run,depth⟩ := input
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨_,arms,rfl⟩ := run
  unfold withSiblings choice at arms
  rw [expr] at arms
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at arms
  obtain ⟨_,_,sizes,branches,rfl⟩ := arms
  obtain ⟨_,first,a⟩ := sized_member branches _ (.head _)
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at first
  obtain ⟨_,inner,_,_,rfl⟩ := first
  rw [expr] at inner
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at inner
  obtain ⟨v,hit,rfl⟩ := inner
  have b := child_depth (x := v.size) (.head [])
  change (node [v.size]).depth < (node sizes).depth at a
  change (node [node sizes]).depth ≤ 16 at depth
  have c := child_depth (x := node sizes) (.head [])
  exact ⟨v,hit,by omega⟩

theorem sum_input {l r : SExpr} {op sp env want t}
    (arith : op = _root_.Surface.BinaryOp.add ∨ op = .sub)
    (run : expr s true d env false want (.mk (.binary op l r) sp) = some t) :
    t.ty = .int ∧ ∃ j i k, expr s true j env false none l = some i ∧
      expr s true j env false (some i.ty) r = some k ∧ t.size = node [i.size,k.size] := by
  cases d with
  | zero => contradiction
  | succ d =>
    have ne : (op == _root_.Surface.BinaryOp.eq) = false := by rcases arith with rfl | rfl <;> rfl
    rw [expr] at run
    simp only [ne,Bool.false_and,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
      Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨i,hi,k,hk,_,rfl,_,ok,rfl⟩ := run
    refine ⟨?_,d,i,k,hi,hk,rfl⟩
    change binary op i.ty k.ty = some _ at ok
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok
    rcases arith with rfl | rfl <;> cases eq : i.ty <;> rw [eq] at ret <;> cases ret <;> rfl

theorem operand_depth {w flat n env want t} (tree : Operand e w flat n)
    (run : expr s true d env false want e = some t) : n ≤ t.size.depth := by
  induction tree generalizing d want t with
  | use | lit | negative =>
    cases d with
    | zero => contradiction
    | succ d =>
      try unfold LocalRef.name at run
      rw [expr] at run
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,_,rfl⟩ := run
      first | exact Nat.le_refl _ | decide
  | pair _ arith _ _ _ il ir | more _ arith _ _ _ il ir =>
    obtain ⟨_,_,i,k,l,r,sz⟩ := sum_input arith run
    have a := il l
    have b := ir r
    have u := child_depth (x := i.size) (.head [k.size])
    have v := child_depth (x := k.size) (.tail i.size (.head []))
    rw [sz]
    omega

abbrev BlockStep := SStmt → Env × List Size → Option (ForInStep (Env × List Size))

/-- Project the let case of the actual block loop. Only successful steps
are needed. In particular the initializer is checked before extending env. -/
def LetStep (s : Schema) (d : Nat) (f : BlockStep) :=
  ∀ x p pat stmt e env sizes out,
    f (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt) (env,sizes) = some out →
    one ⟨[x],p⟩ = some x.text ∧ ∃ t, expr s true d env false none e = some t ∧
      out = .yield ((x.text,t.ty)::env,node [leaf,t.size]::sizes)

theorem loop_input {outer} (input : SmallBlock s d (firstLet :: ss) useX outer) :
    ∃ (f : BlockStep) (sizes : List Size) (final : Env × List Size), LetStep s d f ∧
      forIn ss ([("x",SortTy.int),("self",.state)],sizes) f = some final ∧
      ∀ z ∈ final.2, z.depth < d := by
  obtain ⟨t,run,depth⟩ := input
  simp only [block,firstLet,List.forIn_cons,Option.mapM_none,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨final,⟨_,⟨_,name,_,rfl,a,init,_,_,rfl⟩,rest⟩,r,_,rfl⟩ := run
  have eq := (sum_input (Or.inl rfl) (l := firstSum) init).1
  cases name
  rw [eq] at rest
  refine ⟨_,_,final,?_,rest,?_⟩
  · intro x p pat stmt e env sizes out step
    simp only [one,Option.mapM_none,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq] at step
    obtain ⟨_,⟨_,short,rfl⟩,_,rfl,v,check,_,_,rfl⟩ := step
    refine ⟨?_,v,check,rfl⟩
    simp only [one,Option.bind_eq_bind,short,Option.bind_some,pure]
  · intro z mem
    exact Nat.lt_of_lt_of_le (child_depth (x := z) (.tail r.size mem)) depth

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
