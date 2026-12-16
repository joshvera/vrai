import Pipeline.Surface.Tr.FragmentSeq

/-! # Experimental F0019, induction on the independent source statement loop -/

namespace Pipeline.Surface.Tr.Fragment.Sequential
open _root_.Surface

/-- Invert one successful scan directly into the consumer's motive. The
consumer supplies the syntax case split, so no second list of steps needs
to be constructed or aligned. A guard keeps the lexical environment and
a let infers its initializer before extending it. Both charge the actual
accumulator. The action flag and inherited expectation reach the tail. -/
theorem scan_induction {s : Schema} {method action : Bool} {d : Nat} {want : Option SortTy}
    {e : SExpr} {ρ : Env} {zs : List Size} {ss : List SStmt} {t : Typed}
    (P : Env → List Size → List SStmt → Prop)
    (run : scanAt d s method ρ action want zs ss e = some t)
    (done : ∀ env sizes v, expr s method d env action want e = some v →
      t = ⟨v.ty,node (v.size :: sizes)⟩ → P env sizes [])
    (cons : ∀ env sizes st rest,
      (∀ b : Binding, st = b.stmt → ∃ i,
        one ⟨[b.binder],b.lhs⟩ = some b.binder.text ∧
        expr s method d env false none b.value = some i ∧
        P ((b.binder.text,i.ty) :: env) (node [leaf,i.size] :: sizes) rest) →
      (∀ cond sp, st = .require cond sp → action = true ∧ ∃ i,
        expr s method d env false (some .bool) cond = some i ∧ i.ty = .bool ∧
        P env (node [i.size] :: sizes) rest) →
      P env sizes (st :: rest)) : P ρ zs ss := by
  induction ss generalizing ρ zs with
  | nil =>
    simp only [scanAt,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq] at run
    obtain ⟨v,last,rfl⟩ := run
    exact done _ _ v last rfl
  | cons st rest ih =>
    apply cons
    · rintro b rfl
      simp only [scanAt,Binding.stmt,List.forIn_cons,Option.mapM_none,pure,
        Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at run
      obtain ⟨_,⟨_,⟨_,name,i,init,_,_,rfl⟩,after⟩,_,last,rfl⟩ := run
      have eq := name
      simp only [one,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at eq
      obtain ⟨_,_,rfl⟩ := eq
      refine ⟨i,name,init,ih ?_⟩
      simp only [scanAt,pure,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq]
      exact ⟨_,after,_,last,rfl⟩
    · rintro cond sp rfl
      simp only [scanAt,List.forIn_cons,pure,Option.bind_eq_bind,
        Option.bind_eq_some_iff,Option.some.injEq] at run
      obtain ⟨_,⟨_,⟨_,act,i,input,_,ok,rfl⟩,tail⟩,_,last,rfl⟩ := run
      simp [guard] at act ok
      have yes : i.ty = .bool := by
        cases z : i.ty <;> rw [z] at ok <;> first | rfl | contradiction
      refine ⟨act,_,input,yes,ih ?_⟩
      simp only [scanAt,pure,Option.bind_eq_bind,
        Option.bind_eq_some_iff,Option.some.injEq]
      exact ⟨_,tail,_,last,rfl⟩

end Pipeline.Surface.Tr.Fragment.Sequential
