import Pipeline.Surface.Tr.Preservation.LocalScope

/-!
# Experimental #249, local arithmetic in strict initializers

Recover the written expression tree from the two visit orders of #248.
Flattening changes the list of type writes. Every path must still have
its own final resolution, including repeated uses of a shadowed name.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface LocalTail

variable {s : Schema} {method : Bool} {env : Env} {want : Option SortTy} {t : Typed}
  {sc : Scope} {e l r : SExpr} {w flat u v : Writes} {n d k depth : Nat}

theorem visit_names (l r : SExpr) (u v : Writes) (p : Span × String) :
    p ∈ (visits l r u v).names ↔ p ∈ u.names ∨ p ∈ v.names := by
  unfold visits
  split <;> simp [Writes.thenWrite,or_comm]

theorem flat_names {op} (tree : Operand e w flat n) (chain : leftChain op e = true)
    (p : Span × String) : p ∈ flat.names ↔ p ∈ w.names := by
  cases tree with
  | use | lit | negative => contradiction
  | more => rfl
  | pair =>
    unfold LocalTail.first
    split
    · simp [Writes.mark,visit_names,Writes.thenWrite,or_comm]
    · rfl

/-- A typed bare integer path must have come from lexical lookup.
Constructor resolution can produce only tags. -/
theorem integer_path (a : LocalRef)
    (run : expr s method depth env false want a.name = some t) (ty : t.ty = .int) :
    env.lookup a.use.text = some .int := by
  cases depth with
  | zero => contradiction
  | succ d =>
    unfold LocalRef.name at run
    rw [expr] at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨_,hit,rfl⟩ := run
    simp only [resolveValue] at hit
    split at hit
    · rename_i val found
      cases hit
      exact found.trans (congrArg some ty)
    · unfold constructor at hit
      simp only [List.map_cons,List.map_nil] at hit
      split at hit <;> try split at hit <;> try solve | cases hit; contradiction
      all_goals
        obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
        try split at rest
        all_goals cases rest <;> contradiction

theorem arithmetic_children {op sp}
    (arith : op = _root_.Surface.BinaryOp.add ∨ op = .sub)
    (run : expr s method depth env false want (.mk (.binary op l r) sp) = some t) :
    ∃ d i j, expr s method d env false none l = some i ∧ i.ty = .int ∧
      expr s method d env false (some i.ty) r = some j ∧ j.ty = .int := by
  cases depth with
  | zero => contradiction
  | succ d =>
    have ne : (op == _root_.Surface.BinaryOp.eq) = false := by rcases arith with rfl | rfl <;> rfl
    rw [expr] at run
    simp only [ne,Bool.false_and,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
      Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨i,hi,j,hj,_,rfl,_,ok,rfl⟩ := run
    change binary op i.ty j.ty = some _ at ok
    obtain ⟨_,same,result⟩ := Option.bind_eq_some_iff.mp ok
    have lhs : i.ty = .int := by
      rcases arith with rfl | rfl <;> cases a : i.ty <;> rw [a] at result <;>
        first | rfl | contradiction
    refine ⟨d,i,j,hi,lhs,hj,?_⟩
    rw [lhs] at same
    cases a : j.ty <;> rw [a] at same <;> first | rfl | contradiction

/-- The checker counts a negated literal as one leaf. Its source
evaluation reads the literal as well, so allow one more descent. -/
theorem operand_number (tree : Operand e w flat n)
    (loc : Syntax.Located ⟨89,233⟩ e)
    (run : expr s method depth env false want e = some t) (ty : t.ty = .int)
    (scope : ∀ x, env.lookup x = some .int → sc.lookup x = some .int)
    (source : n < d) (target : 3*n ≤ k) :
    (∀ p ∈ w.names, sc.lookup p.2 = some .int) ∧
    ∀ {id cx Δ}, Visible sc cx Δ → NumericSites cx → Mixed.Names cx w.names →
      ∃ term, Number id cx "n" Δ d k e term := by
  induction tree generalizing depth want t d k with
  | use a =>
    have bound := scope _ (integer_path a run ty)
    refine ⟨List.forall_mem_singleton.mpr bound,?_⟩
    intro id cx Δ visible _ names
    obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    exact visible.read a (names _ (.head _)) bound
  | lit x sp =>
    refine ⟨by simp,?_⟩
    intro id cx Δ _ dispatch _
    obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    exact ⟨_,.lit x (dispatch _ loc.span)⟩
  | negative x p sp =>
    refine ⟨by simp,?_⟩
    intro id cx Δ _ dispatch _
    obtain ⟨d,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    refine ⟨_,.negative x ?_ (dispatch _ loc.span)⟩
    cases depth with
    | zero => contradiction
    | succ depth =>
      rw [expr] at run
      cases hx : i64 x <;> simp [hx,guard] at run ⊢ <;> contradiction
  | @pair l r u v lf rf a b op sp arith chain left right il ir
  | @more l r u v lf rf a b op sp arith chain left right il ir =>
    obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
    obtain ⟨ll,lr⟩ := Mixed.operands loc
    obtain ⟨_,_,_,hl,tl,hr,tr⟩ := arithmetic_children arith run
    obtain ⟨bl,nl⟩ := il ll hl tl (d := d) (k := k) (by omega) (by omega)
    obtain ⟨br,nr⟩ := ir lr hr tr (d := d) (k := k) (by omega) (by omega)
    have both (xs : LocalWrites) (parts : ∀ p, p ∈ xs ↔ p ∈ u.names ∨ p ∈ v.names) :
        (∀ p ∈ xs, sc.lookup p.2 = some .int) ∧
        ∀ {id cx Δ}, Visible sc cx Δ → NumericSites cx → Mixed.Names cx xs →
          ∃ term, Number id cx "n" Δ (d+1) (k+3) (.mk (.binary op l r) sp) term := by
      refine ⟨fun p mem => ((parts p).mp mem).elim (bl p) (br p),?_⟩
      intro id cx Δ visible dispatch names
      obtain ⟨_,lhs⟩ := nl (id := id) visible dispatch (fun p h => names p ((parts p).mpr (.inl h)))
      obtain ⟨_,rhs⟩ := nr (id := id) visible dispatch (fun p h => names p ((parts p).mpr (.inr h)))
      have x := dispatch _ (Mixed.within ll)
      have y := dispatch _ (Mixed.within lr)
      rcases arith with rfl | rfl
      · exact ⟨_,.op sp true lhs rhs x y⟩
      · exact ⟨_,.op sp false lhs rhs x y⟩
    apply both
    first
    | exact visit_names l r u v
    | intro p
      simp only [Writes.mark,Writes.thenWrite,List.mem_append,flat_names left chain,or_comm]

theorem Suffix.operand {m ss ps xs} (x : Ident) (p pat stmt : Span)
    (name : one ⟨[x],p⟩ = some x.text) (src : x.text ≠ "self")
    (tree : Operand e w flat n) (loc : Syntax.Located ⟨89,233⟩ e)
    (run : expr s method depth env false want e = some t) (ty : t.ty = .int)
    (scope : ∀ z, env.lookup z = some .int → sc.lookup z = some .int)
    (fuel : 6*n ≤ m+24) (source : n < d) (target : 3*n ≤ k)
    (rest : Suffix m d (k+1) ((x.text,.int)::sc) ss ps xs) :
    Suffix m d (k+3) sc (.let_ (.mk (.path ⟨[x],p⟩) pat) none e stmt :: ss)
      (ps ++ w.types) (xs ++ w.names) := by
  obtain ⟨bound,num⟩ := operand_number tree loc run ty scope source target
  exact Suffix.cons x p pat stmt name src tree fuel bound num rest

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
