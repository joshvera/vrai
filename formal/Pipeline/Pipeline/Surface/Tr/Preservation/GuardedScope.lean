import Pipeline.Surface.Tr.Preservation.GuardedFormula

/-! Experimental F0019. The grouped leaves of #353, closed under
conjunction and binding a Boolean initializer for its final read. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Builder
open _root_.Surface LocalTail
open ReceiverConjunction (GuardTree)

inductive Composed : SExpr → Writes → Writes → Nat → Prop where
  | grouped {e ps qs n} (tree : GroupedFormula e ps qs [] n) (small : n ≤ 16) :
      Composed e ⟨ps,[]⟩ ⟨qs,[]⟩ n
  | conj {l r u v lf rf a b} (sp : Span)
      (left : Composed l u lf a) (right : Composed r v rf b) :
      Composed (.mk (.binary .and l r) sp)
        ((lf.thenWrite v).mark sp .flag) (lf.thenWrite v) (max a b+1)
  | binding (b : Sequential.Binding) (y : Ident) (q useSp inner outer : Span) {ann u f n}
      (same : y.text = b.binder.text) (ok : Annotated.agrees .flag ann)
      (init : Composed b.value u f n) :
      Composed (.mk (.block (.mk [Annotated.stmt b ann] (.mk (.path ⟨[y],q⟩) useSp) inner)) outer)
        ((u.thenWrite (Series.flag ⟨y,q,useSp⟩)).mark outer .flag)
        ((u.thenWrite (Series.flag ⟨y,q,useSp⟩)).mark outer .flag) (max n 1+1)

variable {s : Schema} {i d k n : Nat} {key : String} {cx : Cx} {p : Span}
  {e : SExpr} {w f : Writes}

theorem Composed.tree (h : Composed e w f n) : GuardTree e w f n := by
  induction h with
  | grouped t size => exact .grouped t size
  | conj sp _ _ il ir => exact .conj sp il ir
  | binding b y q useSp inner outer same ok _ ih =>
    refine .binding b (a := Sorted.flagInfo (Series.flag ⟨y,q,useSp⟩) 1) inner outer ok ih ?_
    simp only [Annotated.scan,Annotated.typedPick,Annotated.operatorsBy,Sorted.logicAt,Sorted.formula,
      DualTail.push,↓reduceIte,List.mem_cons,same,true_or]

private theorem flag_note {ann sp} (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (ok : Annotated.agrees .flag ann) :
    ann.all (fun a => typeName a == some "Bool") = true ∧ noteFlag cx sp ann = .ok .bool := by
  rcases Annotated.shape ok with rfl | ⟨x,p,t,rfl⟩
  · exact ⟨rfl,rfl⟩
  have sub : PlainScope {cx.st with cur := cx.unit} :=
    ⟨unit,scope.root,scope.subs,scope.structs,scope.types⟩
  refine ⟨?_,?_⟩
  · simp [typeName,one,Annotated.spelling,show short "Bool" = true by decide,guard]
  simp [noteFlag,Cx.letAnnotation,Cx.annTy,Annotated.spelling,bool_type _ sub] <;> rfl

private theorem initializer {b : Sequential.Binding} {ann tail inner outer}
    (site : Site s p (d+1) (.mk (.block (.mk [Annotated.stmt b ann] tail inner)) outer)) :
    one ⟨[b.binder],b.lhs⟩ = some b.binder.text ∧ Site s p d b.value := by
  obtain ⟨⟨_,_,_,_,hit⟩,walk,loc⟩ := site
  rw [expr] at hit
  obtain ⟨_,body,_⟩ := Option.bind_eq_some_iff.mp hit
  simp only [Fragment.block,Annotated.stmt,List.forIn_cons,pure,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.some.injEq] at body
  obtain ⟨_,⟨_,⟨_,name,_,_,_,init,_,_,rfl⟩,_⟩,_,_,rfl⟩ := body
  obtain ⟨_,_,inside,_,line⟩ := loc.suffix
  have a := (Annotated.location (b := b) line).1
  obtain ⟨j,v,read,sub⟩ := a
  refine ⟨?_,⟨_,_,_,_,init⟩,walk.init,j,v,read,(Mixed.within loc).trans (inside.trans sub)⟩
  simp only [one,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at name ⊢
  exact ⟨_,name.choose_spec.1,trivial⟩

theorem Composed.guard (tree : Composed e w f n) (site : Site s p d e)
    (layout : Layout s i cx key) (scope : PlainScope cx.st) (unit : cx.unit = 0)
    (safe : ∀ q, Syntax.Inside p q → bvAt cx q = none)
    (seen : Scope.Seen i cx w ∨ Scope.Seen i cx f) (room : 3*n ≤ k) :
    ∃ t, Guard i cx key Γ d k e t := by
  induction tree generalizing d k with
  | grouped tree =>
    exact guard_of_grouped tree site layout safe (seen.imp (·.1) (·.1)) (by simp) room
  | conj sp _ _ il ir =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt site.visited.pos)
    obtain ⟨k,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
    obtain ⟨left,right⟩ := site.pair
    obtain ⟨sl,sr⟩ := (seen.elim (fun r => r.tail) (fun r => r)).seq
    obtain ⟨_,lhs⟩ := il left (.inr sl) (k := k) (by omega)
    obtain ⟨_,rhs⟩ := ir right (.inl sr) (k := k) (by omega)
    exact ⟨_,.conj sp lhs rhs (safe _ (Mixed.within left.loc)) (safe _ (Mixed.within right.loc))⟩
  | binding b y q useSp inner outer same ok _ ih =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt site.visited.pos)
    obtain ⟨name,arg⟩ := initializer site
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt arg.visited.pos)
    obtain ⟨k,rfl⟩ : ∃ j, k = j+5 := ⟨k-5,by omega⟩
    obtain ⟨sl,sr⟩ := (or_self_iff.mp seen).tail.seq
    obtain ⟨_,init⟩ := ih arg (.inl sl) (k := k+2) (by omega)
    obtain ⟨label,note⟩ := flag_note (sp := b.value.sp) scope unit ok
    have hit : cx.resAtRec cx.unit q = some (.local_ y.text) := sr.2 _ (.head _)
    rw [same] at hit
    exact ⟨_,.localFlag name same label note hit init⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Builder
