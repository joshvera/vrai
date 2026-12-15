import Pipeline.Surface.Tr.Preservation.GuardedBindings

/-! Experimental F0019. The grouped leaves of #353, closed under
conjunction, mixed local copies and a scoped Boolean initializer. -/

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
  | block {stmt ss e} {a : Series.Info} (inner outer : Span)
      (line : Copies DualTail.empty (stmt :: ss) e a)
      (scan : Annotated.scan (Annotated.typedPick 16) DualTail.empty (stmt :: ss) e = some (.flag,a)) :
      Composed (.mk (.block (.mk (stmt :: ss) e inner)) outer)
        (a.marks.mark outer .flag) (a.marks.mark outer .flag) (a.height+1)
  | scope (b : Sequential.Binding) {ann u f n ss e} {a : Series.Info} (inner outer : Span)
      (ok : Annotated.agrees .flag ann) (init : Composed b.value u f n)
      (line : Copies (DualTail.push DualTail.empty b.binder.text .flag) ss e a)
      (scan : Annotated.scan (Annotated.typedPick 16) (DualTail.push DualTail.empty b.binder.text .flag)
        ss e = some (.flag,a)) :
      Composed (.mk (.block (.mk (Annotated.stmt b ann :: ss) e inner)) outer)
        ((u.thenWrite a.marks).mark outer .flag) ((u.thenWrite a.marks).mark outer .flag) (max n a.height+1)

variable {s : Schema} {i d k n : Nat} {key : String} {cx : Cx} {p : Span}
  {e : SExpr} {w f : Writes}

theorem Composed.tree (h : Composed e w f n) : GuardTree e w f n := by
  induction h with
  | grouped t size => exact .grouped t size
  | conj sp _ _ il ir => exact .conj sp il ir
  | block inner outer _ scan =>
    exact .localFormula (.block outer inner (ReceiverConjunction.suffix_chain scan)) (by decide)
  | scope b inner outer ok _ _ scan ih => exact .binding b inner outer ok ih scan

theorem Composed.binding (b : Sequential.Binding) (y : Ident) (q useSp inner outer : Span)
    {ann u f n} (same : y.text = b.binder.text) (ok : Annotated.agrees .flag ann)
    (init : Composed b.value u f n) :
    Composed (.mk (.block (.mk [Annotated.stmt b ann] (.mk (.path ⟨[y],q⟩) useSp) inner)) outer)
      ((u.thenWrite (Series.flag ⟨y,q,useSp⟩)).mark outer .flag)
      ((u.thenWrite (Series.flag ⟨y,q,useSp⟩)).mark outer .flag) (max n 1+1) := by
  refine .scope b (a := Sorted.flagInfo (Series.flag ⟨y,q,useSp⟩) 1) inner outer ok init
    (.done (.read y q useSp ?_) (Nat.le_refl 1)) ?_
  · simp [DualTail.push,same]
  simp only [Annotated.scan,Annotated.typedPick,Annotated.operatorsBy,Sorted.logicAt,Sorted.formula,
    DualTail.push,↓reduceIte,List.mem_cons,same,true_or]

private theorem site_line {ss tail inner outer}
    (site : Site s p (d+1) (.mk (.block (.mk ss tail inner)) outer)) :
    Scanned s d ss tail ∧ Syntax.Inside p inner ∧ Syntax.SuffixAt d inner ss tail := by
  obtain ⟨⟨_,_,_,_,hit⟩,walk,loc⟩ := site
  rw [expr] at hit
  obtain ⟨_,body,_⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨⟨_,_,_,[],_,body⟩,(Mixed.within loc).trans walk.line.1,walk.line.2⟩

private theorem empty (cx : Cx) : LocalsAt DualTail.empty cx Γ [] := by
  intro _ _ mem; cases mem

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
  | block inner outer line _ =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt site.visited.pos)
    obtain ⟨run,inside,walk⟩ := site_line site
    exact line.guard (empty cx) scope unit walk run (fun _ hit => safe _ (inside.trans hit))
      (or_self_iff.mp seen).tail (by omega)
  | scope b inner outer ok _ line _ ih =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt site.visited.pos)
    obtain ⟨run,inside,walk⟩ := site_line site
    obtain ⟨name,typed,after⟩ := run.step
    obtain ⟨here,_,sub,_,later⟩ := Annotated.location (b := b) walk
    obtain ⟨j,v,read,pos⟩ := here
    have arg : Site s p d b.value := ⟨typed,walk.binding.2,j,v,read,inside.trans pos⟩
    obtain ⟨k,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
    obtain ⟨sl,sr⟩ := (or_self_iff.mp seen).tail.seq
    obtain ⟨_,init⟩ := ih arg (.inl sl) (k := k) (by omega)
    obtain ⟨label,note⟩ := scalar_note (sp := b.value.sp) scope unit ok
    obtain ⟨_,rest⟩ := line.guard (inner := inner) (outer := outer) (key := key) (k := k+2)
      ((empty cx).pushName b.binder.text .flag) scope unit later after
      (fun _ hit => safe _ (inside.trans (sub.trans hit))) sr (by omega)
    exact ⟨_,.bindFlag name walk.binding.1 label note init rest⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Builder
