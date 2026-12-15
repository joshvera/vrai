import Pipeline.Surface.Tr.FragmentLinkTail

/-! # Experimental F0019 / #248, ordered equality and flattened conjunction over Boolean locals -/

namespace Pipeline.Surface.Tr.Fragment.LinkTail
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential
open FlagTail (Live visitFlag)
open BoolTail.ByLookup (Direct Flat stop conjunction DirectIf FlatIf stopIf KeptByWrite)
open IntLet (inScope under write_under)

variable {s : Schema} {h : Header} {xs ns : List String} {ss : List SStmt} {e l r : SExpr}
  {w f u v : Writes} {n a b id d : Nat} {p : Span} {st : St}
  {sc : List (String × Check.Ty × Check.Opaque)}

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

def access (xs : List String) : Lookup.Requirement := fun _ body x =>
  x ∈ xs → (body.scopes.findSome? fun sc => sc.lookup x) = some (.bool,.none)

/-- A lexical hit prevents constructor lookup, but the spelling None
still requests context. Groups forward the question without writing. -/
theorem Formula.probe (tree : Formula xs e w f n) {k}
    (seen : Lookup.Present (access xs) id st w) (small : n ≤ k) (enough : k ≤ d) :
    (needsContextAt d e).run st = .ok (Fragment.needsContext k e,st) ∧
      untypedLiteral e = false ∧ literalForm e = false := by
  induction tree generalizing k d with
  | path r hit =>
    cases k <;> try contradiction
    cases d <;> try contradiction
    have found : (st.body.scopes.findSome? fun sc => sc.lookup r.use.text) = some (.bool,.none) :=
      seen _ (.head _) hit
    refine ⟨?_,rfl,rfl⟩
    unfold LocalRef.name
    rw [needsContextAt,Fragment.needsContext]
    simp [Expr.k,pathText,usedCtorPath,usedCtor,Check.lookup,StateT.run_bind,found]
    rfl
  | group _ _ _ ih =>
    cases k <;> try contradiction
    cases d <;> try contradiction
    exact ⟨(ih seen (by omega) (by omega)).1,rfl,rfl⟩
  | _ => cases k <;> cases d <;> first | omega | exact ⟨rfl,rfl,rfl⟩

/-- Pair traversal depends on the operands' context probes and the
read requirements. It need not know the grammar of Boolean leaves. -/
def Probes (req : Lookup.Requirement) (e : SExpr) (w : Writes) (n : Nat) :=
  ∀ {st id k d}, Lookup.Present req id st w → n ≤ k → k ≤ d →
    (needsContextAt d e).run st = .ok (Fragment.needsContext k e,st) ∧
      untypedLiteral e = false ∧ literalForm e = false

theorem equalityIf {P : St → Prop} (frame : KeptByWrite P) {i j} (sp : Span) {req : Lookup.Requirement}
    (left : Probes req l u i) (right : Probes req r v j)
    (small : max i j + 1 ≤ 16)
    (il : DirectIf P s h req l u a) (ir : DirectIf P s h req r v b) :
    DirectIf P s h req (.mk (.binary .eq l r) sp)
      ((Wrapped.order 16 l r u v).mark sp .flag) (max a b+1) := by
  intro st id d want slots inv fuel ctx
  obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
  obtain ⟨here,both⟩ := slots.mark
  have pres : Lookup.Present req id st u ∧ Lookup.Present req id st v := by
    have pr := both.2
    unfold Wrapped.order at pr
    split at pr
    · exact List.forall_mem_append.mp pr
    · exact (List.forall_mem_append.mp pr).symm
  obtain ⟨lc,ll,lit⟩ := left (d := checkDepth) (k := 16) pres.1 (by omega) (by decide)
  have rc := (right (d := checkDepth) (k := 16) pres.2 (by omega) (by decide)).1
  apply fresh_bool_step here (by simp [Expr.k]) ctx
  rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
  simp only [Expr.k]
  simp only [binaryAt.eq_def, defaultBinaryAt.eq_def]
  have pair : (pairAt (d+4) l r).run st =
      .ok (({ty := .bool},{ty := .bool}),write id (headerKey h) st
        (Wrapped.order 16 l r u v).types (Wrapped.order 16 l r u v).names) := by
    rw [pairAt]
    simp only [Wrapped.order,lit,ll,Bool.false_and,Bool.false_or,Bool.false_eq_true,↓reduceIte,
      Check.needsContext,StateT.run_bind,lc,rc,ok_bind] at both ⊢
    by_cases rev : (Fragment.needsContext 16 l && !Fragment.needsContext 16 r) = true
    · simp only [rev,↓reduceIte] at both ⊢
      obtain ⟨sr,sl⟩ := both.seq
      have rhs := (ir (d := d) sr inv (by omega) (.inl rfl)).1
      have lhs := (il (d := d) sl (frame inv _ _ _ _) (by omega) (.inr rfl)).1
      simp only [StateT.run_bind,rhs,ok_bind,lhs,Writes.thenWrite,write_append]
      rfl
    · simp only [rev,Bool.false_eq_true,↓reduceIte] at both ⊢
      obtain ⟨sl,sr⟩ := both.seq
      have lhs := (il (d := d) sl inv (by omega) (.inl rfl)).1
      have rhs := (ir (d := d) sr (frame inv _ _ _ _) (by omega) (.inr rfl)).2
      simp only [StateT.run_bind,lhs,ok_bind]
      rw [pairRhsAt]
      have sib : siblingTy .bool = .bool := by rw [siblingTy.eq_def]
      have no : needsCoerce .bool .bool = false := by
        rw [needsCoerce.eq_def,ite_eq_left bool_refl.1]
      simp only [sib,StateT.run_bind,rhs,ok_bind,pairCheckedV,expectTy,compatible_self,
        no,Bool.false_or,Bool.false_eq_true,↓reduceIte,Writes.thenWrite,write_append]
      rfl
  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,StateT.run_bind,pair,ok_bind]
  rw [binaryValuesAt]
  rfl

theorem equalityAt {i j} (sp : Span) {req : Lookup.Requirement}
    (left : Probes req l u i) (right : Probes req r v j)
    (small : max i j + 1 ≤ 16)
    (il : Direct s h req l u a) (ir : Direct s h req r v b) :
    Direct s h req (.mk (.binary .eq l r) sp)
      ((Wrapped.order 16 l r u v).mark sp .flag) (max a b+1) := by
  intro st id d want slots
  exact equalityIf (s := s) (h := h) (req := req)
    (a := a) (b := b) (u := u) (v := v) (P := fun _ => True) (fun _ _ _ _ _ => trivial) sp left right small
    (il.restrict (fun _ => True)) (ir.restrict (fun _ => True)) slots trivial

theorem equalityBy (sp : Span) {req : Lookup.Requirement}
    (left : Probes req l u a) (right : Probes req r v b)
    (small : max a b + 1 ≤ 16)
    (il : Direct s h req l u a) (ir : Direct s h req r v b) :
    Direct s h req (.mk (.binary .eq l r) sp)
      ((Wrapped.order 16 l r u v).mark sp .flag) (max a b+1) :=
  equalityAt sp left right small il ir

theorem equality (sp : Span) {lf rf}
    (left : Formula xs l u lf a) (right : Formula xs r v rf b)
    (small : max a b + 1 ≤ 16)
    (il : Direct s h (access xs) l u a) (ir : Direct s h (access xs) r v b) :
    Direct s h (access xs) (.mk (.binary .eq l r) sp)
      ((Wrapped.order 16 l r u v).mark sp .flag) (max a b+1) :=
  equalityBy sp (fun seen => left.probe seen) (fun seen => right.probe seen) small il ir

theorem negIf {P : St → Prop} (sp : Span) {req : Lookup.Requirement}
    (subtree : DirectIf P s h req e w n) :
    DirectIf P s h req (.mk (.unary .not e) sp) (w.mark sp .flag) (n+1) ∧
    FlatIf P s h req (.mk (.unary .not e) sp) (w.mark sp .flag) (n+1) := by
  apply stopIf (by intro tail; rw [chain.go.eq_def] <;> rfl)
  intro st id d want slots inv fuel ctx
  obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := ⟨d-3,by omega⟩
  obtain ⟨here,inside⟩ := slots.mark
  have sub := (subtree (d := d) inside inv (by omega) (.inl rfl)).1
  apply fresh_bool_step here (by simp [Expr.k]) ctx
  rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
  simp only [Expr.k,show (_root_.Surface.UnaryOp.not == .neg) = false by decide,
    Bool.false_eq_true,↓reduceIte,StateT.run_bind,sub,ok_bind,expectTy,bool_refl.2,isBv]
  rfl

theorem negBy (sp : Span) {req : Lookup.Requirement}
    (subtree : Direct s h req e w n) :
    Direct s h req (.mk (.unary .not e) sp) (w.mark sp .flag) (n+1) ∧
    Flat s h req (.mk (.unary .not e) sp) (w.mark sp .flag) (n+1) := by
  have ok := negIf (s := s) (h := h) (req := req)
    (w := w) (n := n) (P := fun _ => True) sp (subtree.restrict (fun _ => True))
  exact ⟨fun slots => ok.1 slots trivial,fun slots => ok.2 slots trivial⟩

theorem groupIf {P : St → Prop}
    (entering : ∀ {st}, P st → P (inScope [] st)) (sp body : Span) {req : Lookup.Requirement}
    (lift : ∀ {st id}, Lookup.Present req id st w → Lookup.Present req id (inScope [] st) w)
    (subtree : DirectIf P s h req e w n) :
    DirectIf P s h req (.mk (.block (.mk [] e body)) sp) (w.mark sp .flag) (n+1) ∧
    FlatIf P s h req (.mk (.block (.mk [] e body)) sp) (w.mark sp .flag) (n+1) := by
  apply stopIf (by intro tail; rw [chain.go.eq_def] <;> rfl)
  intro st id d want slots inv fuel ctx
  obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
  obtain ⟨here,inside⟩ := slots.mark
  have sub := (subtree (st := inScope [] st) (d := d)
    ⟨under inside.1 _,lift inside.2⟩ (entering inv) (by omega) ctx).1
  rw [write_under] at sub
  apply fresh_bool_step here (by simp [Expr.k]) ctx
  rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
  simp only [Expr.k]
  have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {t : St} :
      (tryCatch act k).run t = tryCatch (act.run t) (fun diag => (k diag).run t) := rfl
  rw [blockAt]
  simp only [scope,enter,leave,StateT.run_bind,StateT.run_modify,pure_bind,catch_run,
    List.forIn_nil,StateT.run_pure]
  unfold inScope at sub
  rw [sub]
  rfl

theorem groupBy (sp body : Span) {req : Lookup.Requirement}
    (lift : ∀ {st id}, Lookup.Present req id st w → Lookup.Present req id (inScope [] st) w)
    (subtree : Direct s h req e w n) :
    Direct s h req (.mk (.block (.mk [] e body)) sp) (w.mark sp .flag) (n+1) ∧
    Flat s h req (.mk (.block (.mk [] e body)) sp) (w.mark sp .flag) (n+1) := by
  have ok := groupIf (s := s) (h := h) (req := req)
    (w := w) (n := n) (P := fun _ => True) (fun _ => trivial) sp body lift (subtree.restrict (fun _ => True))
  exact ⟨fun slots => ok.1 slots trivial,fun slots => ok.2 slots trivial⟩

theorem Formula.runs (tree : Formula xs e w f n) (small : n ≤ 16) :
    Direct s h (access xs) e w n ∧ Flat s h (access xs) e f n := by
  induction tree with
  | path r hit =>
    apply stop (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel ctx
    obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
    exact FlagTail.readFlag r (slots.2 _ (.head _) hit) slots.1.cons.1 ctx
  | lit b sp =>
    apply stop (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel ctx
    refine Mixed.step (xs := []) (ps := []) (sp := sp) (id := id) (st := st)
      slots.1.cons.1 (by simp) ctx ?_
    rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
    rfl
  | neg sp _ ih => exact negBy sp (ih (by omega)).1
  | group sp body _ ih => exact groupBy sp body (fun seen => seen) (ih (by omega)).1
  | equal sp left right il ir =>
    apply stop (by intro tail; rw [chain.go.eq_def] <;> rfl)
    exact equality sp left right small (il (by omega)).1 (ir (by omega)).1
  | conj sp _ _ il ir =>
    exact conjunction sp (il (by omega)).2 (ir (by omega)).1

theorem Formula.run (tree : Formula xs e w f n) (small : n ≤ 16)
    (live : Live xs sc st) (ready : Ready s h id st w.types) (fuel : 6 * 16 ≤ d)
    {want} (ctx : want = none ∨ want = some Check.Ty.bool) :
    (exprAt (d+3) e want).run (inScope sc st) =
      .ok ({ty := .bool},inScope sc (write id (headerKey h) st w.types w.names)) := by
  have slots : Lookup.Slots (access xs) s h id (inScope sc st) w :=
    ⟨under ready _,fun p _ => live p.2⟩
  rw [← write_under]
  exact ((tree.runs small).1 slots (by omega) ctx).1

theorem Suffix.visit (ok : Suffix (· ≤ 16) xs ss e w)
    (live : Live xs sc st) (ready : Ready s h id st w.types) (fuel : 6 * 16 ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey h) st w.types w.names)) := by
  induction ok generalizing st sc with
  | done tail small =>
    have run := tail.run small live ready fuel (.inr rfl)
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b xs ss e u v flat n init small _ ih =>
    have fresh : Ready s h id st (v.types ++ u.types) := ready
    have run := init.run small live fresh.append.1 fuel (.inl rfl)
    obtain ⟨out,rest⟩ := ih (live.push _ _ _ _) ((fresh.locals u.names).append.2)
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact visitFlag b run rest

theorem Checked.visitDepth {level : Nat} (ok : Checked s h ns ss e w)
    (loc : Syntax.SuffixAt level p ss e) (live : Scope.Live h id ns sc st)
    (ready : Ready s h id st w.types) (fuel : 6 * 16 ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey h) st w.types w.names)) := by
  induction ok generalizing st sc p with
  | previous old => exact old.visitDepth loc live ready fuel
  | @step b ns ss e u v flat n tree small _ ih =>
    obtain ⟨l,_,_,_,r⟩ := binding_at (b := b) loc
    have fresh : Ready s h id st (v.types ++ u.types) := ready
    obtain ⟨_,_,run,_⟩ := (tree.runs l).1 (live.slots fresh.append.1) (d := d) (by omega) (.inl rfl)
    rw [write_under] at run
    obtain ⟨out,rest⟩ := ih r (live.push _ _ _ _) ((fresh.locals u.names).append.2)
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact visitAt_cons b run rest
  | @start b ns ss e u v flat n tree small tail =>
    obtain ⟨l,_,_,_,_⟩ := binding_at (b := b) loc
    have fresh : Ready s h id st (v.types ++ u.types) := ready
    have run := ((tree.runs small l).1 (live.slots fresh.append.1) (d := d) (by omega) (.inl rfl)).1
    rw [write_under] at run
    have empty : Live [] sc st := by simp [Live]
    obtain ⟨out,rest⟩ := tail.visit (empty.push _ _ _ _) ((fresh.locals u.names).append.2) fuel
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact visitFlag b run rest

end Pipeline.Surface.Tr.Fragment.LinkTail
