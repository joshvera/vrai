import Pipeline.Surface.Tr.FragmentFusion

/-! # Experimental F0019 / #248, shared lookup and pair traversal for mixed formulas -/

namespace Pipeline.Surface.Tr.Fragment.Fusion
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential
open BoolTail.ByLookup (Direct Flat stop conjunction)
open IntLet (inScope under write_under)
open DualTail (Context)
open CompareGuards (view)

variable {s : Schema} {h : Header} {ρ : Context} {e : SExpr}
  {w f : Writes} {n : Nat} {p : Span}

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

/-- Each leaf projects its own lookup condition. Both projections
survive type and path writes through the common body frame. -/
def access (h : Header) (ρ : Context) : Lookup.Requirement := fun id body x =>
  LinkTail.access (ρ .flag) id body x ∧ Scope.access (view h) (ρ .num) id body x

theorem Formula.probes (tree : Formula ρ e w f n) :
    LinkTail.Probes (access h ρ) e w n := by
  induction tree with
  | path r hit =>
    intro st id k d seen small enough
    exact (LinkTail.Formula.path r hit).probe (id := id)
      (fun p m => (seen p m).1) small enough
  | group _ _ _ ih =>
    intro st id k d seen small enough
    cases k <;> try contradiction
    cases d <;> try contradiction
    exact ⟨(ih seen (by omega) (by omega)).1,rfl,rfl⟩
  | test cmp =>
    intro st id k d seen small enough
    cases cmp
    cases k <;> cases d <;> first | omega | exact ⟨rfl,rfl,rfl⟩
  | _ =>
    intro st id k d seen small enough
    cases k <;> cases d <;> first | omega | exact ⟨rfl,rfl,rfl⟩

theorem groupedPair {op : _root_.Surface.BinaryOp} {l r u v lf rf i j} (sp : Span)
    (opKind : op = .lt ∨ op = .eq)
    (lhs : Grouped.Trace s (view h) .operand (ρ .num) 15 l u lf i)
    (rhs : Grouped.Trace s (view h) .operand (ρ .num) 15 r v rf j)
    (loc : Syntax.Located p (.mk (.binary op l r) sp)) :
    let out := (Wrapped.order 15 l r u v).mark sp .flag
    Direct s (view h) (access h ρ) (.mk (.binary op l r) sp) out (max i j+1) ∧
    Flat s (view h) (access h ρ) (.mk (.binary op l r) sp) out (max i j+1) := by
  dsimp only
  obtain ⟨l,r⟩ := operands loc
  apply stop (by intro tail; rcases opKind with rfl | rfl <;> rw [chain.go.eq_def] <;> rfl)
  intro st id d want slots fuel ctx
  obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
  obtain ⟨_,_,_,_,pair⟩ := Wrapped.check_pair (d := d) (lhs.probe (by decide)) (rhs.probe (by decide))
    (lhs.runs (by decide) l).1 (rhs.runs (by decide) r).1
    ⟨slots.mark.2.1,fun z m => (slots.mark.2.2 z m).2⟩ (by omega)
  apply fresh_bool_step slots.mark.1 (by simp [Expr.k]) ctx
  rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
  simp only [Expr.k]
  rcases opKind with rfl | rfl <;> rw [binaryAt,defaultBinaryAt] <;> try solve | simp
  all_goals
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,StateT.run_bind,pair,ok_bind]
    rw [binaryValuesAt]
    rfl

theorem Formula.runs (tree : Formula ρ e w f n) (small : n ≤ 16) (loc : Syntax.Located p e) :
    Direct s (view h) (access h ρ) e w n ∧ Flat s (view h) (access h ρ) e f n := by
  induction tree generalizing p with
  | wrapped sp op _ left right =>
    exact groupedPair sp op (.base left.trace) (.base right.trace) loc
  | test cmp =>
    obtain ⟨direct,flat⟩ := (DualTail.test (s := s) (h := view h) cmp).runs small loc
    exact ⟨fun slots => direct ⟨slots.1,fun z m => (slots.2 z m).2⟩,
      fun slots => flat ⟨slots.1,fun z m => (slots.2 z m).2⟩⟩
  | path r hit =>
    obtain ⟨direct,flat⟩ := (LinkTail.Formula.path (xs := ρ .flag) r hit).runs
      (s := s) (h := view h) small
    exact ⟨fun slots => direct ⟨slots.1,fun z m => (slots.2 z m).1⟩,
      fun slots => flat ⟨slots.1,fun z m => (slots.2 z m).1⟩⟩
  | lit b sp =>
    apply stop (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel ctx
    refine Mixed.step (xs := []) (ps := []) (sp := sp) (id := id) (st := st)
      slots.1.cons.1 (by simp) ctx ?_
    rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
    rfl
  | neg sp _ ih =>
    apply stop (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel ctx
    obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := ⟨d-3,by omega⟩
    obtain ⟨here,inside⟩ := slots.mark
    have sub := ((ih (by omega) loc.unary).1 (d := d) inside (by omega) (.inl rfl)).1
    apply fresh_bool_step here (by simp [Expr.k]) ctx
    rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
    simp only [Expr.k,show (_root_.Surface.UnaryOp.not == .neg) = false by decide,
      Bool.false_eq_true,↓reduceIte,StateT.run_bind,sub,ok_bind,expectTy,bool_refl.2,isBv]
    rfl
  | group sp body _ ih =>
    apply stop (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel ctx
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
    obtain ⟨here,inside⟩ := slots.mark
    have sub := ((ih (by omega) loc.group).1 (st := inScope [] st) (d := d)
      ⟨under inside.1 _,inside.2⟩ (by omega) ctx).1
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
  | equal sp left right il ir =>
    obtain ⟨l,r⟩ := operands loc
    apply stop (by intro tail; rw [chain.go.eq_def] <;> rfl)
    exact LinkTail.equalityBy sp left.probes right.probes small (il (by omega) l).1 (ir (by omega) r).1
  | conj sp _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    exact conjunction sp (il (by omega) l).2 (ir (by omega) r).1

end Pipeline.Surface.Tr.Fragment.Fusion
