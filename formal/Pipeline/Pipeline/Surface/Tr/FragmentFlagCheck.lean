import Pipeline.Surface.Tr.FragmentFlagTail

/-! # Experimental F0019 / #248, checking Boolean local uses and shadowing -/

namespace Pipeline.Surface.Tr.Fragment.FlagTail
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential
open IntLet (inScope under write_under)

variable {s : Schema} {h : Header} {ns xs : List String} {ss : List SStmt} {e : SExpr}
  {w : Writes} {n id d : Nat} {p : Span} {st : St}
  {sc : List (String × Check.Ty × Check.Opaque)}

def Live (xs : List String) (sc : List (String × Check.Ty × Check.Opaque)) (st : St) :=
  ∀ x ∈ xs, ((inScope sc st).body.scopes.findSome? fun scope => scope.lookup x) = some (.bool,.none)

theorem Live.push (live : Live xs sc st) (x : String) (key ps names) :
    Live (x :: xs) ((x,.bool,.none) :: sc) (write id key st ps names) := by
  intro y hit
  unfold inScope write
  rw [(frame _ _ _ _).2.2.2.2,(local_frame _ _ _).2.2.1]
  by_cases same : y = x
  · simp [same]
  · simp only [List.findSome?_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr same]
    exact live y ((List.mem_cons.mp hit).resolve_left same)

theorem readFlag (r : LocalRef) {key : String} {want}
    (found : (st.body.scopes.findSome? fun scope => scope.lookup r.use.text) = some (.bool,.none))
    (fr : FreshType st key r.ref) (ctx : want = none ∨ want = some Check.Ty.bool) :
    (exprAt (d+4) r.name want).run st =
      .ok ({ty := .bool},saveType (saveLocal st key r.path r.use.text) key r.ref .bool) ∧
    (exprInnerAt (d+3) r.name want).run st =
      .ok ({ty := .bool},saveType (saveLocal st key r.path r.use.text) key r.ref .bool) := by
  apply fresh_bool_step (r.after_note fr) (by simp [LocalRef.name,Expr.k]) ctx
  unfold LocalRef.name
  rw [exprBodyAt.eq_def]
  simp only [Expr.k]
  rw [pathExprAt]
  simp only [Check.lookup,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind,found]
  cases syn : st.synthetic <;>
    simp only [noteRes,StateT.run_bind,StateT.run_get,pure_bind,fr.record,fr.mono,syn,
      fr.within,saveLocal] <;> rfl

theorem Use.run (tree : Use xs e w n) {want} (live : Live xs sc st)
    (ready : Ready s h id (inScope sc st) w.types) (fuel : 6 * n ≤ d)
    (ctx : want = none ∨ want = some Check.Ty.bool) :
    (exprAt (d+3) e want).run (inScope sc st) =
      .ok ({ty := .bool},write id (headerKey h) (inScope sc st) w.types w.names) := by
  induction tree generalizing d want with
  | path r hit =>
    obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
    exact (readFlag r (d := d) (live _ hit) ready.cons.1 ctx).1
  | @neg e u _ sp _ ih =>
    obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := ⟨d-3,by omega⟩
    have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
        (Except.ok x >>= k) = k x := rfl
    have sub := ih ready.cons.2 (d := d) (by omega) (.inl rfl)
    refine (fresh_bool_step (ready.locals u.names |>.cons.1) (by simp [Expr.k]) ctx ?_).1
    rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
    simp only [Expr.k,show (_root_.Surface.UnaryOp.not == .neg) = false by decide,
      Bool.false_eq_true,↓reduceIte,StateT.run_bind,sub,ok_bind,expectTy,bool_refl.2,isBv]
    rfl

theorem visitFlag (b : Sequential.Binding) {t out : St}
    (init : (exprAt (d+3) b.value none).run (inScope sc st) = .ok ({ty := .bool},inScope sc t))
    (rest : (visitAt (d+3) (some .bool) ss e).run (inScope ((b.binder.text,.bool,.none) :: sc) t) =
      .ok ({ty := .bool},out)) :
    (visitAt (d+3) (some .bool) (b.stmt :: ss) e).run (inScope sc st) = .ok ({ty := .bool},out) := by
  have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
      (Except.ok x >>= k) = k x := rfl
  simp only [visitAt,Sequential.Binding.stmt,List.forIn_cons,StateT.run_bind,Option.mapM_none,
    StateT.run_pure,pure_bind,ok_bind,init]
  rw [letPatternAt]
  simp only [List.length_singleton,beq_self_eq_true,↓reduceIte,pathText,List.map_cons,
    List.map_nil,String.intercalate_singleton,Check.bind,StateT.run_modify,pure_bind]
  exact rest

theorem Suffix.visit (ok : Suffix (· ≤ 16) xs ss e w)
    (live : Live xs sc st) (ready : Ready s h id st w.types) (fuel : 6 * 16 ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey h) st w.types w.names)) := by
  induction ok generalizing st sc with
  | done tail small =>
    have run := tail.run live (under ready _) (d := d) (by omega) (.inr rfl)
    rw [write_under] at run
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b xs ss e u v n init small _ ih =>
    have fresh : Ready s h id st (v.types ++ u.types) := ready
    have run := init.run live (under fresh.append.1 _) (d := d) (by omega) (.inl rfl)
    rw [write_under] at run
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

end Pipeline.Surface.Tr.Fragment.FlagTail
