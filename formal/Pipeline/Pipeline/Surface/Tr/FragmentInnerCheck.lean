import Pipeline.Surface.Tr.FragmentInner

/-! # Experimental F0019 / #248, restoration and exact recordings across nested operands -/

namespace Pipeline.Surface.Tr.Fragment.Inner
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential CoveredBody
open IntLet (inScope under write_under)

variable {s : Schema} {h : Header} {hs : List Header} {id d n i : Nat} {st : St}
  {ps qs : TypeWrites} {xs : LocalWrites} {w v flat : Writes} {ns : List String}
  {sc : List (String × Check.Ty × Check.Opaque)} {ss : List SStmt} {e : SExpr} {p : Span}

open Scope (access resolved Live start)

/-- Requirements for reads of the newly bound name are discharged
locally, even if the same spelling previously denoted the parameter. -/
theorem push {x y : String} {b : Check.Body} (old : access h ns id b y) :
    access h (x :: ns) id { b with scopes := [(x,.int,.none)] :: b.scopes } y := by
  by_cases same : y = x
  · simp [access,same]
  · simpa only [access,List.findSome?_cons,List.lookup_nil,List.lookup_cons,beq_eq_false_iff_ne.mpr same,
      List.mem_cons,same,false_or] using old

/-- Both checker entry points pop the inner scope. The result names
and types include both subexpressions and the outer expression span.
Every subsequent lookup sees the full incoming stack again. -/
theorem restore (b : Sequential.Binding) {u v : Writes} {a j : Nat} {body sp : Span}
    (init : Lookup.Run (access h ns) s h b.value u a)
    (tail : Lookup.Run (access h (b.binder.text :: ns)) s h e v j)
    (slots : Lookup.Slots (access h ns) s h id st ((u.thenWrite v).mark sp .number))
    (fuel : 6 * max a j ≤ d) {want : Option Check.Ty} (ctx : want = none ∨ want = some .int) :
    let w := (u.thenWrite v).mark sp .number
    let after := write id (headerKey h) st w.types w.names
    let block := Expr.mk (.block (.mk [b.stmt] e body)) sp
    ((exprAt (d+4+3) block want).run st = .ok ({ty := .int},after) ∧
      (exprInnerAt (d+4+2) block want).run st = .ok ({ty := .int},after)) ∧
      after.body.scopes = st.body.scopes ∧
      ∀ x, (Check.lookup x).run after =
        .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) := by
  obtain ⟨here,all⟩ := slots.mark
  obtain ⟨before,later⟩ := all.seq
  have inner : Lookup.Slots (access h ns) s h id (inScope [] st) u :=
    ⟨under before.1 _,before.2⟩
  have next : Lookup.Slots (access h (b.binder.text :: ns)) s h id
      (inScope [(b.binder.text,.int,.none)] (write id (headerKey h) st u.types u.names)) v :=
    ⟨under later.1 _,fun p m => push (later.2 p m)⟩
  obtain ⟨_,_,first,_⟩ := init inner (d := d) (by omega) (.inl rfl)
  obtain ⟨_,_,last,_⟩ := tail next (d := d) (by omega) ctx
  rw [write_under] at first last
  have done : (visitAt (d+3) want [] e).run
      (inScope [(b.binder.text,.int,.none)] (write id (headerKey h) st u.types u.names)) =
      .ok ({ty := .int},inScope [(b.binder.text,.int,.none)]
        (write id (headerKey h) (write id (headerKey h) st u.types u.names) v.types v.names)) := by
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,last]
    rfl
  have joined := visitAt_cons b first done
  rw [← write_append] at joined
  exact Nested.block_runs (b := body) here ctx joined

theorem Number.probe (tree : Number (resolved s h) ns e w flat n) :
    Lookup.Probe (access h ns) e w := by
  cases tree with
  | base old => exact old.probe
  | _ => exact fun _ => ⟨rfl,rfl⟩

theorem Number.runs (tree : Number (resolved s h) ns e w flat n) (loc : Syntax.Located p e) :
    Lookup.Run (access h ns) s h e w n ∧ Lookup.Flat (access h ns) s h e flat n := by
  induction tree generalizing p with
  | base old => exact old.runs loc
  | block b body sp _ _ _ _ il ir =>
    obtain ⟨_,_,_,_,inside⟩ := loc.suffix
    obtain ⟨l,_,_,_,r⟩ := binding_at (b := b) inside
    refine ⟨?_,fun _ bad => by contradiction⟩
    intro st id d want slots fuel ctx
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
    exact ⟨none,none,(restore b (body := body) (il l).1 (ir r.nil).1 slots
      (d := d) (by omega) ctx).1⟩
  | pair sp arith single left right il ir =>
    obtain ⟨l,r⟩ := operands loc
    exact ⟨Lookup.arithmetic sp arith single left.probe right.probe (il l).1 (ir r).1,
      Lookup.first_flat sp arith single left.probe right.probe (il l).1 (ir r).1⟩
  | more sp arith same _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have flat : Lookup.Flat (access h _) s h _ _ _ := Lookup.more_flat sp arith same (il l).2 (ir r).1
    exact ⟨Lookup.longer sp arith same flat,flat⟩

/-- The whole operand, even when it contains several nested blocks,
returns the complete incoming body. Its recorded writes remain available
to the translator. No hypothesis on a checker run is required. -/
theorem Number.lookups (tree : Number (resolved s h) ns e w flat n)
    (loc : Syntax.Located p e) (slots : Lookup.Slots (access h ns) s h id st w)
    (fuel : 6 * n ≤ d) {want : Option Check.Ty} (ctx : want = none ∨ want = some .int) :
    let after := write id (headerKey h) st w.types w.names
    ∃ lit negLit,
      (exprAt (d+3) e want).run st = .ok ({ty := .int,lit,negLit},after) ∧
      (exprInnerAt (d+2) e want).run st = .ok ({ty := .int,lit,negLit},after) ∧
      after.body = st.body ∧ ∀ x, (Check.lookup x).run after =
        .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) := by
  intro after
  obtain ⟨lit,negLit,outer,inner⟩ := (tree.runs loc).1 slots fuel ctx
  have same : after.body = st.body :=
    (frame _ _ _ _).2.2.2.2.trans (local_frame _ _ _).2.2.1
  refine ⟨lit,negLit,outer,inner,same,fun x => ?_⟩
  simp only [Check.lookup,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,same]
  rfl

theorem Test.run (test : Test ns (resolved s h) e w n) (loc : Syntax.Located p e)
    (slots : Lookup.Slots (access h ns) s h id st w) (fuel : 6 * n ≤ d) :
    (exprAt (d+3) e (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st w.types w.names) := by
  cases test with
  | compare sp cmp left right =>
    obtain ⟨l,r⟩ := operands loc
    exact Lookup.compare sp (cmp.imp_right And.left) left.probe right.probe
      (left.runs l).1 (right.runs r).1 slots fuel

theorem Checked.visit (ok : Checked s h ns ss e w) (loc : Syntax.Suffix p ss e)
    (live : Live h id ns sc st) (ready : Ready s h id st w.types) (fuel : 6 * 16 ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey h) st w.types w.names)) := by
  induction ok generalizing st sc p with
  | done test small =>
    have run := test.run loc.nil (live.slots ready) (d := d) (by omega)
    rw [write_under] at run
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b ns ss e u v flat n tree small _ ih =>
    obtain ⟨l,_,_,_,r⟩ := binding_location (b := b) loc
    have fresh : Ready s h id st (v.types ++ u.types) := ready
    obtain ⟨_,_,run,_⟩ := tree.lookups l (live.slots fresh.append.1) (d := d) (by omega) (.inl rfl)
    rw [write_under] at run
    obtain ⟨out,rest⟩ := ih r (live.push _ _ _ _) ((fresh.locals u.names).append.2)
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact visitAt_cons b run rest

variable (f : Sequential.Form)

theorem advance (tree : BlockMath.Tree f.first.value ps qs xs i)
    (more : Tree [f.first.binder.text] f.rest f.test v) (budget : Budget s h)
    (shape : h.2.body = f.body)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st =
        (bodyLoop hs ds).run (finishParams (v.types ++ ps) (v.names ++ xs) id h st) ∧
      LoopReady s id hs (finishParams (v.types ++ ps) (v.names ++ xs) id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨kind,same⟩ := inputs f tree more shape input placed sig
  obtain ⟨label,fields,_⟩ := scalar.layout
  obtain ⟨init,ok,limit⟩ := same label fields
  specialize limit budget
  obtain ⟨bounds,paths⟩ := ranges f tree more shape placed
  obtain ⟨loc,_,_,_,tail⟩ := f.locations shape placed
  let t := enterBody id h st
  have fresh : Ready s h id t (v.types ++ ps) :=
    ⟨⟨scalar.layout,scalar.concrete⟩,fun has => .self has (by simp [t,enterBody,bodyContext,has]),
      bounds.unique,fun w m => ready.fresh (.head _) (bounds.inside w m)⟩
  have live := start h id st
  have slots : Scoped s h id (inScope [] t) ps xs :=
    ⟨under fresh.append.1 _,fun w _ => (live w.2).2 (by simp)⟩
  obtain ⟨_,_,first,_⟩ := (init.runs_both loc).1 (d := 99996) slots (by omega) (.inl rfl)
  rw [write_under] at first
  obtain ⟨out,rest⟩ := ok.visit tail (live.push _ _ _ _) ((fresh.locals xs).append.2)
    (d := 99996) (by decide)
  have checked := Nested.pop (b := f.outer) (visitAt_cons f.first first rest)
  rw [← write_append] at checked
  refine ⟨?_,written_suffix ready bounds.inside paths.1⟩
  have run : (checkBody id h.2).run t =
      .ok ((),write id (headerKey h) t (v.types ++ ps) (v.names ++ xs)) := by
    simp only [checkBody,kind,Check.block,shape,Sequential.Form.body,StateT.run_bind]
    rw [show checkDepth = 99996 + 3 + 1 from rfl,checked]
    rfl
  rw [bodyLoop_cons ready.scope sig hit,run]
  rfl

end Pipeline.Surface.Tr.Fragment.Inner
