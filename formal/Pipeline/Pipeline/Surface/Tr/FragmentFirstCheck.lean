import Pipeline.Surface.Tr.FragmentFirst

/-! # Experimental F0019 / #248, first bindings under repeated scope entry -/

namespace Pipeline.Surface.Tr.Fragment.First
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential CoveredBody
open IntLet (inScope under write_under)

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st : St} {p : Span}
  {ss : List SStmt} {e : SExpr} {u v : Writes} {i c d : Nat} {pred : Bool}

/-- A bound on the cost of entering the initializer. The exact result
state records all nested writes and restores the incoming scope stack. -/
def Runs (s : Schema) (h : Header) (e : SExpr) (u : Writes) (i : Nat) : Prop :=
  ∀ {st id d}, Scoped s h id st u.types u.names → 6 * 16 + 4 * i ≤ d →
    ∃ lit negLit, (exprAt (d+3) e none).run st =
      .ok ({ty := .int,lit,negLit},write id (headerKey h) st u.types u.names)

/-- Share the scope protocol between arbitrary integer blocks and the
outer predicate. No parameter lookup is required after the first let. -/
theorem visit (b : Sequential.Binding) (init : Runs s h b.value u i)
    (rest : Nested.Checked pred [b.binder.text] ss e v c)
    (slots : Scoped s h id st (v.types ++ u.types) (v.names ++ u.names))
    (fuel : 6 * 16 + 4 * (i+c) ≤ d) :
    ∃ out, (visitAt (d+3) (Nested.want pred) (b.stmt :: ss) e).run (inScope [] st) =
      .ok ({ty := Nested.resultTy pred},
        inScope out (write id (headerKey h) st (v.types ++ u.types) (v.names ++ u.names))) := by
  have start : Scoped s h id (inScope [] st) u.types u.names :=
    ⟨under slots.append.1.1 _,slots.append.1.2⟩
  obtain ⟨_,_,run⟩ := init (d := d) start (by omega)
  rw [write_under] at run
  have empty : Nested.Available [] [] st := by simp [Nested.Available]
  obtain ⟨out,tail⟩ := rest.visit slots.append.2.1 (empty.push _ _ _ _ _) (d := d) (by omega)
  rw [write_append]
  exact ⟨out,visitAt_cons b run tail⟩

theorem Typed.runs (ok : Typed s h e u i) (loc : Syntax.Located p e) : Runs s h e u i := by
  induction ok generalizing p with
  | base tree small input =>
    intro st id d slots fuel
    obtain ⟨a,b,run,_⟩ := grouped_runs tree small loc input (d := d) slots (by omega) (.inl rfl)
    exact ⟨a,b,run⟩
  | @block b ss e u v i c body sp _ rest ih =>
    intro st id d slots fuel
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
    obtain ⟨_,_,_,_,inside⟩ := loc.suffix
    have sub : Runs s h b.value u i := ih (binding_at (b := b) inside).1
    obtain ⟨_,run⟩ := visit b sub rest slots.cons.2 (d := d) (by omega)
    exact ⟨none,none,Nested.nested_value (u := u.thenWrite v) slots.1 run⟩

/-- Before binding the result, every original lookup is restored.
This also covers an absent name or a parameter shadowed in the block. -/
theorem Typed.initializer (ok : Typed s h e u i) (loc : Syntax.Located p e)
    (slots : Scoped s h id st u.types u.names) (fuel : 6 * 16 + 4 * i ≤ d) :
    let after := write id (headerKey h) st u.types u.names
    (∃ lit negLit, (exprAt (d+3) e none).run st = .ok ({ty := .int,lit,negLit},after)) ∧
      after.body.scopes = st.body.scopes ∧
      ∀ x, (Check.lookup x).run after =
        .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) := by
  intro after
  have same : after.body = st.body :=
    (frame _ _ _ _).2.2.2.2.trans (local_frame _ _ _).2.2.1
  refine ⟨ok.runs loc slots fuel,congrArg Check.Body.scopes same,fun x => ?_⟩
  simp only [Check.lookup,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,same]
  rfl

variable (f : Sequential.Form)

theorem block_ok (init : Runs s h f.first.value u i)
    (rest : Nested.Checked true [f.first.binder.text] f.rest f.test v c)
    (slots : Scoped s h id st (v.types ++ u.types) (v.names ++ u.names))
    (fuel : 6 * 16 + 4 * (i+c) ≤ d) :
    (blockAt (d+4) f.body (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st (v.types ++ u.types) (v.names ++ u.names)) := by
  obtain ⟨_,run⟩ := visit f.first init rest slots fuel
  exact Nested.pop run

theorem advance (tree : Tree f.first.value u i)
    (more : Nested.Tree true [f.first.binder.text] f.rest f.test v c) (budget : Budget s h)
    (shape : h.2.body = f.body)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st =
        (bodyLoop hs ds).run (finishParams (v.types ++ u.types) (v.names ++ u.names) id h st) ∧
      LoopReady s id hs (finishParams (v.types ++ u.types) (v.names ++ u.names) id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨kind,same⟩ := inputs f tree more shape input placed sig
  obtain ⟨label,fields,_⟩ := scalar.layout
  obtain ⟨init,ok,limit⟩ := same label fields
  specialize limit budget
  obtain ⟨bounds,paths⟩ := ranges f tree more shape placed
  let t := enterBody id h st
  have slots : Scoped s h id t (v.types ++ u.types) (v.names ++ u.names) :=
    ⟨⟨⟨scalar.layout,scalar.concrete⟩,fun has => .self has (by simp [t,enterBody,bodyContext,has]),
      bounds.unique,fun w m => ready.fresh (.head _) (bounds.inside w m)⟩,by
        intro w _ absent x ty pos one eq
        simp [t,enterBody,bodyContext,formalNames,absent,one,eq]⟩
  refine ⟨?_,written_suffix ready bounds.inside paths.1⟩
  have run : (checkBody id h.2).run t =
      .ok ((),write id (headerKey h) t (v.types ++ u.types) (v.names ++ u.names)) := by
    simp only [checkBody,kind,Check.block,shape,StateT.run_bind]
    rw [show checkDepth = 99996 + 4 from rfl,
      block_ok f (init.runs (f.locations shape placed).1) ok slots (by omega)]
    rfl
  rw [bodyLoop_cons ready.scope sig hit,run]
  rfl

end Pipeline.Surface.Tr.Fragment.First
