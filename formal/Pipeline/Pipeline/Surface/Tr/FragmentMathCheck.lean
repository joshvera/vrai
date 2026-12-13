import Pipeline.Surface.Tr.FragmentMath

/-! # Experimental F0019 / #248, checking both traversals of scoped arithmetic -/

namespace Pipeline.Surface.Tr.Fragment.BlockMath
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential CoveredBody
open IntLet (inScope under write_under)

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st : St} {p : Span}
  {e : SExpr} {v : Writes} {i c : Nat} {ps qs : TypeWrites} {xs : LocalWrites}

theorem Typed.info (ok : Typed s h e ps qs xs i) : OperandInfo e xs := by
  cases ok with
  | base tree small _ => exact group_info tree small
  | _ => exact ⟨fun _ => rfl,rfl,fun h => by contradiction⟩

/-- Either operand may contain a block. The direct run accepts an inferred
or contextual integer, and the flattened run works for any pending suffix. -/
theorem Typed.runs_both (ok : Typed s h e ps qs xs i) :
    ∀ {outer}, Syntax.Located outer e →
      IntegerRun s h e ps xs i ∧ ArithFlat s h e qs xs i := by
  induction ok with
  | base tree small input => exact fun loc => grouped_runs_both tree small loc input
  | @block b ss e ps qs xs i v c body sp _ rest ih =>
    intro outer loc
    refine ⟨?_,fun _ same => by contradiction⟩
    intro st id d want slots depth ctx
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
    obtain ⟨_,_,_,_,inside⟩ := loc.suffix
    have sub : IntegerRun s h b.value ps xs i := (ih (binding_at (b := b) inside).1).1
    obtain ⟨here,fresh⟩ := slots.cons
    have start : Scoped s h id (inScope [] st) ps xs :=
      ⟨under fresh.append.1.1 _,fresh.append.1.2⟩
    obtain ⟨_,_,run,_⟩ := sub (d := d) start (by omega) (.inl rfl)
    rw [write_under] at run
    have empty : Nested.Available [] [] st := by simp [Nested.Available]
    obtain ⟨out,tail⟩ := rest.visitAtType fresh.append.2.1 (empty.push _ _ _ _ _) (d := d)
      (by omega) (expected := want) (ctx.imp_right fun eq => ⟨rfl,eq⟩)
    have joined := visitAt_cons b run tail
    rw [← write_append] at joined
    exact ⟨none,none,(Nested.block_runs (b := body) here ctx joined).1⟩
  | @pair l r _ _ _ _ _ _ _ _ _ sp op single left right il ir =>
    intro outer loc
    cases l; cases r
    have a : IntegerRun s h _ _ _ _ := (il loc.binary.1).1
    have b : IntegerRun s h _ _ _ _ := (ir loc.binary.2.1).1
    have x := left.info
    have y := right.info
    exact ⟨arithmetic sp op single x y a b,flat_of_info sp op single x y a b⟩
  | @more l r _ _ _ _ _ _ _ _ _ sp op same left right il ir =>
    intro outer loc
    cases l; cases r
    have flat : ArithFlat s h _ _ _ _ := more_flat sp op same
      (il loc.binary.1).2 (ir loc.binary.2.1).1
    exact ⟨longer sp op same flat,flat⟩

theorem Typed.runs (ok : Typed s h e ps qs xs i) (loc : Syntax.Located p e) :
    First.Runs s h e ⟨ps,xs⟩ (2*i) := by
  intro st id d slots depth
  obtain ⟨a,b,run,_⟩ := (ok.runs_both loc).1 (d := d) slots (by omega) (.inl rfl)
  exact ⟨a,b,run⟩

variable (f : Sequential.Form)

theorem advance (tree : Tree f.first.value ps qs xs i)
    (more : Nested.Tree true [f.first.binder.text] f.rest f.test v c) (budget : Budget s h)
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
  let t := enterBody id h st
  have slots : Scoped s h id t (v.types ++ ps) (v.names ++ xs) :=
    ⟨⟨⟨scalar.layout,scalar.concrete⟩,fun has => .self has (by simp [t,enterBody,bodyContext,has]),
      bounds.unique,fun w m => ready.fresh (.head _) (bounds.inside w m)⟩,by
        intro w _ absent x ty pos one eq
        simp [t,enterBody,bodyContext,formalNames,absent,one,eq]⟩
  refine ⟨?_,written_suffix ready bounds.inside paths.1⟩
  have run : (checkBody id h.2).run t =
      .ok ((),write id (headerKey h) t (v.types ++ ps) (v.names ++ xs)) := by
    simp only [checkBody,kind,Check.block,shape,StateT.run_bind]
    rw [show checkDepth = 99996 + 4 from rfl,
      First.block_ok f (init.runs (f.locations shape placed).1) ok slots (by omega)]
    rfl
  rw [bodyLoop_cons ready.scope sig hit,run]
  rfl

end Pipeline.Surface.Tr.Fragment.BlockMath
