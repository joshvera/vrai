import Pipeline.Surface.Tr.FragmentDirect

/-! # Experimental F0019 / #248, direct and flattened formula checking -/

namespace Pipeline.Surface.Tr.Fragment.Direct
open _root_.Surface _root_.Surface.Check Mixed CoveredBody
open BoolFormula (equality_of_checks)

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st : St}
  {e : SExpr} {ps qs : TypeWrites} {xs : LocalWrites} {n : Nat} {outer : Span}

theorem context_free (tree : Checked s h e ps qs xs n) {d : Nat} (depth : n ≤ d) (st : St) :
    (needsContextAt d e).run st = .ok (false, st) := by
  induction tree generalizing d with
  | group _ _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d => exact ih (Nat.le_of_succ_le_succ depth)
  | _ => cases d <;> first | contradiction | rfl

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem runs (tree : Checked s h e ps qs xs n) (small : n ≤ 273) :
    ∀ {outer}, Syntax.Located outer e → ParamDirect s h e ps xs n ∧ ParamFlat s h e qs xs n := by
  induction tree with
  | lit b sp =>
    intro outer loc
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel context
    apply Mixed.step slots.cons.1 (by simp) context
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    rfl
  | @test l r _ _ _ _ _ _ _ _ _ sp cmp left right =>
    intro outer loc
    cases l; cases r
    apply terminal (by intro tail; rcases cmp with rfl | rfl <;> rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
    obtain ⟨here,rest⟩ := slots.cons
    exact Mixed.step here (by simp) context (test_of_info sp cmp left.info right.info
      (left.runs_both loc.binary.1).1 (right.runs_both loc.binary.2.1).1 rest (by omega))
  | neg sp _ ih =>
    intro outer loc
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := ⟨d-3, by omega⟩
    obtain ⟨here,rest⟩ := slots.cons
    apply Mixed.step here (by simp) context
    have sub := ((ih (by omega) loc.unary).1 (d := d) rest (by omega) (.inl rfl)).1
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    simp only [Expr.k, show (_root_.Surface.UnaryOp.not == .neg) = false by decide,
      Bool.false_eq_true, ↓reduceIte, StateT.run_bind, sub, ok_bind, expectTy,
      bool_refl.2, isBv]
    rfl
  | group sp outer _ ih =>
    intro _ loc
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4, by omega⟩
    obtain ⟨here,rest⟩ := slots.cons
    apply Mixed.step here (by simp) context
    rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
    simp only [Expr.k]
    exact rest.group outer (fun _ h => ((ih (by omega) loc.group).1 (d := d) h (by omega) context).1)
  | @equal l r ls rs lf rf xs ys a b sp left right il ir =>
    intro outer loc
    cases l; cases r
    apply terminal (by intro tail; rw [chain.go.eq_def] <;> rfl)
    intro st id d want slots fuel context
    obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6, by omega⟩
    obtain ⟨here,rest⟩ := slots.cons
    obtain ⟨sl,sr⟩ := rest.append
    have first := ((il (by omega) loc.binary.1).1 (d := d) sl (by omega) (.inl rfl)).1
    have second := ((ir (by omega) loc.binary.2.1).1 (d := d) sr
      (by omega) (.inr rfl)).2
    apply Mixed.step here (by simp) context
    have run := equality_of_checks sp context (by cases left <;> rfl)
      (context_free left (by unfold checkDepth; omega) st)
      (context_free right (by unfold checkDepth; omega) st) first second
    simpa only [write_append] using run
  | @conj l r _ _ _ _ _ _ _ _ sp left right il ir =>
    intro outer loc
    cases l; cases r
    exact param_conjunction (il (by omega) loc.binary.1).2 (ir (by omega) loc.binary.2.1).1 sp

theorem advance (tree : Tree e ps qs xs n) (budget : Sequential.Budget s h)
    (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (finishParams ps xs id h st) ∧
    LoopReady s id hs (finishParams ps xs id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨kind,provide⟩ := inputs tree shape input placed sig
  obtain ⟨label,fields,_⟩ := scalar.layout
  obtain ⟨ok,bound⟩ := provide label fields
  have small := bound budget
  have loc := placed.tail shape
  obtain ⟨bounds,paths⟩ := ranges tree loc
  let t := enterBody id h st
  have slots : Scoped s h id t ps xs :=
    ⟨⟨⟨scalar.layout,scalar.concrete⟩, fun has => .self has (by simp [t,enterBody,bodyContext,has]),
      bounds.unique,fun w m => ready.fresh (.head _) (bounds.inside w m)⟩,by
        intro w _ absent x ty pos one same
        simp [t,enterBody,bodyContext,formalNames,absent,one,same]⟩
  constructor
  · have run : (checkBody id h.2).run t = .ok ((), write id (headerKey h) t ps xs) := by
      simp only [checkBody, kind, Check.block, shape, StateT.run_bind]
      rw [show checkDepth = 99996 + 3 + 1 from rfl, slots.group outer
        (fun u r => ((runs ok small loc).1 (d := 99996) r (by omega) (.inr rfl)).1)]
      rfl
    rw [bodyLoop_cons ready.scope sig hit, run]
    rfl
  · exact written_suffix ready bounds.inside paths.1

end Pipeline.Surface.Tr.Fragment.Direct
