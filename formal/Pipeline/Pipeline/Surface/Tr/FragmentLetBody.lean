import Pipeline.Surface.Tr.FragmentLetCheck

/-! # Experimental F0019 / #248, fresh scope for one integer binding -/

namespace Pipeline.Surface.Tr.Fragment.IntLet
open _root_.Surface _root_.Surface.Check Mixed CoveredBody

variable (r : IntLet) {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st : St}
  {ps qs : TypeWrites} {xs : LocalWrites} {n : Nat}

def inScope (sc : List (String × Check.Ty × Check.Opaque)) (st : St) : St :=
  {st with body := {st.body with scopes := sc :: st.body.scopes}}

theorem under (a : Ready s h id st ps) (sc) : Ready s h id (inScope sc st) ps := by
  refine ⟨⟨a.scalar.layout,a.scalar.concrete⟩,?_,a.distinct,?_⟩
  · intro has
    cases a.self has with | self present ty => exact .self present ty
  · intro w m
    obtain ⟨b,c,d,f,g⟩ := a.fresh w m
    exact ⟨b,c,d,f,g⟩

theorem write_under (id key sc st ps xs) :
    write id key (inScope sc st) ps xs = inScope sc (write id key st ps xs) := by
  induction ps with
  | nil =>
    induction xs with
    | nil => rfl
    | cons w xs ih =>
      change saveLocal (write id key (inScope sc st) [] xs) key w.1 w.2 =
        inScope sc (saveLocal (write id key st [] xs) key w.1 w.2)
      rw [ih]
      generalize write id key st [] xs = t
      cases syn : t.synthetic <;> simp [inScope,saveLocal,syn]
  | cons w ps ih =>
    change saveType (write id key (inScope sc st) ps xs) key w.1 _ =
      inScope sc (saveType (write id key st ps xs) key w.1 _)
    rw [ih]
    generalize write id key st ps xs = t
    cases syn : t.synthetic <;> simp [inScope,saveType,syn]

/-- Separate the scope protocol from the particular tail expression.
Only the initializer can resolve the original parameter under shadowing. -/
theorem check_binding {binder : Ident} {lhs pat stmt outer : Span} {value test : SExpr}
    {marks : TypeWrites} {names : LocalWrites} (d : Nat) (fuel : 6 * n ≤ d)
    (init : IntegerRun s h value ps xs n)
    (slots : Scoped s h id st (marks ++ ps) xs)
    (check : ∀ t, Ready s h id t marks →
      let u := inScope [(binder.text,.int,.none)] t
      (exprAt (d+3) test (some .bool)).run u =
        .ok ({ty := .bool},write id (headerKey h) u marks names)) :
    (blockAt (d+4) (.mk [.let_ (.mk (.path ⟨[binder],lhs⟩) pat) none value stmt] test outer)
      (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st (marks ++ ps) (names ++ xs)) := by
  let t := write id (headerKey h) st ps xs
  have pair : Scoped s h id st ps xs ∧ Ready s h id t marks := by
    have all : Scoped s h id st (marks ++ ps) ([] ++ xs) := slots
    exact ⟨all.append.1,all.append.2.1⟩
  have start : Scoped s h id (inScope [] st) ps xs := ⟨under pair.1.1 [],pair.1.2⟩
  obtain ⟨a,b,run,_⟩ := init (d := d) start fuel (.inl rfl)
  rw [write_under] at run
  have tail := check t pair.2
  dsimp only at tail
  rw [write_under] at tail
  have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {t : St} :
      (tryCatch act k).run t = tryCatch (act.run t) (fun diag => (k diag).run t) := rfl
  have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
      (Except.ok x >>= k) = k x := rfl
  dsimp only [t,inScope] at run tail
  rw [blockAt,write_append]
  simp only [scope,enter,leave,StateT.run_bind,StateT.run_modify,pure_bind,catch_run,
    List.forIn_cons,List.forIn_nil,Option.mapM_none,StateT.run_pure,run,ok_bind]
  rw [letPatternAt]
  simp only [List.length_singleton,beq_self_eq_true,↓reduceIte,pathText,List.map_cons,
    List.map_nil,String.intercalate_singleton,Check.bind,StateT.run_modify,pure_bind,
    StateT.run_pure,ok_bind,tail]
  rfl

/-- Evaluate before binding. Only the tail sees the shadowing Int.
The pop restores the caller's scopes and retains both ordered writes. -/
theorem block_ok (d : Nat) (fuel : 6 * n ≤ d + 7)
    (same : r.use.text = r.binder.text)
    (init : IntegerRun s h r.value ps xs n)
    (slots : Scoped s h id st (r.marks ++ ps) xs) :
    (blockAt (d+11) r.body (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st (r.marks ++ ps) (r.names ++ xs)) := by
  apply check_binding (binder := r.binder) (d+7) fuel init slots
  intro t fresh
  have found : r.Found (inScope [(r.binder.text,.int,.none)] t) := by
    simp [Found,inScope,same]
  exact r.check_tail d found (under fresh _)

def finish (ps : TypeWrites) (xs : LocalWrites) (id : Nat) (h : Header) (st : St) : St :=
  finishParams (r.marks ++ ps) (r.names ++ xs) id h st

theorem advance (tree : GroupedOperand r.value ps qs xs n) (shape : h.2.body = r.body)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run (r.finish ps xs id h st) ∧
      LoopReady s id hs (r.finish ps xs id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,small,same⟩ := r.inputs tree shape input placed sig
  obtain ⟨ranges,paths⟩ := r.ranges tree shape placed
  let t := enterBody id h st
  have slots : Scoped s h id t (r.marks ++ ps) xs :=
    ⟨⟨⟨scalar.layout,scalar.concrete⟩,fun has => .self has (by simp [t,enterBody,bodyContext,has]),
      ranges.unique,fun w m => ready.fresh (.head _) (ranges.inside w m)⟩,by
        intro w _ absent x ty pos one eq
        simp [t,enterBody,bodyContext,formalNames,absent,one,eq]⟩
  refine ⟨?_,written_suffix ready ranges.inside paths.1⟩
  have run : (checkBody id h.2).run t =
      .ok ((),write id (headerKey h) t (r.marks ++ ps) (r.names ++ xs)) := by
    simp only [checkBody,a.2.2.1,Check.block,shape,StateT.run_bind]
    rw [show checkDepth = 99989 + 11 from rfl, r.block_ok 99989 (by omega) same
      (grouped_runs tree small (r.locations shape placed).1 a) slots]
    rfl
  rw [bodyLoop_cons ready.scope sig hit,run]
  rfl

end Pipeline.Surface.Tr.Fragment.IntLet
