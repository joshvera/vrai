import Pipeline.Surface.Tr.FragmentTypedAtom

/-! # Experimental F0019 / #248, the actual checker loop under a typed prefix -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain
open _root_.Surface _root_.Surface.Check Syntax Variant
open Sequential (visitAt binding_at)
open IntLet (inScope)

abbrev Finish := List Mark → St → St

/-- One source mark for each initializer. The terminal orders its own
writes, including any sibling reversal and enclosing type recording. -/
def applyPrefix (base : St) (h : Header) (endpt : Finish) (ss : List SStmt)
    (ps : List Mark) (st : St) :=
  endpt (ps.drop ss.length) (replay base h (ps.take ss.length) st)

def Root (h : Header) (sp : Span) (ty : Check.Ty) (t : St) :=
  ∀ cx : Cx, cx.key = headerKey h → {cx with st := t}.tyAtRec 0 sp = some ty

def Terminal (base : St) (s : Schema) (h : Header) (o : String) (K : End) (e : SExpr)
    (want : Option Check.Ty) (result : Check.Ty) (endpt : Finish) :=
  ∀ {ρ ps n p st d}, K ρ ps n → Located p e → Context base s h ρ e.sp st → 6*n ≤ d →
    (exprAt (d+7) e want).run st = .ok ({ty := result},endpt ps st) ∧
    Owner base o ∧ Root h e.sp result (endpt ps st) ∧ Output base s h e.sp st (endpt ps st) ps

structure Framed (endpt : Finish) : Prop where
  scope : ∀ ps sc st, endpt ps (inScope sc st) = inScope sc (endpt ps st)
  body : ∀ ps st, (endpt ps st).body = st.body

variable {base st t : St} {p : Span} {s : Schema} {h : Header} {ρ : Env}
  {sc : List (String × Check.Ty × Check.Opaque)} {ps : List Mark} {o : String}
  {k n d : Nat} {K : End} {ss : List SStmt} {e : SExpr}
  {want : Option Check.Ty} {result : Check.Ty} {endpt : Finish}

theorem framed (base h) : Framed (replay base h) := by
  refine ⟨replay_scope base h,?_⟩
  intro ps st
  unfold replay
  induction ps generalizing st with
  | nil => rfl
  | cons m ps ih =>
    rw [List.foldl_cons,ih]
    cases m <;> cases syn : st.synthetic <;>
      simp [put,TagLet.write,written,note,saveLocal,saveType,syn]

theorem visit_literal_cons {ty out lit negLit} (b : Sequential.Binding)
    (init : (exprAt (d+3) b.value none).run (inScope sc st) =
      .ok ({ty,lit,negLit},inScope sc t))
    (rest : (visitAt (d+3) want ss e).run (inScope ((b.binder.text,ty,.none) :: sc) t) =
      .ok ({ty := result},out)) :
    (visitAt (d+3) want (b.stmt :: ss) e).run (inScope sc st) = .ok ({ty := result},out) := by
  have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
      (Except.ok x >>= k) = k x := rfl
  simp only [visitAt,Sequential.Binding.stmt,List.forIn_cons,StateT.run_bind,Option.mapM_none,
    StateT.run_pure,pure_bind,ok_bind,init]
  rw [letPatternAt]
  simp only [List.length_singleton,beq_self_eq_true,↓reduceIte,pathText,List.map_cons,
    List.map_nil,String.intercalate_singleton,Check.bind,StateT.run_modify,pure_bind]
  exact rest

theorem visit_cons {ty out} (b : Sequential.Binding)
    (init : (exprAt (d+3) b.value none).run (inScope sc st) =
      .ok ({ty},inScope sc t))
    (rest : (visitAt (d+3) want ss e).run (inScope ((b.binder.text,ty,.none) :: sc) t) =
      .ok ({ty := result},out)) :
    (visitAt (d+3) want (b.stmt :: ss) e).run (inScope sc st) = .ok ({ty := result},out) :=
  visit_literal_cons b init rest

/-- The initializer runs before extending the nearest scope. The active
scope is factored out of the exact state replay at every induction step. -/
theorem Chain.visit (chain : Chain s K ρ ss ps n) (loc : SuffixAt k p ss e)
    (a : Context base s h ρ p (inScope sc st)) (fuel : 6*n ≤ d)
    (laws : Framed endpt) (tail : Terminal base s h o K e want result endpt) :
    let t := applyPrefix base h endpt ss ps st
    ∃ out, (visitAt (d+7) want ss e).run (inScope sc st) = .ok ({ty := result},inScope out t) ∧
      (ss = [] → (exprAt (d+7) e want).run (inScope sc st) = .ok ({ty := result},inScope out t)) ∧
      Owner base o ∧ Root h e.sp result t ∧ Output base s h p st t ps := by
  induction chain generalizing p sc st with
  | @done ρ n ps endpoint =>
    have sub := Mixed.within loc.nil
    obtain ⟨run,own,root,ok⟩ := tail endpoint loc.nil (a.restrict sub) fuel
    rw [laws.scope] at run root ok
    refine ⟨sc,?_,fun _ => run,own,root,(ok.strip (laws.body ps st)).widen sub⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b ρ n w m ps ss name init rest ih =>
    obtain ⟨first,q,sub,sep,later⟩ := binding_at (b := b) loc
    have x := Mixed.within first
    have apart : Variant.Apart b.value.sp q := by intro _ i j; unfold Inside at *; omega
    obtain ⟨entries,own,ok⟩ := init.run first (a.restrict x) d
    have under : put base h (inScope sc st) m = inScope sc (put base h st m) :=
      replay_scope base h [m] sc st
    rw [under] at entries ok
    have next := ((a.restrict sub).after ok (fun _ i j => apart _ j i)).push b.binder.text own
    obtain ⟨out,run,_,owner,root,done⟩ := ih later next (by omega)
    have written := ok.strip ((framed base h).body [m] st)
    exact ⟨out,visit_cons b entries.1 run,by simp,owner,root,written.join done x sub apart⟩

theorem Chain.block (chain : Chain s K ρ ss ps n) (loc : SuffixAt k p ss e)
    (a : Context base s h ρ p st) (fuel : 6*n ≤ d)
    (laws : Framed endpt) (tail : Terminal base s h o K e want result endpt) (outer : Span) :
    let t := applyPrefix base h endpt ss ps st
    (blockAt (d+8) (.mk ss e outer) want).run st = .ok ({ty := result},t) ∧
      Owner base o ∧ Root h e.sp result t ∧ Output base s h p st t ps := by
  obtain ⟨out,run,empty,keep⟩ := chain.visit loc a.scope fuel laws tail
  refine ⟨?_,keep⟩
  cases ss with
  | cons => exact Nested.pop run
  | nil =>
    have last := empty rfl
    have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {z : St} :
        (tryCatch act k).run z = tryCatch (act.run z) (fun diag => (k diag).run z) := rfl
    unfold inScope at last
    rw [blockAt]
    simp only [scope,Check.enter,leave,StateT.run_bind,StateT.run_modify,pure_bind,catch_run,
      List.forIn_nil,StateT.run_pure]
    rw [last]
    rfl

end Pipeline.Surface.Tr.Fragment.TypedChain
