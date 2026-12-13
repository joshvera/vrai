import Pipeline.Surface.Tr.FragmentSeq

/-! # Experimental F0019 / #248, sequential scope and recording -/

namespace Pipeline.Surface.Tr.Fragment.Sequential
open _root_.Surface _root_.Surface.Check Mixed LocalTail CoveredBody
open IntLet (inScope write_under under)

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st : St}
  {ps qs : TypeWrites} {xs : LocalWrites} {n a d : Nat} {w u v : Writes}
  {ss : List SStmt} {e : SExpr} {ns : List String} {p outer : Span}

theorem binding_at {b : Binding} (ok : Syntax.SuffixAt d p (b.stmt :: ss) e) :
    Syntax.Located p b.value ∧ ∃ r, Syntax.Inside p r ∧ b.value.sp.hi ≤ r.lo ∧ Syntax.SuffixAt d r ss e := by
  unfold Binding.stmt at ok
  cases q : b.value
  rw [q] at ok
  exact ok.cons

theorem binding_location {b : Binding} (ok : Syntax.Suffix p (b.stmt :: ss) e) :
    Syntax.Located p b.value ∧ ∃ r, Syntax.Inside p r ∧ b.value.sp.hi ≤ r.lo ∧ Syntax.Suffix r ss e :=
  binding_at ok

theorem widen (fit : Fits p w) (inside : Syntax.Inside outer p) : Fits outer w :=
  ⟨⟨fun a m => inside.trans (fit.1.inside a m),fit.1.unique⟩,
    fun a m => inside.trans (fit.2.1 a m),fit.2.2⟩

theorem More.ranges (more : More ns ss e w) (loc : Syntax.Suffix p ss e) : Fits p w := by
  induction more generalizing p with
  | done _ test => exact widen (test.ranges loc.nil) (within loc.nil)
  | step b _ _ tree _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_location (b := b) loc
    exact (tree.ranges l).1.concat (ih r) (within l) sub sep

variable (f : Form)

theorem Form.locations (shape : h.2.body = f.body) (placed : Syntax.Placed h.2) :
    Syntax.Located h.2.span f.first.value ∧ ∃ r, Syntax.Inside h.2.span r ∧
      f.first.value.sp.hi ≤ r.lo ∧ Syntax.Suffix r f.rest f.test := by
  obtain ⟨p,sub,loc⟩ := placed.suffix shape
  obtain ⟨⟨d,sp,eq,i⟩,r,j,sep,tail⟩ := binding_location (b := f.first) loc
  exact ⟨⟨d,sp,eq,sub.trans i⟩,r,sub.trans j,sep,tail⟩

theorem Form.ranges (tree : GroupedOperand f.first.value ps qs xs a)
    (more : More [f.first.binder.text] f.rest f.test w)
    (shape : h.2.body = f.body) (placed : Syntax.Placed h.2) :
    Range h.2.span (w.types ++ ps) ∧ LocalRange h.2.span (w.names ++ xs) := by
  obtain ⟨loc,r,sub,sep,tail⟩ := f.locations shape placed
  have uses : LocalRange f.first.value.sp xs := by
    cases eq : f.first.value with
    | mk k sp =>
      rw [eq] at tree loc
      exact grouped_locals tree loc.tight
  have start : Fits f.first.value.sp ⟨ps,xs⟩ := ⟨(grouped_positions tree loc).1,uses⟩
  exact start.concat (more.ranges tail) (within loc) sub sep

private def localScope (ns : List String) := ns.map (·,Check.Ty.int,Check.Opaque.none)

private theorem slots (ready : Ready s h id st w.types) (hit : Known ns w) :
    Slots s h id (inScope (localScope ns) st) w := by
  refine ⟨under ready _,?_⟩
  intro p mem
  have found : (localScope ns).lookup p.2 = some (.int,.none) := by
    have m := hit p mem
    clear hit
    induction ns with
    | nil => contradiction
    | cons x ys ih =>
      simp only [localScope,List.map_cons,List.lookup_cons]
      split
      · rfl
      · rename_i ne
        exact ih ((List.mem_cons.mp m).resolve_left (fun e => by simp [e] at ne))
  simp [inScope,found]

/-- The loop inside blockAt for a nonempty original block. Its result
discards literal flags even when the remaining suffix is empty. -/
def visitAt (d : Nat) (want : Option Check.Ty) (ss : List SStmt) (e : SExpr) : Check.M V := do
  for s in ss do
    match s with
    | .require _ sp | .requireLet _ _ sp =>
      err sp "`require` is a guard of an action; a function has no guards"
    | .let_ pat t v _ =>
      let w ← t.mapM (tyAt d)
      let vv ← exprAt d v w
      letPatternAt d pat vv.ty vv.plain
  let v ← exprAt d e want
  return { ty := v.ty, plain := v.plain }

theorem visitAt_cons {want result localNames} (b : Binding) {t : St} {sc lit negLit}
    (init : (exprAt (d+3) b.value none).run (inScope localNames st) =
      .ok ({ty := .int,lit,negLit},inScope localNames t))
    (rest : (visitAt (d+3) want ss e).run (inScope ((b.binder.text,.int,.none) :: localNames) t) =
      .ok ({ty := result},sc)) :
    (visitAt (d+3) want (b.stmt :: ss) e).run (inScope localNames st) = .ok ({ty := result},sc) := by
  have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
      (Except.ok x >>= k) = k x := rfl
  simp only [visitAt,Binding.stmt,List.forIn_cons,StateT.run_bind,Option.mapM_none,StateT.run_pure,
    pure_bind,ok_bind,init]
  rw [letPatternAt]
  simp only [List.length_singleton,beq_self_eq_true,↓reduceIte,pathText,List.map_cons,
    List.map_nil,String.intercalate_singleton,Check.bind,StateT.run_modify,pure_bind]
  exact rest

private abbrev visit (d : Nat) := visitAt d (some .bool)

private theorem step (b : Binding) {t : St} {sc lit negLit}
    (init : (exprAt (d+3) b.value none).run (inScope (localScope ns) st) =
      .ok ({ty := .int,lit,negLit},inScope (localScope ns) t))
    (rest : (visit (d+3) ss e).run (inScope (localScope (b.binder.text :: ns)) t) =
      .ok ({ty := .bool},sc)) :
    (visit (d+3) (b.stmt :: ss) e).run (inScope (localScope ns) st) = .ok ({ty := .bool},sc) :=
  visitAt_cons b init rest

private theorem visit_ok (ok : Resolved ns ss e w) (ready : Ready s h id st w.types)
    (fuel : 6 * 16 ≤ d) :
    ∃ sc, (visit (d+3) ss e).run (inScope (localScope ns) st) =
      .ok ({ty := .bool},inScope sc (write id (headerKey h) st w.types w.names)) := by
  induction ok generalizing st with
  | @done ns x e w n test depth hit =>
    have run := test.run (slots ready hit) (d := d) (by omega)
    rw [write_under] at run
    refine ⟨localScope ns,?_⟩
    simp only [visit,visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b ns ss e u v flat n tree depth hit _ ih =>
    have fresh : Ready s h id st (v.types ++ u.types) := ready
    obtain ⟨_,_,run,_⟩ := tree.runs.1 (slots fresh.append.1 hit) (d := d) (by omega) (.inl rfl)
    rw [write_under] at run
    obtain ⟨sc,rest⟩ := ih ((fresh.locals u.names).append.2)
    refine ⟨sc,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact step b run rest

theorem Form.block_ok (d : Nat) (fuel : 6 * 16 ≤ d) (depth : a ≤ 16)
    (ok : Resolved [f.first.binder.text] f.rest f.test w)
    (init : IntegerRun s h f.first.value ps xs a)
    (fresh : Scoped s h id st (w.types ++ ps) xs) :
    (blockAt (d+4) f.body (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st (w.types ++ ps) (w.names ++ xs)) := by
  have start : Scoped s h id (inScope (localScope []) st) ps xs := by
    have all : Scoped s h id st (w.types ++ ps) ([] ++ xs) := fresh
    exact ⟨under all.append.1.1 _,all.append.1.2⟩
  obtain ⟨_,_,run,_⟩ := init (d := d) start (by omega) (.inl rfl)
  rw [write_under] at run
  obtain ⟨sc,rest⟩ := visit_ok ok ((fresh.1.locals xs).append.2) fuel
  have checked := step f.first run rest
  have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {t : St} :
      (tryCatch act k).run t = tryCatch (act.run t) (fun diag => (k diag).run t) := rfl
  unfold body
  rw [blockAt,write_append]
  change (scope (visit (d+3) (f.first.stmt :: f.rest) f.test)).run st = _
  simp only [scope,enter,leave,StateT.run_bind,StateT.run_modify,pure_bind,catch_run]
  simp only [inScope,localScope,List.map_nil] at checked
  rw [checked]
  rfl

theorem Form.advance (tree : GroupedOperand f.first.value ps qs xs a)
    (more : More [f.first.binder.text] f.rest f.test w)
    (shape : h.2.body = f.body)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st =
        (bodyLoop hs ds).run (finishParams (w.types ++ ps) (w.names ++ xs) id h st) ∧
      LoopReady s id hs (finishParams (w.types ++ ps) (w.names ++ xs) id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,small,_,same⟩ := f.inputs tree more shape input placed sig
  obtain ⟨label,fields,_⟩ := scalar.layout
  specialize same label fields
  obtain ⟨ranges,paths⟩ := f.ranges tree more shape placed
  let t := enterBody id h st
  have slots : Scoped s h id t (w.types ++ ps) xs :=
    ⟨⟨⟨scalar.layout,scalar.concrete⟩,fun has => .self has (by simp [t,enterBody,bodyContext,has]),
      ranges.unique,fun w m => ready.fresh (.head _) (ranges.inside w m)⟩,by
        intro w _ absent x ty pos one eq
        simp [t,enterBody,bodyContext,formalNames,absent,one,eq]⟩
  refine ⟨?_,written_suffix ready ranges.inside paths.1⟩
  have run : (checkBody id h.2).run t =
      .ok ((),write id (headerKey h) t (w.types ++ ps) (w.names ++ xs)) := by
    simp only [checkBody,a.2.2.1,Check.block,shape,StateT.run_bind]
    rw [show checkDepth = 99996 + 4 from rfl, f.block_ok 99996 (by decide) small same
      (grouped_runs tree small (f.locations shape placed).1 a) slots]
    rfl
  rw [bodyLoop_cons ready.scope sig hit,run]
  rfl

end Pipeline.Surface.Tr.Fragment.Sequential
