import Pipeline.Surface.Tr.FragmentNested

/-! # Experimental F0019 / #248, popping inner scopes and retaining recordings -/

namespace Pipeline.Surface.Tr.Fragment.Nested
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential CoveredBody
open IntLet (inScope under write_under)

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st : St}
  {ps qs : TypeWrites} {xs : LocalWrites} {c a d : Nat} {w u v : Writes}
  {ss : List SStmt} {e : SExpr} {ns : List String} {p sp : Span} {pred : Bool}

theorem enclose (fit : Fits p w) (sub : Syntax.Inside sp p) (lt : p.hi < sp.hi) :
    Fits sp (w.mark sp .number) := by
  obtain ⟨types,names⟩ := widen fit sub
  refine ⟨⟨List.forall_mem_cons.mpr ⟨?_,types.inside⟩,
    List.pairwise_cons.mpr ⟨?_,types.unique⟩⟩,names⟩
  · exact ⟨Nat.le_refl _,by change sp.lo < sp.hi; obtain ⟨_,_,_⟩ := sub; omega,Nat.le_refl _⟩
  · intro z mem same
    have stop := (fit.1.inside z mem).2.2
    change sp = z.1 at same
    rw [← same] at stop
    omega

theorem Tree.ranges (tree : Tree pred ns ss e w c) (loc : Syntax.SuffixAt d p ss e) :
    Fits p w := by
  induction tree generalizing p d with
  | test _ cmp => exact widen (cmp.ranges loc.nil) (within loc.nil)
  | value _ _ tree => exact widen (tree.ranges loc.nil).1 (within loc.nil)
  | step b _ _ tree _ ih =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    exact (tree.ranges l).1.concat (ih r) (within l) sub sep
  | inner b shape _ _ ii ir =>
    obtain ⟨l,_,sub,sep,r⟩ := binding_at (b := b) loc
    rw [shape] at l sep
    obtain ⟨_,_,inside,lt,body⟩ := l.suffix
    exact (enclose (ii body) inside lt).concat (ir r) l.span sub sep

variable (f : Sequential.Form)

theorem ranges (init : GroupedOperand f.first.value ps qs xs a)
    (tree : Tree true [f.first.binder.text] f.rest f.test w c)
    (shape : h.2.body = f.body) (placed : Syntax.Placed h.2) :
    Range h.2.span (w.types ++ ps) ∧ LocalRange h.2.span (w.names ++ xs) := by
  obtain ⟨loc,r,sub,sep,tail⟩ := f.locations shape placed
  have uses : LocalRange f.first.value.sp xs := by
    cases eq : f.first.value with
    | mk k sp =>
      rw [eq] at init loc
      exact grouped_locals init loc.tight
  have start : Fits f.first.value.sp ⟨ps,xs⟩ := ⟨(grouped_positions init loc).1,uses⟩
  exact start.concat (tree.ranges tail) (within loc) sub sep

variable {sc : List (String × Check.Ty × Check.Opaque)}

/-- A live integer may be in any enclosing scope. The scope at the head
is the only scope that can be extended by the current sequence. -/
def Available (ns : List String) (sc : List (String × Check.Ty × Check.Opaque)) (st : St) :=
  ∀ x ∈ ns, ((sc :: st.body.scopes).findSome? fun names => names.lookup x) = some (.int,.none)

theorem Available.push (live : Available ns sc st) (x : String) (id key ps xs) :
    Available (x :: ns) ((x,.int,.none) :: sc) (write id key st ps xs) := by
  intro y m
  unfold write
  rw [(frame _ _ _ _).2.2.2.2,(local_frame _ _ _).2.2.1]
  by_cases same : y = x
  · simp [same]
  · simp only [List.findSome?_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr same]
    exact live y ((List.mem_cons.mp m).resolve_left same)

theorem Available.enter (live : Available ns sc st) : Available ns [] (inScope sc st) :=
  fun x mem => live x mem

private theorem slots (ready : Ready s h id st w.types) (live : Available ns sc st)
    (hit : Known ns w) : Slots s h id (inScope sc st) w :=
  ⟨under ready _,fun p m => live p.2 (hit p m)⟩

def want (pred : Bool) : Option Check.Ty := if pred then some .bool else none
def resultTy (pred : Bool) : Check.Ty := if pred then .bool else .int

/-- A nonempty block discards literal flags. Popping removes the whole
local scope, leaving the exact state returned by its recording writes. -/
theorem pop {stmt tail b t} {expected : Option Check.Ty} {ty}
    (run : (visitAt d expected (stmt :: ss) tail).run (inScope [] st) =
      .ok ({ty},inScope sc t)) :
    (blockAt (d+1) (.mk (stmt :: ss) tail b) expected).run st = .ok ({ty},t) := by
  have catch_run {act : Check.M V} {k : Check.Diag → Check.M V} {t : St} :
      (tryCatch act k).run t = tryCatch (act.run t) (fun diag => (k diag).run t) := rfl
  rw [blockAt]
  change (scope (visitAt d expected (stmt :: ss) tail)).run st = _
  simp only [scope,enter,leave,StateT.run_bind,StateT.run_modify,pure_bind,catch_run]
  unfold inScope at run
  rw [run]
  rfl

/-- A nonempty integer block returns through either checker entry point.
Only its expression recordings escape, even when the caller supplied Int. -/
theorem block_runs {stmt tail b out expected}
    (here : FreshType (write id (headerKey h) st ps xs) (headerKey h) sp)
    (ctx : expected = none ∨ expected = some Check.Ty.int)
    (run : (visitAt (d+3) expected (stmt :: ss) tail).run (inScope [] st) =
      .ok ({ty := .int},inScope out (write id (headerKey h) st ps xs))) :
    let after := write id (headerKey h) st ((sp,.number) :: ps) xs
    let block := Expr.mk (.block (.mk (stmt :: ss) tail b)) sp
    ((exprAt (d+4+3) block expected).run st = .ok ({ty := .int},after) ∧
      (exprInnerAt (d+4+2) block expected).run st = .ok ({ty := .int},after)) ∧
      after.body.scopes = st.body.scopes ∧
      ∀ x, (Check.lookup x).run after =
        .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) := by
  intro after block
  have same : after.body = st.body :=
    (frame _ _ _ _).2.2.2.2.trans (local_frame _ _ _).2.2.1
  refine ⟨?_,congrArg Check.Body.scopes same,fun x => ?_⟩
  · refine fresh_int_step (d := d+4) (e := block) (lit := none) (negLit := none)
      here (by simp [block,Expr.k]) ctx ?_
    unfold block
    rw [exprBodyAt] <;> try solve | rcases ctx with rfl | rfl <;> simp
    simp only [Expr.k]
    exact pop run
  · simp only [Check.lookup,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,same]
    rfl

theorem nested_value {stmt tail b out}
    (ready : Ready s h id st ((sp,.number) :: u.types))
    (run : (visitAt (d+3) none (stmt :: ss) tail).run (inScope [] st) =
      .ok ({ty := .int},inScope out (write id (headerKey h) st u.types u.names))) :
    (exprAt (d+4+3) (.mk (.block (.mk (stmt :: ss) tail b)) sp) none).run st =
      .ok ({ty := .int},write id (headerKey h) st ((sp,.number) :: u.types) u.names) := by
  exact (block_runs (b := b) (ready.locals u.names).cons.1 (.inl rfl) run).1.1

/-- The inner induction runs on a fresh scope over the old stack.
The continuation reuses the original stack, extended only by b. -/
theorem Checked.visitAtType (ok : Checked pred ns ss e w c) (ready : Ready s h id st w.types)
    (live : Available ns sc st) (fuel : 6 * 16 + 4 * c ≤ d)
    {expected : Option Check.Ty}
    (ctx : expected = want pred ∨ pred = false ∧ expected = some .int) :
    ∃ out, (visitAt (d+3) expected ss e).run (inScope sc st) =
      .ok ({ty := resultTy pred},inScope out (write id (headerKey h) st w.types w.names)) := by
  induction ok generalizing st sc d expected with
  | test cmp depth hit =>
    have eq : expected = want true := ctx.resolve_right (by simp)
    subst expected
    have run := cmp.run (slots ready live hit) (d := d) (by omega)
    rw [write_under] at run
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,show want true = some .bool from rfl,run]
    rfl
  | value tree depth hit =>
    have use : expected = none ∨ expected = some .int := ctx.imp_right And.right
    obtain ⟨_,_,run,_⟩ := tree.runs.1 (slots ready live hit) (d := d) (by omega) use
    rw [write_under] at run
    refine ⟨sc,?_⟩
    simp only [visitAt,List.forIn_nil,pure_bind,StateT.run_bind,run]
    rfl
  | @step b pred ns ss e u v flat n c tree depth hit _ ih =>
    have fresh : Ready s h id st (v.types ++ u.types) := ready
    obtain ⟨_,_,run,_⟩ := tree.runs.1 (slots fresh.append.1 live hit) (d := d) (by omega) (.inl rfl)
    rw [write_under] at run
    obtain ⟨out,rest⟩ := ih ((fresh.locals u.names).append.2) (live.push _ _ _ _ _) (d := d) (by omega) ctx
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact visitAt_cons b run rest
  | @inner b pred ns ss e u v i c stmt more tail block sp shape _ _ ii ir =>
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
    have fresh : Ready s h id st (v.types ++ ((sp,.number) :: u.types)) := ready
    have start := under fresh.append.1 sc
    obtain ⟨_,body⟩ := ii start.cons.2 live.enter (d := d) (by omega) (.inl rfl)
    have run := nested_value (b := block) (u := u) start body
    rw [write_under,← shape] at run
    obtain ⟨out,rest⟩ := ir ((fresh.locals u.names).append.2) (live.push _ _ _ _ _)
      (d := d+4) (by omega) ctx
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,Writes.mark,write_append]
    exact visitAt_cons b run rest

theorem Checked.visit (ok : Checked pred ns ss e w c) (ready : Ready s h id st w.types)
    (live : Available ns sc st) (fuel : 6 * 16 + 4 * c ≤ d) :
    ∃ out, (visitAt (d+3) (want pred) ss e).run (inScope sc st) =
      .ok ({ty := resultTy pred},inScope out (write id (headerKey h) st w.types w.names)) := by
  exact ok.visitAtType ready live fuel (.inl rfl)

/-- Before the enclosing let binds its result, the incoming lookup
is restored for every spelling, including missing names and shadowed
parameters. The expression and all its children remain recorded. -/
theorem Checked.initializer {stmt b}
    (ok : Checked false ns (stmt :: ss) e w c)
    (ready : Ready s h id st ((sp,.number) :: w.types)) (live : Available ns [] st)
    (fuel : 6 * 16 + 4 * c ≤ d) :
    let after := write id (headerKey h) st ((sp,.number) :: w.types) w.names
    (exprAt (d+4+3) (.mk (.block (.mk (stmt :: ss) e b)) sp) none).run st =
      .ok ({ty := .int},after) ∧ after.body.scopes = st.body.scopes ∧
      ∀ x, (Check.lookup x).run after =
        .ok (st.body.scopes.findSome? (fun names => names.lookup x),after) := by
  obtain ⟨_,run⟩ := ok.visit ready.cons.2 live fuel
  have result := block_runs (b := b) (ready.locals w.names).cons.1 (.inl rfl) run
  exact ⟨result.1.1,result.2⟩

theorem block_ok (d : Nat) (fuel : 6 * 16 + 4 * c ≤ d) (depth : a ≤ 16)
    (ok : Checked true [f.first.binder.text] f.rest f.test w c)
    (init : IntegerRun s h f.first.value ps xs a)
    (fresh : Scoped s h id st (w.types ++ ps) xs) :
    (blockAt (d+4) f.body (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st (w.types ++ ps) (w.names ++ xs)) := by
  have start : Scoped s h id (inScope [] st) ps xs := by
    have all : Scoped s h id st (w.types ++ ps) ([] ++ xs) := fresh
    exact ⟨under all.append.1.1 _,all.append.1.2⟩
  obtain ⟨_,_,run,_⟩ := init (d := d) start (by omega) (.inl rfl)
  rw [write_under] at run
  have empty : Available [] [] st := by simp [Available]
  obtain ⟨_,rest⟩ := ok.visit ((fresh.1.locals xs).append.2) (empty.push _ _ _ _ _) fuel
  rw [write_append]
  exact pop (visitAt_cons f.first run rest)

theorem advance (tree : GroupedOperand f.first.value ps qs xs a)
    (more : Tree true [f.first.binder.text] f.rest f.test w c) (budget : Budget s h)
    (shape : h.2.body = f.body)
    (ready : LoopReady s id (h :: hs) st) (scalar : Scalar s id st) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st =
        (bodyLoop hs ds).run (finishParams (w.types ++ ps) (w.names ++ xs) id h st) ∧
      LoopReady s id hs (finishParams (w.types ++ ps) (w.names ++ xs) id h st) := by
  obtain ⟨placed,input,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,small,same⟩ := inputs f tree more shape input placed sig
  obtain ⟨label,fields,_⟩ := scalar.layout
  obtain ⟨ok,limit⟩ := same label fields
  specialize limit budget
  obtain ⟨ranges,paths⟩ := ranges f tree more shape placed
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
    rw [show checkDepth = 99996 + 4 from rfl, block_ok f 99996 (by omega) small ok
      (grouped_runs tree small (f.locations shape placed).1 a) slots]
    rfl
  rw [bodyLoop_cons ready.scope sig hit,run]
  rfl

end Pipeline.Surface.Tr.Fragment.Nested
