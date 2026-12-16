import Pipeline.Surface.Tr.FragmentScope

/-! # Experimental F0019 / #248, recording local and state reads after a binding -/

namespace Pipeline.Surface.Tr.Fragment.Scope
open _root_.Surface _root_.Surface.Check Mixed LocalTail Sequential CoveredBody
open IntLet (inScope under write_under)

variable {s : Schema} {h : Header} {hs : List Header} {id d n i : Nat} {st : St}
  {ps qs : TypeWrites} {xs : LocalWrites} {w v flat : Writes} {ns : List String}
  {sc : List (String × Check.Ty × Check.Opaque)} {ss : List SStmt} {e : SExpr} {p : Span}

/-- A name may shadow the formal. Only a still visible formal must
resolve to the state. There is no disjointness premise on binders. -/
def access (h : Header) (ns : List String) : Lookup.Requirement := fun id body x =>
  let found := body.scopes.findSome? fun sc => sc.lookup x
  (x ∈ ns → found = some (.int,.none)) ∧
    (x ∉ ns → h.2.selfParam = none → ∀ y ty pos, h.2.params = [.mk y ty pos] →
      x = y.text → found = some (.def_ id,.none))

def Live (h : Header) (id : Nat) (ns : List String) (sc : List (String × Check.Ty × Check.Opaque)) (st : St) :=
  ∀ x, access h ns id (inScope sc st).body x

theorem start (h : Header) (id : Nat) (st : St) : Live h id [] [] (enterBody id h st) := by
  intro x
  refine ⟨by simp,?_⟩
  intro _ absent y ty pos one same
  simp [inScope,enterBody,bodyContext,formalNames,absent,one,same]
  simp [List.findSome?_cons]

theorem Live.push (live : Live h id ns sc st) (x : String) (key ps xs) :
    Live h id (x :: ns) ((x,.int,.none) :: sc) (write id key st ps xs) := by
  intro y
  unfold access inScope write
  rw [(frame _ _ _ _).2.2.2.2,(local_frame _ _ _).2.2.1]
  by_cases same : y = x
  · simp [same]
  · simp only [List.findSome?_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr same,
      List.mem_cons,same,false_or]
    exact live y

theorem Live.slots (live : Live h id ns sc st) (ready : Ready s h id st w.types) :
    Lookup.Slots (access h ns) s h id (inScope sc st) w :=
  ⟨under ready _,fun p _ => live p.2⟩

theorem Number.probe (tree : Number (resolved s h ns) e w flat n) :
    Lookup.Probe (access h ns) e w := by
  intro st id present
  cases tree with
  | use r hit => exact ⟨r.context ((present _ (.head _)).1 hit),rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem Number.runs (tree : Number (resolved s h ns) e w flat n) (loc : Syntax.Located p e) :
    Lookup.Run (access h ns) s h e w n ∧ Lookup.Flat (access h ns) s h e flat n := by
  induction tree with
  | use r hit =>
    refine ⟨?_,fun _ bad => by contradiction⟩
    intro st id d want slots fuel ctx
    obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
    exact ⟨none,none,r.read_int d ((slots.2 _ (.head _)).1 hit) slots.1.cons.1 ctx⟩
  | lit k sp =>
    refine ⟨?_,fun _ bad => by contradiction⟩
    intro st id d want slots fuel ctx
    exact Mixed.number k sp ⟨slots.1,by simp⟩ fuel ctx
  | negative k p sp =>
    refine ⟨?_,fun _ bad => by contradiction⟩
    intro st id d want slots fuel ctx
    exact Mixed.negative k p sp ⟨slots.1,by simp⟩ fuel ctx
  | field ref base f sp hit =>
    refine ⟨?_,fun _ bad => by contradiction⟩
    intro st id d want slots fuel ctx
    exact Mixed.field hit.1 loc
      ⟨slots.1,fun w m => (slots.2 w m).2 (hit.2 w m)⟩ fuel ctx
  | pair sp arith single left right il ir =>
    obtain ⟨l,r⟩ := operands loc
    exact ⟨Lookup.arithmetic sp arith single left.probe right.probe (il l).1 (ir r).1,
      Lookup.first_flat sp arith single left.probe right.probe (il l).1 (ir r).1⟩
  | more sp arith same _ _ il ir =>
    obtain ⟨l,r⟩ := operands loc
    have flat : Lookup.Flat (access h ns) s h _ _ _ := Lookup.more_flat sp arith same (il l).2 (ir r).1
    exact ⟨Lookup.longer sp arith same flat,flat⟩

theorem Test.run (test : Test ns (resolved s h ns) e w n) (loc : Syntax.Located p e)
    (slots : Lookup.Slots (access h ns) s h id st w) (fuel : 6 * n ≤ d) :
    (exprAt (d+3) e (some .bool)).run st =
      .ok ({ty := .bool},write id (headerKey h) st w.types w.names) := by
  cases test with
  | compare sp cmp left right =>
    obtain ⟨l,r⟩ := operands loc
    exact Lookup.compare sp (cmp.imp_right And.left) left.probe right.probe
      (left.runs l).1 (right.runs r).1 slots fuel

theorem Checked.visitDepth {level : Nat} (ok : Checked s h ns ss e w) (loc : Syntax.SuffixAt level p ss e)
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
    obtain ⟨l,_,_,_,r⟩ := binding_at (b := b) loc
    have fresh : Ready s h id st (v.types ++ u.types) := ready
    obtain ⟨_,_,run,_⟩ := (tree.runs l).1 (live.slots fresh.append.1) (d := d) (by omega) (.inl rfl)
    rw [write_under] at run
    obtain ⟨out,rest⟩ := ih r (live.push _ _ _ _) ((fresh.locals u.names).append.2)
    refine ⟨out,?_⟩
    simp only [Writes.thenWrite,write_append]
    exact visitAt_cons b run rest

theorem Checked.visit (ok : Checked s h ns ss e w) (loc : Syntax.Suffix p ss e)
    (live : Live h id ns sc st) (ready : Ready s h id st w.types) (fuel : 6 * 16 ≤ d) :
    ∃ out, (visitAt (d+3) (some .bool) ss e).run (inScope sc st) =
      .ok ({ty := .bool},inScope out (write id (headerKey h) st w.types w.names)) :=
  ok.visitDepth loc live ready fuel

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

end Pipeline.Surface.Tr.Fragment.Scope
