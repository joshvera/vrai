import Pipeline.Surface.Tr.Preservation.BlockAt

/-! # Experimental #249, scalar action locations

All locations inside the two-let step body are parameters. Keep the
surrounding declaration and single-token paths. Select the file separately.
No relationship to a particular text or exporter is required.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
open _root_.Surface
open BlockAt (MethodSites Surround Outer)

structure Sites where
  first : Span
  binder : Nat
  base : Span
  field : Nat
  projection : Span
  one : Span
  inner : Span
  two : Span
  total : Span
  second : Span
  shadow : Nat
  literal : Span
  record : Span
  owner : Nat
  label : Nat
  useAt : Nat

namespace Sites
variable (a : Sites)

def part : SExpr :=
  .mk (.binary .add (.mk (.field (.mk .selfValue a.base) (Witness.ident "n" a.field)) a.projection)
    (.mk (.int 1) a.one)) a.inner

def plus : SExpr := .mk (.binary .add a.part (.mk (.int 1) a.two)) a.total

def body (q : Int) : List SStmt := [
  .let_ (.mk (.path (Witness.path "x" a.binder)) ⟨a.binder,a.binder+1⟩) none a.plus a.first,
  .let_ (.mk (.path (Witness.path "x" a.shadow)) ⟨a.shadow,a.shadow+1⟩) none
    (.mk (.int q) a.literal) a.second]

def result : SExpr :=
  .mk (.struct (Witness.path "S" a.owner) []
    [(Witness.ident "n" a.label,some (Witness.ref "x" a.useAt))] none) a.record

def atFile (d : Outer) (o : Nat) (p : Surround) (m : MethodSites) (b : Span) (q : Int) :=
  d.graph (m.ownedDecl o p b (a.body q) a.result)

def atOwner (o : Nat) (p : Surround) (m : MethodSites) (b : Span) (q : Int) :=
  m.owned o p b (a.body q) a.result

def atSites (p : Surround) (m : MethodSites) (b : Span) (q : Int) :=
  m.surrounded p b (a.body q) a.result

def atMethod (m : MethodSites) (b : Span) (q : Int) := m.input b (a.body q) a.result

def atBlock (b : Span) (q : Int) := BlockAt.input b (a.body q) a.result

def input (q : Int) (req : InputFile := .demo) := graphAt req (a.body q) a.result

def readSpan : Span := ⟨a.useAt,a.useAt+1⟩
def paths : LocalWrites := [(a.readSpan,"x")]
def returned : TypeWrites := [(a.record,.state),(a.readSpan,.number)]
def flat : TypeWrites :=
  [(a.two,.number),(a.one,.number),(a.projection,.number),(a.base,.state)]
def totals : TypeWrites := (a.total,.number) :: a.flat
def writes : TypeWrites := (a.returned ++ [(a.literal,.number)]) ++ a.totals

theorem shape : ArithOperand a.plus a.totals a.flat [] 4 :=
  .more _ (.inl rfl) rfl (.pair _ (.inl rfl) rfl (.field .receiver _ _ _) (.lit 1 _)) (.lit 1 _)

structure InRegion (region : Span) : Prop where
  init : Syntax.Located region a.plus
  next : Syntax.Inside region a.literal
  later : a.record.lo < a.readSpan.lo
  types : Mixed.Range region a.writes
  names : Mixed.LocalRange region a.paths

structure Places : Prop where
  init : Syntax.Located ⟨89,233⟩ a.plus
  next : Syntax.Inside ⟨89,233⟩ a.literal
  later : a.record.lo < a.readSpan.lo
  types : Mixed.Range ⟨89,233⟩ a.writes
  names : Mixed.LocalRange ⟨89,233⟩ a.paths

variable {region : Span} {a} {q : Int} {src : Source}

/-- The three regions, including their order, follow from the file walk.
The flattened intermediate has no type write but still needs dispatch. -/
theorem contain_in {p : Span} {d : Nat} (sub : Syntax.Inside region p)
    (seq : Syntax.SuffixAt d p (a.body q) a.result) : a.InRegion region ∧ Syntax.Inside p a.record := by
  unfold body plus at seq
  obtain ⟨first,r,mid,h₁,seq⟩ := seq.cons
  obtain ⟨lit,t,last,h₂,seq⟩ := seq.cons
  have ret := seq.nil
  unfold result Witness.ref at ret
  have sep : a.record.lo < a.readSpan.lo := ret.one_field.2
  have inside : Syntax.Inside a.record a.readSpan := ret.tight.one_field.1
  have final := Mixed.enclose (Mixed.atom inside.2.1 .number) inside (.inl sep) (mark := .state)
  have tail := (Mixed.join .number (Mixed.atom lit.span.2.1 .number) final
    lit.span (last.trans ret.span) (Nat.le_trans h₂ ret.span.1)).2
  have all := (Mixed.join .number (Mixed.operand_positions a.shape first).1 tail first.span mid h₁).2
  obtain ⟨d,u,hit,contained⟩ := first
  refine ⟨?_,mid.trans (last.trans ret.span)⟩
  exact ⟨⟨d,u,hit,sub.trans contained⟩,sub.trans (mid.trans lit.span),sep,
    ⟨fun w mem => sub.trans (all.inside w mem),all.unique⟩,
    List.forall_mem_singleton.mpr (sub.trans (mid.trans (last.trans ret.one_field.1))),
    List.pairwise_singleton _ _⟩

theorem places_file {d o p m b} (wf : wellFormed (a.atFile d o p m b q)) :
    a.InRegion m.extent ∧ m.Between p b ∧ Syntax.Inside b a.record ∧ a.record.hi < b.hi := by
  obtain ⟨order,_,_,_,inside,strict,seq⟩ := MethodSites.placed_file wf
  obtain ⟨ok,ret⟩ := contain_in (order.inside.trans inside) seq
  exact ⟨ok,order,inside.trans ret,Nat.lt_of_le_of_lt ret.2.2 strict⟩

theorem places_owned {o p m b} (wf : wellFormed (a.atOwner o p m b q)) :
    a.InRegion m.extent ∧ m.Between p b ∧ Syntax.Inside b a.record ∧ a.record.hi < b.hi :=
  places_file (d := .standard) (o := o) (p := p) (m := m) (a := a) (b := b) (q := q) wf

theorem places_in {p m b} (wf : wellFormed (a.atSites p m b q)) :
    a.InRegion m.extent ∧ m.Between p b ∧ Syntax.Inside b a.record ∧ a.record.hi < b.hi :=
  places_owned (o := 42) (a := a) (m := m) (p := p) (b := b) (q := q) wf

theorem places_method {m b} (wf : wellFormed (a.atMethod m b q)) :
    a.InRegion m.extent ∧ m.Ordered b ∧ Syntax.Inside b a.record ∧ a.record.hi < b.hi := by
  obtain ⟨loc,o,tail⟩ := places_in (a := a) (p := .standard) (m := m) (b := b) (q := q) wf
  exact ⟨loc,⟨o.afterStart,o.nameInside,o.receiverAfter,o.resultAfter,o.blockAfter,o.inside,o.beforeAllowed⟩,tail⟩

theorem contain {p : Span} {d : Nat} (sub : Syntax.Inside ⟨89,233⟩ p)
    (seq : Syntax.SuffixAt d p (a.body q) a.result) : a.Places ∧ Syntax.Inside p a.record := by
  obtain ⟨h,ret⟩ := contain_in sub seq
  exact ⟨⟨h.init,h.next,h.later,h.types,h.names⟩,ret⟩

theorem places_at {b} (wf : wellFormed (a.atBlock b q)) :
    a.Places ∧ 111 ≤ b.lo ∧ Syntax.Inside ⟨89,233⟩ b ∧
    Syntax.Inside b a.record ∧ a.record.hi < b.hi := by
  obtain ⟨start,sub,_,_,_,inside,strict,seq⟩ := BlockAt.placed wf
  obtain ⟨ok,ret⟩ := contain (sub.trans inside) seq
  exact ⟨ok,start,sub,inside.trans ret,Nat.lt_of_le_of_lt ret.2.2 strict⟩

theorem places {req : InputFile} (wf : wellFormed (a.input q req)) : a.Places := by
  have loc := (places_file (a := a) (q := q) (d := { Outer.standard with selection := req })
    (o := 42) (p := .standard) (m := .standard) (b := ⟨112,233⟩) wf).1
  exact ⟨loc.init,loc.next,loc.later,loc.types,loc.names⟩

open _root_.Surface.Check
open Mixed (write save)
open IntLet (inScope)
variable {s : Schema} {h : Header} {id : Nat} {st : St}

private theorem init_run (loc : a.InRegion region) (self : h.2.selfParam.isSome = true)
    (fields : s.fields = [("n",.int)]) : Mixed.IntegerRun s h a.plus a.totals [] 4 := by
  have sep := loc.init.binary.1.binary.1.projection.2
  have first : Mixed.ArithFlat s h a.part a.flat.tail [] 3 :=
    Recording.field_add_flat a.base a.projection a.inner (Witness.ident "n" a.field)
      self fields sep (Mixed.number 1 a.one)
  intro st id d want
  exact Mixed.longer a.total (.inl rfl) rfl
    (Mixed.more_flat (op := .add) a.total (.inl rfl) rfl first (Mixed.number 1 a.two))

private theorem finish (loc : a.InRegion region) (d : Nat)
    (x : (st.body.scopes.findSome? fun sc => sc.lookup "x") = some (.int,.none))
    (slots : Recording.Slots s h id st a.returned) :
    (stepAt (d+9) a.result (.def_ id)).run st =
      .ok ((),write id (headerKey h) st a.returned a.paths) := by
  let r : IntRecord := ⟨Witness.ident "S" a.owner, (Witness.path "S" a.owner).span,
    Witness.ident "n" a.label, 0, a.readSpan, a.record⟩
  have f := slots.ready.fresh
  have run := r.local_expr_ok d (Witness.ident "x" a.useAt) a.readSpan
    (id := id) slots.plain slots.owner (slots.ready.scalar.slot slots.fields) x
    (f _ (.tail _ (.head _))) (f _ (.head _)) loc.later
  change (stepAt (d+9) (r.localTerm (Witness.ident "x" a.useAt) a.readSpan) (.def_ id)).run st = _
  rw [stepAt]
  simp only [IntRecord.localTerm,Expr.k] at run ⊢
  rw [actionCallAt]
  simp only [Expr.k,StateT.run_bind,StateT.run_pure,pure_bind,run,Recording.ok_bind]
  cases syn : st.synthetic <;>
    simp [r,IntRecord.written,write,save,Mixed.locals,returned,paths,saveType,saveLocal,syn] <;> rfl

theorem recordings_in (loc : a.InRegion region) (d : Nat) (outer : Span)
    (slots : Recording.Slots s h id st a.writes) (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (d+29) (.mk (a.body q) a.result outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st a.writes a.paths) := by
  obtain ⟨before,rest⟩ := slots.split
  obtain ⟨mid,last⟩ := rest.split
  have fst := Recording.bind_int (Witness.ident "x" a.binder) ⟨a.binder,a.binder+1⟩
    ⟨a.binder,a.binder+1⟩ a.first [] (d+24) a.shape (init_run loc self slots.fields) before (by omega)
  have snd := Recording.bind_int (Witness.ident "x" a.shadow) ⟨a.shadow,a.shadow+1⟩
    ⟨a.shadow,a.shadow+1⟩ a.second [("x",.int,.none)] (d+24)
    (.lit q a.literal) (Mixed.number q a.literal) mid (by omega)
  have endAt := finish loc (d+19) rfl (last.withFrame [("x",.int,.none),("x",.int,.none)])
  rw [Recording.write_scope] at endAt
  rw [stepBlockAt,arm_scope]
  unfold inScope at fst snd endAt
  simp only [body,List.forIn_cons,List.forIn_nil,StateT.run_bind,StateT.run_pure]
  erw [fst]
  simp only [StateT.run_bind,StateT.run_pure,Recording.ok_bind,pure_bind]
  erw [snd]
  simp only [StateT.run_pure,Recording.ok_bind,pure_bind]
  erw [endAt]
  rw [writes,show a.paths = (a.paths ++ []) ++ [] by simp,Mixed.write_append,Mixed.write_append]
  rfl

theorem recordings (loc : a.Places) (d : Nat) (outer : Span)
    (slots : Recording.Slots s h id st a.writes) (self : h.2.selfParam.isSome = true) :
    (stepBlockAt (d+29) (.mk (a.body q) a.result outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st a.writes a.paths) :=
  recordings_in (region := ⟨89,233⟩) ⟨loc.init,loc.next,loc.later,loc.types,loc.names⟩ d outer slots self

end Sites
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
