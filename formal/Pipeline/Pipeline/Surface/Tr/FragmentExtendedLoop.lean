import Pipeline.Surface.Tr.FragmentAnchored

/-! # Experimental F0019 / #248, composing body cases in source order -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check CoveredBody Witness.Action

/-- Source syntax only. Existing cases and receiver comparisons
can be interleaved in any admitted declaration order. -/
def Extended (h : Header) : Prop :=
  Nonempty (CoveredBody h) ∨ ∃ r, ReceiverLt.Form r h

variable {s : Schema} {id : Nat} {st : St} {h : Header} {hs : List Header}

/-- Each body supplies the translations appropriate to its kind and
arity, at the state after all remaining checks and model writes. -/
structure Translated (h : Header) (id : Nat) (last : St) : Prop where
  action : ∀ next, Shape h id next →
    ∃ t, stepActOf last .int (h.2,0,headerKey h) (env next) next = .ok t
  predicate : h.2.kind = .fn → parameterTypes id h.2 = [.def_ id] →
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t

def Saved (s : Schema) (id : Nat) (h : Header) (mid : St) : Prop :=
  ∀ last, Positions.BodyAt h mid last → NamedLt.Plain last →
    Scalar s id last → Translated h id last

/-- One step needs no assumption on later syntax or incoming diagnostics. -/
theorem Extended.advance (form : Extended h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  rcases form with old | ⟨r,cmp⟩
  · obtain ⟨c⟩ := old
    obtain ⟨loop, tail⟩ := c.advance ready scalar ds
    refine ⟨_, loop, tail, c.restored id st, c.type_units id st, fun _ => c.keeps id st placed, ?_⟩
    intro last atBody plain layout
    refine ⟨?_, covered_predicate ready atBody plain layout⟩
    intro next a
    obtain ⟨_,fields,slot⟩ := layout.layout
    exact step_of_body (h := h) plain
      (a.body_of_reads ready (action_hits a ready atBody) fields plain slot)
  · obtain ⟨loop, tail⟩ := ReceiverLt.advance cmp ready scalar ds
    refine ⟨_, loop, tail, rfl, ?_, fun _ => ReceiverLt.keeps cmp id st placed, ?_⟩
    · cases syn : lawCopy h.1 h.2 <;>
        simp [ReceiverLt.finish, leaveBody, FieldLt.written, saveType, enterBody, syn]
    · intro last atBody plain layout
      refine ⟨?_, fun _ _ => ⟨_, ReceiverLt.translate cmp ready atBody plain layout⟩⟩
      intro next a
      cases a.act.symm.trans (ReceiverLt.inputs cmp placed input sig).fn

/-- Allow recursively nested Boolean equalities in any predicate position. -/
def Branching (h : Header) : Prop :=
  Extended h ∨ ∃ e ps n outer, h.2.body = .mk [] e outer ∧ BoolTree e ps n

/-- Source syntax only, including equalities and conjunctions nested
on either side of one another. -/
def WithFormulas (h : Header) : Prop :=
  Extended h ∨ ∃ e ps qs n outer, h.2.body = .mk [] e outer ∧ BoolFormula e ps qs n

theorem Branching.formulas (form : Branching h) : WithFormulas h := by
  rcases form with old | ⟨e,ps,n,outer,shape,tree⟩
  · exact .inl old
  · exact .inr ⟨e,ps,ps,n,outer,shape,tree.formula⟩

theorem WithFormulas.advance (form : WithFormulas h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  rcases form with prev | ⟨e,ps,qs,n,outer,shape,tree⟩
  · exact prev.advance ready scalar ds
  obtain ⟨placed,input,_⟩ := ready.inputs h (.head _)
  obtain ⟨step,tail⟩ := tree.advance shape ready ds
  refine ⟨_, step, tail, rfl, ?_, ?_, ?_⟩
  · have units := congrArg St.typeUnits (saveBools_frame (enterBody id h st) (headerKey h) ps)
    exact units
  · intro cut late
    have ins := (tree.inside (placed.tail shape)).1
    exact ((Earlier.enter cut id h st).save_bools
      (fun q mem => Nat.le_trans late (ins q mem).1) (headerKey h)).leave
  · intro last atBody plain _
    refine ⟨?_, fun _ arity => tree.predicate ready shape atBody plain arity⟩
    intro next a
    cases a.act.symm.trans (tree.inputs shape input).1

theorem Branching.advance (form : Branching h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.formulas.advance ready scalar ds

/-- Extend the previous syntax family with formulas whose comparisons
can read the state receiver at arbitrary Boolean depth. -/
def WithMixed (h : Header) : Prop :=
  WithFormulas h ∨ ∃ e ps qs n outer, h.2.body = .mk [] e outer ∧ Mixed e ps qs n

def WithParams (h : Header) : Prop :=
  WithFormulas h ∨ ∃ e ps qs xs n outer, h.2.body = .mk [] e outer ∧ ParamFormula e ps qs xs n

theorem WithMixed.params (form : WithMixed h) : WithParams h := by
  rcases form with old | ⟨e,ps,qs,n,outer,shape,tree⟩
  · exact .inl old
  · exact .inr ⟨e,ps,qs,[],n,outer,shape,tree.params⟩

def WithIntegers (h : Header) : Prop :=
  WithFormulas h ∨ ∃ e ps qs xs n outer, h.2.body = .mk [] e outer ∧ NumericFormula e ps qs xs n

def WithArithmetic (h : Header) : Prop :=
  WithFormulas h ∨ ∃ e ps qs xs n outer, h.2.body = .mk [] e outer ∧ ArithFormula e ps qs xs n

def WithGroups (h : Header) : Prop :=
  WithFormulas h ∨ ∃ e ps qs xs n outer, h.2.body = .mk [] e outer ∧ GroupedFormula e ps qs xs n

theorem WithArithmetic.groups (form : WithArithmetic h) : WithGroups h := by
  rcases form with old | ⟨e,ps,qs,xs,n,outer,shape,tree⟩
  · exact .inl old
  · exact .inr ⟨e,ps,qs,xs,n,outer,shape,tree.grouped⟩

theorem WithIntegers.arithmetic (form : WithIntegers h) : WithArithmetic h := by
  rcases form with old | ⟨e,ps,qs,xs,n,outer,shape,tree⟩
  · exact .inl old
  · exact .inr ⟨e,ps,qs,xs,n,outer,shape,tree.arith⟩

theorem WithParams.integers (form : WithParams h) : WithIntegers h := by
  rcases form with old | ⟨e,ps,qs,xs,n,outer,shape,tree⟩
  · exact .inl old
  · exact .inr ⟨e,ps,qs,xs,n,outer,shape,tree.numeric⟩

private theorem units_local (key : String) (st : St) (xs : LocalWrites) :
    (Mixed.locals key st xs).typeUnits = st.typeUnits := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    change (saveLocal (Mixed.locals key st xs) key w.1 w.2).typeUnits = _
    unfold saveLocal
    split <;> exact ih

theorem WithGroups.advance (form : WithGroups h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  rcases form with prev | ⟨e,ps,qs,xs,n,outer,shape,tree⟩
  · exact prev.advance ready scalar ds
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨step,tail⟩ := Mixed.group_advance tree shape ready scalar ds
  have units := (Mixed.frame id (headerKey h)
    (Mixed.locals (headerKey h) (enterBody id h st) xs) ps).2.2.2.1.trans (units_local _ _ _)
  refine ⟨_,step,tail,rfl,units,fun _ => Mixed.group_keeps tree shape placed id st,?_⟩
  intro last atBody plain layout
  refine ⟨?_, fun _ arity => Mixed.group_predicate tree ready shape atBody plain layout arity⟩
  intro next a
  cases a.act.symm.trans (Mixed.group_inputs tree shape input placed sig).1.2.2.1

def WithLets (h : Header) : Prop :=
  WithGroups h ∨ ∃ r : IntLet, ∃ ps qs xs n, h.2.body = r.body ∧ GroupedOperand r.value ps qs xs n

theorem WithLets.advance (form : WithLets h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  rcases form with prev | ⟨r,ps,qs,xs,n,shape,tree⟩
  · exact prev.advance ready scalar ds
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨step,tail⟩ := r.advance tree shape ready scalar ds
  obtain ⟨ranges,paths⟩ := r.ranges tree shape placed
  have units := (Mixed.frame id (headerKey h)
    (Mixed.locals (headerKey h) (enterBody id h st) (r.names ++ xs))
    (r.marks ++ ps)).2.2.2.1.trans (units_local _ _ _)
  refine ⟨_,step,tail,rfl,units,fun _ => Mixed.written_keeps ranges.inside paths.1 id st,?_⟩
  intro last atBody plain layout
  constructor
  · intro next act
    cases act.act.symm.trans (r.inputs tree shape input placed sig).1.2.2.1
  · intro _ arity
    obtain ⟨_,_,ok⟩ := r.predicate tree shape ready atBody plain layout arity
    exact ⟨_,ok⟩

/-- The coverage hypothesis describes syntax, including the two
possible recording orders. The depth bound and each local lookup
follow from independent validity during traversal. -/
def WithTails (h : Header) : Prop :=
  WithLets h ∨ ∃ f : LocalTail.Form, ∃ ps qs xs n w d,
    h.2.body = f.body ∧ GroupedOperand f.value ps qs xs n ∧ LocalTail.Test f.binder.text f.test w d

theorem WithTails.advance (form : WithTails h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  rcases form with prev | ⟨r,ps,qs,xs,n,w,d,shape,tree,test⟩
  · exact prev.advance ready scalar ds
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨step,tail⟩ := r.advance tree test shape ready scalar ds
  obtain ⟨ranges,paths⟩ := r.ranges tree test shape placed
  have units := (Mixed.frame id (headerKey h)
    (Mixed.locals (headerKey h) (enterBody id h st) (w.names ++ xs))
    (w.types ++ ps)).2.2.2.1.trans (units_local _ _ _)
  refine ⟨_,step,tail,rfl,units,fun _ => Mixed.written_keeps ranges.inside paths.1 id st,?_⟩
  intro last atBody plain layout
  constructor
  · intro next act
    cases act.act.symm.trans (r.inputs tree test shape input placed sig).1.2.2.1
  · intro _ arity
    obtain ⟨_,_,_,_,ok⟩ := r.predicate tree test shape ready atBody plain layout arity
    exact ⟨_,ok⟩

/-- No length or name-resolution premise. The sequence case admits
arbitrarily many subsequent lets, including copies and rebinding. -/
def WithSeq (h : Header) : Prop :=
  WithTails h ∨ ∃ f : Sequential.Form, ∃ ps qs xs n w,
    h.2.body = f.body ∧ GroupedOperand f.first.value ps qs xs n ∧
    Sequential.More [f.first.binder.text] f.rest f.test w

def WithFuel (h : Header) : Prop :=
  WithTails h ∨ ∃ f : Sequential.Form, ∃ ps qs xs n w,
    h.2.body = f.body ∧ GroupedOperand f.first.value ps qs xs n ∧
    Sequential.More [f.first.binder.text] f.rest f.test w ∧ f.rest.length ≤ 256

theorem WithSeq.fuel (form : WithSeq h) (budget : Sequential.Budget s h)
    (placed : Syntax.Placed h.2) (input : BodyInput s h) (sig : Signature s h) : WithFuel h := by
  rcases form with prev | ⟨f,ps,qs,xs,n,w,eq,tree,more⟩
  · exact .inl prev
  exact .inr ⟨f,ps,qs,xs,n,w,eq,tree,more,(f.inputs tree more eq input placed sig).2.2.1 budget⟩

theorem WithFuel.advance (form : WithFuel h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  rcases form with prev | ⟨r,ps,qs,xs,n,w,shape,tree,test,len⟩
  · exact prev.advance ready scalar ds
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨step,tail⟩ := r.advance tree test shape ready scalar ds
  obtain ⟨ranges,paths⟩ := r.ranges tree test shape placed
  have units := (Mixed.frame id (headerKey h)
    (Mixed.locals (headerKey h) (enterBody id h st) (w.names ++ xs))
    (w.types ++ ps)).2.2.2.1.trans (units_local _ _ _)
  refine ⟨_,step,tail,rfl,units,fun _ => Mixed.written_keeps ranges.inside paths.1 id st,?_⟩
  intro last atBody plain layout
  constructor
  · intro next act
    cases act.act.symm.trans (r.inputs tree test shape input placed sig).1.2.2.1
  · intro _ arity
    obtain ⟨_,_,_,_,ok⟩ := r.predicate tree test len shape ready atBody plain layout arity
    exact ⟨_,ok⟩

def NestedForm (h : Header) : Prop :=
  ∃ f : Sequential.Form, ∃ ps qs xs n w c,
    h.2.body = f.body ∧ GroupedOperand f.first.value ps qs xs n ∧
    Nested.Tree true [f.first.binder.text] f.rest f.test w c

/-- Syntax only. Nested initializer blocks may read outer integer
bindings, introduce local dependencies and shadow names. -/
def WithNested (h : Header) := WithSeq h ∨ NestedForm h

def NestedFuel (s : Schema) (h : Header) :=
  WithFuel h ∨ NestedForm h ∧ Sequential.Budget s h

/-- First bindings may themselves begin with a block. The original
predicate and action cases remain available in any declaration order. -/
def FirstForm (h : Header) : Prop :=
  ∃ f : Sequential.Form, ∃ u i v c,
    h.2.body = f.body ∧ First.Tree f.first.value u i ∧
    Nested.Tree true [f.first.binder.text] f.rest f.test v c

def WithFirst (h : Header) := WithSeq h ∨ FirstForm h

def FirstFuel (s : Schema) (h : Header) :=
  WithFuel h ∨ FirstForm h ∧ Sequential.Budget s h

theorem NestedForm.first (a : NestedForm h) : FirstForm h := by
  obtain ⟨f,_,_,_,_,_,_,shape,tree,test⟩ := a
  exact ⟨f,_,_,_,_,shape,.base tree,test⟩

theorem WithNested.first (a : WithNested h) : WithFirst h :=
  a.imp_right NestedForm.first

theorem NestedFuel.first (a : NestedFuel s h) : FirstFuel s h :=
  a.imp_right fun ⟨tree,budget⟩ => ⟨tree.first,budget⟩

/-- State-based arithmetic may enter local scopes at any operand. -/
def MathForm (h : Header) : Prop :=
  ∃ f : Sequential.Form, ∃ ps qs xs i v c,
    h.2.body = f.body ∧ BlockMath.Tree f.first.value ps qs xs i ∧
    Nested.Tree true [f.first.binder.text] f.rest f.test v c

def WithMath (h : Header) := WithSeq h ∨ MathForm h

def MathFuel (s : Schema) (h : Header) :=
  WithFuel h ∨ MathForm h ∧ Sequential.Budget s h

theorem FirstForm.math (a : FirstForm h) : MathForm h := by
  obtain ⟨f,_,_,_,_,shape,tree,test⟩ := a
  obtain ⟨_,_,ok⟩ := BlockMath.of_first tree
  exact ⟨f,_,_,_,_,_,_,shape,ok,test⟩

theorem WithFirst.math (a : WithFirst h) : WithMath h :=
  a.imp_right FirstForm.math

theorem FirstFuel.math (a : FirstFuel s h) : MathFuel s h :=
  a.imp_right fun ⟨tree,budget⟩ => ⟨tree.math,budget⟩

theorem MathFuel.advance (form : MathFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  rcases form with prev | ⟨⟨r,ps,qs,xs,i,w,c,shape,tree,test⟩,budget⟩
  · exact prev.advance ready scalar ds
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨step,tail⟩ := BlockMath.advance r tree test budget shape ready scalar ds
  obtain ⟨ranges,paths⟩ := BlockMath.ranges r tree test shape placed
  have units := (Mixed.frame id (headerKey h)
    (Mixed.locals (headerKey h) (enterBody id h st) (w.names ++ xs))
    (w.types ++ ps)).2.2.2.1.trans (units_local _ _ _)
  refine ⟨_,step,tail,rfl,units,fun _ => Mixed.written_keeps ranges.inside paths.1 id st,?_⟩
  intro last atBody plain layout
  constructor
  · intro next act
    cases act.act.symm.trans (BlockMath.inputs r tree test shape input placed sig).1
  · intro _ arity
    obtain ⟨_,_,_,_,ok⟩ := BlockMath.predicate r tree test budget shape ready atBody plain layout arity
    exact ⟨_,ok⟩

theorem FirstFuel.advance (form : FirstFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.math.advance ready scalar ds

theorem NestedFuel.advance (form : NestedFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.first.advance ready scalar ds

theorem WithArithmetic.advance (form : WithArithmetic h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.groups.advance ready scalar ds

theorem WithIntegers.advance (form : WithIntegers h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.arithmetic.advance ready scalar ds

theorem WithParams.advance (form : WithParams h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.integers.advance ready scalar ds

theorem WithMixed.advance (form : WithMixed h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.params.advance ready scalar ds

/-- A comparison can contain scoped values on either side without
binding the comparison operands in the enclosing predicate. -/
def DirectForm (h : Header) : Prop :=
  ∃ e outer, h.2.body = .mk [] e outer ∧ Direct.Predicate e

def WithDirect (h : Header) := WithMath h ∨ DirectForm h

def DirectFuel (s : Schema) (h : Header) :=
  MathFuel s h ∨ DirectForm h ∧ Sequential.Budget s h

theorem DirectFuel.advance (form : DirectFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  rcases form with prev | ⟨⟨e,outer,shape,ps,qs,xs,n,tree⟩,budget⟩
  · exact prev.advance ready scalar ds
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨step,tail⟩ := Direct.advance tree budget shape ready scalar ds
  obtain ⟨ranges,paths⟩ := Direct.ranges tree (placed.tail shape)
  have units := (Mixed.frame id (headerKey h)
    (Mixed.locals (headerKey h) (enterBody id h st) xs) ps).2.2.2.1.trans (units_local _ _ _)
  refine ⟨_,step,tail,rfl,units,fun _ => Mixed.written_keeps ranges.inside paths.1 id st,?_⟩
  intro last atBody plain layout
  refine ⟨?_,fun _ arity => Direct.predicate tree budget ready shape atBody plain layout arity⟩
  intro next act
  cases act.act.symm.trans (Direct.inputs tree shape input placed sig).1

/-- A scoped first initializer followed by mixed local and state operands.
The traces and the fuel index are inferred from the syntax. -/
def ScopeForm (h : Header) : Prop :=
  ∃ f : Sequential.Form, h.2.body = f.body ∧ Direct.Number f.first.value ∧
    ∃ w, Scope.Tree [f.first.binder.text] f.rest f.test w

def WithScope (h : Header) := WithDirect h ∨ ScopeForm h

def ScopeFuel (s : Schema) (h : Header) :=
  DirectFuel s h ∨ ScopeForm h ∧ Sequential.Budget s h

/-- Mixed operands can recursively enter blocks under earlier bindings. -/
def InnerForm (h : Header) : Prop :=
  ∃ f : Sequential.Form, h.2.body = f.body ∧ Direct.Number f.first.value ∧
    ∃ w, Inner.Tree [f.first.binder.text] f.rest f.test w

def WithInner (h : Header) := WithDirect h ∨ InnerForm h

def InnerFuel (s : Schema) (h : Header) :=
  DirectFuel s h ∨ InnerForm h ∧ Sequential.Budget s h

theorem ScopeForm.inner (form : ScopeForm h) : InnerForm h := by
  obtain ⟨f,shape,first,w,tree⟩ := form
  exact ⟨f,shape,first,w,Inner.of_scope tree⟩

theorem WithScope.inner (form : WithScope h) : WithInner h :=
  form.imp_right ScopeForm.inner

theorem ScopeFuel.inner (form : ScopeFuel s h) : InnerFuel s h :=
  form.imp_right fun ⟨tree,budget⟩ => ⟨tree.inner,budget⟩

/-- Inner blocks can contain any number of sequential integer bindings. -/
def ManyForm (h : Header) : Prop :=
  ∃ f : Sequential.Form, h.2.body = f.body ∧ Direct.Number f.first.value ∧
    ∃ w, Many.Tree [f.first.binder.text] f.rest f.test w

def WithMany (h : Header) := WithDirect h ∨ ManyForm h

def ManyFuel (s : Schema) (h : Header) :=
  DirectFuel s h ∨ ManyForm h ∧ Sequential.Budget s h

theorem InnerForm.many (form : InnerForm h) : ManyForm h := by
  obtain ⟨f,shape,first,w,tree⟩ := form
  exact ⟨f,shape,first,w,Many.of_inner tree⟩

theorem WithInner.many (form : WithInner h) : WithMany h :=
  form.imp_right InnerForm.many

theorem InnerFuel.many (form : InnerFuel s h) : ManyFuel s h :=
  form.imp_right fun ⟨tree,budget⟩ => ⟨tree.many,budget⟩

theorem ManyFuel.advance (form : ManyFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  rcases form with prev | ⟨⟨r,shape,⟨ps,qs,xs,i,tree⟩,w,test⟩,budget⟩
  · exact prev.advance ready scalar ds
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨step,tail⟩ := Many.advance r tree test budget shape ready scalar ds
  obtain ⟨ranges,paths⟩ := Many.ranges r tree test shape placed
  have units := (Mixed.frame id (headerKey h)
    (Mixed.locals (headerKey h) (enterBody id h st) (w.names ++ xs))
    (w.types ++ ps)).2.2.2.1.trans (units_local _ _ _)
  refine ⟨_,step,tail,rfl,units,fun _ => Mixed.written_keeps ranges.inside paths.1 id st,?_⟩
  intro last atBody plain layout
  constructor
  · intro next act
    cases act.act.symm.trans (Many.inputs r tree test shape input placed sig).1
  · exact fun _ arity => Many.predicate r tree test budget shape ready atBody plain layout arity

theorem InnerFuel.advance (form : InnerFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.many.advance ready scalar ds

theorem ScopeFuel.advance (form : ScopeFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.inner.advance ready scalar ds

/-- The new alternative requires only syntax, starting with no integer
locals. Keep earlier forms, including the other Boolean connectives. -/
def EntryForm (h : Header) : Prop :=
  ∃ ss e outer, h.2.body = .mk ss e outer ∧ Many.Body [] ss e

def WithEntry (h : Header) := WithMany h ∨ EntryForm h

def EntryFuel (s : Schema) (h : Header) :=
  ManyFuel s h ∨ EntryForm h ∧ Sequential.Budget s h

theorem EntryFuel.advance (form : EntryFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  rcases form with prev | ⟨⟨_,_,_,shape,syntaxOnly⟩,budget⟩
  · exact prev.advance ready scalar ds
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨w,tree⟩ := syntaxOnly.traces shape input
  obtain ⟨step,tail⟩ := tree.advance shape budget ready scalar ds
  obtain ⟨ranges,paths⟩ := tree.bounds shape placed
  have units := (Mixed.frame id (headerKey h)
    (Mixed.locals (headerKey h) (enterBody id h st) w.names)
    w.types).2.2.2.1.trans (units_local _ _ _)
  refine ⟨_,step,tail,rfl,units,fun _ => Mixed.written_keeps ranges.inside paths.1 id st,?_⟩
  intro last atBody plain layout
  constructor
  · intro next act
    cases act.act.symm.trans (tree.entry shape input placed sig).1
  · exact fun _ arity => tree.predicate shape budget ready atBody plain layout arity

def CopyForm (s : Schema) (h : Header) : Prop :=
  ∃ ss e outer, h.2.body = .mk ss e outer ∧ Copy.Body s h [] ss e

def WithCopy (s : Schema) (h : Header) := WithEntry h ∨ CopyForm s h

def CopyFuel (s : Schema) (h : Header) :=
  EntryFuel s h ∨ CopyForm s h ∧ Sequential.Budget s h

def DemandForm (s : Schema) (h : Header) : Prop :=
  ∃ ss e outer, h.2.body = .mk ss e outer ∧ Flow.Body s h [] ss e

def WithDemand (s : Schema) (h : Header) := WithEntry h ∨ DemandForm s h

def DemandFuel (s : Schema) (h : Header) :=
  EntryFuel s h ∨ DemandForm s h ∧ Sequential.Budget s h

theorem CopyForm.demand (form : CopyForm s h) : DemandForm s h := by
  obtain ⟨_,_,_,shape,old⟩ := form
  exact ⟨_,_,_,shape,.old old⟩

theorem WithCopy.demand (form : WithCopy s h) : WithDemand s h :=
  form.imp_right CopyForm.demand

theorem CopyFuel.demand (form : CopyFuel s h) : DemandFuel s h :=
  form.imp_right fun pair => ⟨pair.1.demand,pair.2⟩

def StackForm (s : Schema) (h : Header) : Prop :=
  ∃ ss e outer, h.2.body = .mk ss e outer ∧ Stack.Body s h [] ss e

def WithStack (s : Schema) (h : Header) := WithEntry h ∨ StackForm s h

def StackFuel (s : Schema) (h : Header) :=
  EntryFuel s h ∨ StackForm s h ∧ Sequential.Budget s h

theorem DemandForm.stack (form : DemandForm s h) : StackForm s h := by
  obtain ⟨_,_,_,shape,old⟩ := form
  exact ⟨_,_,_,shape,.old old⟩

theorem WithDemand.stack (form : WithDemand s h) : WithStack s h :=
  form.imp_right DemandForm.stack

theorem DemandFuel.stack (form : DemandFuel s h) : StackFuel s h :=
  form.imp_right fun pair => ⟨pair.1.stack,pair.2⟩

def OperandsForm (s : Schema) (h : Header) : Prop :=
  ∃ ss e outer, h.2.body = .mk ss e outer ∧ Operands.Body s h [] ss e

def WithOperands (s : Schema) (h : Header) := WithEntry h ∨ OperandsForm s h

def OperandsFuel (s : Schema) (h : Header) :=
  EntryFuel s h ∨ OperandsForm s h ∧ Sequential.Budget s h

theorem StackForm.operands (form : StackForm s h) : OperandsForm s h := by
  obtain ⟨_,_,_,shape,old⟩ := form
  exact ⟨_,_,_,shape,.old old⟩

theorem WithStack.operands (form : WithStack s h) : WithOperands s h :=
  form.imp_right StackForm.operands

theorem StackFuel.operands (form : StackFuel s h) : OperandsFuel s h :=
  form.imp_right fun pair => ⟨pair.1.operands,pair.2⟩

def JointForm (s : Schema) (h : Header) : Prop :=
  ∃ ss e outer, h.2.body = .mk ss e outer ∧ Joint.Body s h [] ss e

def WithJoint (s : Schema) (h : Header) := WithEntry h ∨ JointForm s h

def JointFuel (s : Schema) (h : Header) :=
  EntryFuel s h ∨ JointForm s h ∧ Sequential.Budget s h

theorem OperandsForm.joint (form : OperandsForm s h) : JointForm s h := by
  obtain ⟨_,_,_,shape,old⟩ := form
  exact ⟨_,_,_,shape,.old old⟩

theorem WithOperands.joint (form : WithOperands s h) : WithJoint s h :=
  form.imp_right OperandsForm.joint

theorem OperandsFuel.joint (form : OperandsFuel s h) : JointFuel s h :=
  form.imp_right fun pair => ⟨pair.1.joint,pair.2⟩

def WrappedForm (s : Schema) (h : Header) : Prop :=
  ∃ ss e outer, h.2.body = .mk ss e outer ∧ Wrapped.Body s h [] ss e

def WithWrapped (s : Schema) (h : Header) := WithEntry h ∨ WrappedForm s h

def WrappedFuel (s : Schema) (h : Header) :=
  EntryFuel s h ∨ WrappedForm s h ∧ Sequential.Budget s h

theorem JointForm.wrapped (form : JointForm s h) : WrappedForm s h := by
  obtain ⟨_,_,_,shape,old⟩ := form
  exact ⟨_,_,_,shape,.old old⟩

theorem WithJoint.wrapped (form : WithJoint s h) : WithWrapped s h :=
  form.imp_right JointForm.wrapped

theorem JointFuel.wrapped (form : JointFuel s h) : WrappedFuel s h :=
  form.imp_right fun pair => ⟨pair.1.wrapped,pair.2⟩

def GroupedForm (s : Schema) (h : Header) : Prop :=
  ∃ ss e outer, h.2.body = .mk ss e outer ∧ Grouped.Body s h [] ss e

def WithGrouped (s : Schema) (h : Header) := WithEntry h ∨ GroupedForm s h

def GroupedFuel (s : Schema) (h : Header) :=
  EntryFuel s h ∨ GroupedForm s h ∧ Sequential.Budget s h

theorem WrappedForm.grouped (form : WrappedForm s h) : GroupedForm s h := by
  obtain ⟨_,_,_,shape,old⟩ := form
  exact ⟨_,_,_,shape,.old old⟩

theorem WithWrapped.grouped (form : WithWrapped s h) : WithGrouped s h :=
  form.imp_right WrappedForm.grouped

theorem WrappedFuel.grouped (form : WrappedFuel s h) : GroupedFuel s h :=
  form.imp_right fun pair => ⟨pair.1.grouped,pair.2⟩

def AnchoredForm (s : Schema) (h : Header) : Prop :=
  ∃ ss e outer, h.2.body = .mk ss e outer ∧ Anchored.Body s h [] ss e

def WithAnchored (s : Schema) (h : Header) := WithEntry h ∨ AnchoredForm s h

def AnchoredFuel (s : Schema) (h : Header) :=
  EntryFuel s h ∨ AnchoredForm s h ∧ Sequential.Budget s h

theorem GroupedForm.anchored (form : GroupedForm s h) : AnchoredForm s h := by
  obtain ⟨_,_,_,shape,old⟩ := form
  exact ⟨_,_,_,shape,.old old⟩

theorem WithGrouped.anchored (form : WithGrouped s h) : WithAnchored s h :=
  form.imp_right GroupedForm.anchored

theorem GroupedFuel.anchored (form : GroupedFuel s h) : AnchoredFuel s h :=
  form.imp_right fun pair => ⟨pair.1.anchored,pair.2⟩

/-- A derived traversal step. The source judgment never assumes a
checker run. Each producer proves this interface for its own header. -/
def Step (s : Schema) (h : Header) : Prop :=
  ∀ {id st hs}, LoopReady s id (h :: hs) st → Scalar s id st → ∀ ds : List Check.Diag,
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid

theorem step_of_checked {ss e outer w n} (shape : h.2.body = .mk ss e outer)
    (kind : h.2.kind = .fn) (ok : Grouped.Checked s h [] ss e w n) (lim : n ≤ 272) :
    Step s h := by
  intro id st hs ready scalar ds
  have placed := (ready.inputs h (.head _)).1
  obtain ⟨step,tail⟩ := ok.advance shape kind lim ready scalar ds
  obtain ⟨ranges,paths⟩ := ok.bounds shape placed
  have units := (Mixed.frame id (headerKey h)
    (Mixed.locals (headerKey h) (enterBody id h st) w.names)
    w.types).2.2.2.1.trans (units_local _ _ _)
  refine ⟨_,step,tail,rfl,units,fun _ => Mixed.written_keeps ranges.inside paths.1 id st,?_⟩
  intro last atBody plain layout
  constructor
  · intro next act
    cases act.act.symm.trans kind
  · exact fun _ arity => ok.predicate shape lim ready atBody plain layout arity

theorem AnchoredFuel.advance (form : AnchoredFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  rcases form with prev | ⟨⟨_,_,_,shape,syntaxOnly⟩,budget⟩
  · exact prev.advance ready scalar ds
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨kind,provide⟩ := syntaxOnly.entry shape input placed sig
  obtain ⟨label,fields,_⟩ := scalar.layout
  obtain ⟨w,_,ok,lim⟩ := provide label fields
  exact step_of_checked shape kind ok (lim budget) ready scalar ds

theorem AnchoredFuel.toStep (form : AnchoredFuel s h) : Step s h := by
  intro id st hs
  exact form.advance

theorem GroupedFuel.advance (form : GroupedFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.anchored.advance ready scalar ds

theorem WrappedFuel.advance (form : WrappedFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.grouped.advance ready scalar ds

theorem JointFuel.advance (form : JointFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.wrapped.advance ready scalar ds

theorem OperandsFuel.advance (form : OperandsFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.joint.advance ready scalar ds

theorem StackFuel.advance (form : StackFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.operands.advance ready scalar ds

theorem DemandFuel.advance (form : DemandFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.stack.advance ready scalar ds

theorem CopyFuel.advance (form : CopyFuel s h) (ready : LoopReady s id (h :: hs) st)
    (scalar : Scalar s id st) (ds : List Check.Diag) :
    ∃ mid, (bodyLoop (h :: hs) ds).run st = (bodyLoop hs ds).run mid ∧
      LoopReady s id hs mid ∧ mid.synthetic = false ∧ mid.typeUnits = st.typeUnits ∧
      (∀ cut, cut ≤ h.2.span.lo → Earlier cut st mid) ∧ Saved s id h mid := by
  exact form.demand.advance ready scalar ds

/-- Each exit state is preserved up to that declaration's end. Returning
the frame for every earlier cutoff lets the induction reuse the very
same suffix run for both the whole prefix and this declaration. -/
theorem step_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, Step s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  induction hs generalizing st with
  | nil =>
    exact ⟨st, bodyLoop_nil _ _ ready.pending, ready.scope.plain.cur, ordinary, rfl,
      fun cut _ => Earlier.refl cut st, by simp⟩
  | cons h hs ih =>
    obtain ⟨head, rest⟩ := List.forall_mem_cons.mp forms
    obtain ⟨mid,step,tail,mode,units,keep,saved⟩ := head ready scalar ds
    obtain ⟨checked,loop,cur,done,table,frame,sites⟩ :=
      ih tail (scalar.transfer (keep 0 (Nat.zero_le _)).toStable) mode rest
    refine ⟨checked, step.trans loop, cur, done, table.trans units, ?_, ?_⟩
    · intro cut late
      obtain ⟨first, later⟩ := List.forall_mem_cons.mp late
      exact (keep cut first).trans (frame cut later)
    · exact List.forall_mem_cons.mpr
        ⟨⟨mid, frame _ (List.pairwise_cons.mp ready.ordered).1, saved⟩, sites⟩

theorem anchored_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, AnchoredFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact step_loop ready scalar ordinary (fun k mem => (forms k mem).toStep) ds

theorem grouped_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, GroupedFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact anchored_loop ready scalar ordinary (fun k mem => (forms k mem).anchored) ds

theorem wrapped_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, WrappedFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact grouped_loop ready scalar ordinary (fun k mem => (forms k mem).grouped) ds

theorem joint_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, JointFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact wrapped_loop ready scalar ordinary (fun k mem => (forms k mem).wrapped) ds

theorem operands_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, OperandsFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact joint_loop ready scalar ordinary (fun k mem => (forms k mem).joint) ds

theorem stack_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, StackFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact operands_loop ready scalar ordinary (fun k mem => (forms k mem).operands) ds

theorem demand_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, DemandFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact stack_loop ready scalar ordinary (fun k mem => (forms k mem).stack) ds

theorem copy_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, CopyFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact demand_loop ready scalar ordinary (fun k mem => (forms k mem).demand) ds

theorem entry_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, EntryFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact copy_loop ready scalar ordinary (fun k mem => .inl (forms k mem)) ds

theorem many_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, ManyFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact entry_loop ready scalar ordinary (fun k mem => .inl (forms k mem)) ds

theorem inner_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, InnerFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact many_loop ready scalar ordinary (fun k mem => (forms k mem).many) ds

theorem scope_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, ScopeFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact inner_loop ready scalar ordinary (fun k mem => (forms k mem).inner) ds

theorem direct_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, DirectFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact scope_loop ready scalar ordinary (fun k mem => .inl (forms k mem)) ds

theorem math_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, MathFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact direct_loop ready scalar ordinary (fun k mem => .inl (forms k mem)) ds

theorem first_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, FirstFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact math_loop ready scalar ordinary (fun k mem => (forms k mem).math) ds

theorem nested_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, NestedFuel s h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact first_loop ready scalar ordinary (fun k mem => (forms k mem).first) ds

theorem seq_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, WithFuel h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact nested_loop ready scalar ordinary (fun k mem => .inl (forms k mem)) ds

theorem tail_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, WithTails h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact seq_loop ready scalar ordinary (fun k mem => .inl (forms k mem)) ds

theorem let_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, WithLets h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact tail_loop ready scalar ordinary (fun k mem => .inl (forms k mem)) ds

theorem group_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, WithGroups h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact let_loop ready scalar ordinary (fun k mem => .inl (forms k mem)) ds

theorem arith_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, WithArithmetic h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact group_loop ready scalar ordinary (fun k mem => (forms k mem).groups) ds

theorem numeric_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, WithIntegers h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact arith_loop ready scalar ordinary (fun k mem => (forms k mem).arithmetic) ds

theorem param_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, WithParams h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact numeric_loop ready scalar ordinary (fun k mem => (forms k mem).integers) ds

theorem mixed_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, WithMixed h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact param_loop ready scalar ordinary (fun k mem => (forms k mem).params) ds

theorem formula_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, WithFormulas h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact mixed_loop ready scalar ordinary (fun k mem => .inl (forms k mem)) ds

theorem branching_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, Branching h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact formula_loop ready scalar ordinary (fun k mem => (forms k mem).formulas) ds

theorem extended_loop (ready : LoopReady s id hs st) (scalar : Scalar s id st)
    (ordinary : st.synthetic = false) (forms : ∀ h ∈ hs, Extended h) (ds : List Check.Diag) :
    ∃ checked, (bodyLoop hs ds).run st = .ok (ds, checked) ∧
      checked.cur = 0 ∧ checked.synthetic = false ∧ checked.typeUnits = st.typeUnits ∧
      (∀ cut, (∀ h ∈ hs, cut ≤ h.2.span.lo) → Earlier cut st checked) ∧
      ∀ h ∈ hs, ∃ mid, Earlier h.2.span.hi mid checked ∧ Saved s id h mid := by
  exact branching_loop ready scalar ordinary (fun k mem => .inl (forms k mem)) ds

end Pipeline.Surface.Tr.Fragment.Inventory
