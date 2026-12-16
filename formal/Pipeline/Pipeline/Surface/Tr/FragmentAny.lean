import Pipeline.Surface.Tr.FragmentReuse

/-! Experimental F0019 / #248. A binder-free choice returns constructed
states directly. The surrounding block needs neither a projection nor a
self tail. The other selected declarations retain their existing rules. -/

namespace Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
open _root_.Surface _root_.Surface.Check TypedTLA Mixed CoveredBody Variant Inventory TypedChain
open IntLet (inScope under write_under)
open Witness.Action (context context_frame FieldLayout)

variable {s : Schema} {h : Header} {id : Nat} {st : St}
  {rs : List IntRecord} {g : Graph} {m : String} {src : Source} {sp outer : Span}

def choice (rs : List IntRecord) (p : Span) : SExpr :=
  .mk (.any [] (.arms (rs.map IntRecord.term))) p

/-- Only source coordinates. The independent reader checks the arm
count, the literal bounds, and the state and field names. -/
structure Sites (p : Span) (rs : List IntRecord) : Prop where
  withinArm : ∀ r ∈ rs, Syntax.Inside p r.outer ∧ Syntax.Inside r.outer r.inner ∧
    r.outer.lo < r.inner.lo
  order : rs.Pairwise (fun a b => a.outer.hi ≤ b.outer.lo)

/-- Mixed.write folds from the right. The first arm writes its literal
before its root and before all later arms. -/
def marks : List IntRecord → TypeWrites
  | [] => []
  | r :: rest => marks rest ++ [(r.outer,.state),(r.inner,.number)]

private theorem Sites.tail {r} (sites : Sites sp (r :: rs)) : Sites sp rs :=
  ⟨(List.forall_mem_cons.mp sites.withinArm).2,(List.pairwise_cons.mp sites.order).2⟩

private theorem Sites.head {r} (sites : Sites sp (r :: rs)) :
    Mixed.Range r.outer [(r.outer,.state),(r.inner,.number)] := by
  obtain ⟨_,sub,sep⟩ := sites.withinArm r (.head _)
  exact Mixed.enclose (Mixed.atom sub.2.1 .number) sub (.inl sep)

private theorem Sites.range (sites : Sites sp rs) : Mixed.Range sp (marks rs) := by
  induction rs generalizing sp with
  | nil => exact ⟨by simp [marks],by simp [marks,Mixed.Distinct]⟩
  | cons r rs ih =>
    have rest := sites.tail
    have bound := (sites.withinArm r (.head _)).1
    have head := sites.head
    have narrow : Sites ⟨r.outer.hi,sp.hi⟩ rs := by
      refine ⟨?_,rest.order⟩
      intro a ha
      obtain ⟨i,j,k⟩ := rest.withinArm a ha
      exact ⟨⟨(List.pairwise_cons.mp sites.order).1 a ha,i.2⟩,j,k⟩
    have tail := ih narrow
    rw [marks]
    refine ⟨List.forall_mem_append.mpr ⟨?_,fun w hw => bound.trans (head.inside w hw)⟩,
      List.pairwise_append.mpr ⟨tail.unique,head.unique,?_⟩⟩
    · intro w hw
      have a := tail.inside w hw
      exact ⟨Nat.le_trans (Nat.le_trans bound.1 (Nat.le_of_lt bound.2.1)) a.1,a.2⟩
    · intro w hw v hv eq
      have lo : r.outer.hi ≤ w.1.lo := (tail.inside w hw).1
      obtain ⟨_,len,hi⟩ := head.inside v hv
      rw [eq] at lo
      omega

private def Matches (s : Schema) (h : Header) (r : IntRecord) : Prop :=
  (if r.owner.text = "Self" then h.1.isSome = true else r.owner.text = s.state) ∧
    s.fields = [(r.field.text,.int)]

private theorem guarded {b : Bool} {u} (h : (guard b : Option Unit) = some u) : b = true := by
  unfold guard at h
  split at h <;> first | assumption | contradiction

-- The child is visited one level below the choice. Invert its own
-- record check, without assuming a separate body check at depth 16.
private theorem arm_input {ρ : Fragment.Env} {r : IntRecord} {v}
    (run : Fragment.expr s h.1.isSome 15 ρ true (some .state) r.term = some v) :
    Matches s h r := by
  rw [IntRecord.term, Fragment.expr] at run
  simp only [Fragment.record, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at run
  obtain ⟨n, name, _, own, _, count, _, values, _⟩ := run
  unfold Matches
  simp only [Fragment.one, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at name
  obtain ⟨_, _, rfl⟩ := name
  constructor
  · have test := guarded own
    split <;> rename_i cond <;> simpa [cond] using test
  have size := (Bool.and_eq_true_iff.mp (guarded count)).1
  simp only [List.length_cons, List.length_nil, beq_iff_eq] at size
  obtain ⟨⟨x, ty⟩, eq⟩ := List.length_eq_one_iff.mp size.symm
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at values
  obtain ⟨_, ⟨a, hit, v, sub, _, same, _⟩, _⟩ := values
  rw [Fragment.expr] at sub
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at sub
  obtain ⟨_, _, rfl⟩ := sub
  rw [eq, List.lookup_cons] at hit
  split at hit
  · rename_i key
    cases hit
    cases ty <;> try contradiction
    simp_all only [beq_iff_eq]
  · contradiction

private theorem inputs (input : BodyInput s h)
    (shape : h.2.body = .mk [] (choice rs sp) outer) :
    ∀ r ∈ rs, Matches s h r := by
  obtain ⟨_,run,_⟩ := input
  simp only [shape,choice,Fragment.block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some] at run
  rw [Fragment.expr] at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,⟨_,_,_,visits,_⟩,_⟩ := run
  intro r mem
  obtain ⟨_,hit⟩ := each_success visits r.term (List.mem_map_of_mem mem)
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
  obtain ⟨_,child,_⟩ := hit
  exact arm_input child

private theorem ok_bind {α β : Type} {x : α} {f : α → Except Check.Diag β} :
    (Except.ok x >>= f) = f x := rfl

private theorem visit (d : Nat) (r : IntRecord)
    (slots : Mixed.Ready s h id st [(r.outer,.state),(r.inner,.number)])
    (plain : PlainScope st) (owner : st.body.owner = receiver id h.1.isSome)
    (hit : st.names.get? s.state = some (.def_ id))
    (info : Matches s h r) (sep : r.outer.lo < r.inner.lo) :
    (stepBranchAt (d+10) r.term (.def_ id)).run st =
      .ok ((),write id (headerKey h) st [(r.outer,.state),(r.inner,.number)] []) := by
  obtain ⟨key,fields⟩ := info
  have found : r.Resolves id st := by
    unfold IntRecord.Resolves
    split at key
    · rename_i yes
      simp only [ite_eq_left yes,owner,receiver,key,↓reduceIte]
    · rename_i no
      rw [ite_eq_right no,key,hit]
  have run := r.expr_ok (d+1) (key := headerKey h) (name := s.state) plain found (slots.scalar.slot fields)
    (slots.fresh _ (.tail _ (.head _))) (slots.fresh _ (.head _)) sep
  rw [stepBranchAt]
  simp only [IntRecord.term,Expr.k] at run ⊢
  rw [stepAt]
  simp only [Expr.k]
  rw [actionCallAt]
  simp only [Expr.k,StateT.run_bind,StateT.run_pure,pure_bind,run,ok_bind]
  rfl

private def walk (id : Nat) (es : List SExpr) : Check.M Unit := do
  for e in es do stepBranchAt 99998 e (.def_ id)

private theorem walk_cons {e es t u}
    (first : (stepBranchAt 99998 e (.def_ id)).run st = .ok ((),t))
    (rest : (walk id es).run t = .ok ((),u)) :
    (walk id (e::es)).run st = .ok ((),u) := by
  simp only [walk,List.forIn_cons,StateT.run_bind,first,ok_bind,StateT.run_pure,pure_bind] at rest ⊢
  exact rest

private theorem walk_run (sites : Sites sp rs) (info : ∀ r ∈ rs, Matches s h r)
    (slots : Mixed.Ready s h id st (marks rs))
    (plain : PlainScope st) (owner : st.body.owner = receiver id h.1.isSome)
    (hit : st.names.get? s.state = some (.def_ id)) :
    (walk id (rs.map IntRecord.term)).run st = .ok ((),write id (headerKey h) st (marks rs) []) := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih =>
    rw [marks] at slots
    obtain ⟨now,later⟩ := slots.append
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp info
    have first := visit 99988 r now plain owner hit a (sites.withinArm r (.head _)).2.2
    have frame := Variant.write_frame sites.head.inside (xs := []) (by simp) st id (headerKey h)
    let t := write id (headerKey h) st [(r.outer,.state),(r.inner,.number)] []
    have app : write id (headerKey h) st (marks (r::rs)) [] =
        write id (headerKey h) t (marks rs) [] :=
      write_append (ps := [(r.outer,.state),(r.inner,.number)]) (qs := marks rs)
        (xs := []) (ys := []) (st := st) (key := headerKey h) (id := id)
    rw [List.map_cons,app]
    apply walk_cons first
    exact ih (st := t) sites.tail b later (Annotated.scope_write plain id (headerKey h)
      [(r.outer,.state),(r.inner,.number)] [])
      (by unfold t; rw [frame.body,owner]) (by unfold t; rw [frame.names,hit])

private theorem no_binders (d : Nat) (t : St) :
    (bindersAt (d+1) [] false).run t = .ok (([],[]),t) := by
  rw [bindersAt]
  simp only [List.forIn_nil,StateT.run_pure,pure_bind]
  rfl

private theorem checked_choice (sites : Sites sp rs) (info : ∀ r ∈ rs, Matches s h r)
    (slots : Mixed.Ready s h id st (marks rs))
    (plain : PlainScope st) (owner : st.body.owner = receiver id h.1.isSome)
    (hit : st.names.get? s.state = some (.def_ id)) :
    (Check.stepBlock (.mk [] (choice rs sp) outer) (.def_ id)).run st =
      .ok ((),write id (headerKey h) st (marks rs) []) := by
  have inside := walk_run sites info (under (under slots []) [])
    ⟨plain.cur,plain.root,plain.subs,plain.structs,plain.types⟩ owner hit
  rw [write_under,write_under] at inside
  have step : (stepAt 99999 (choice rs sp) (.def_ id)).run (inScope [] st) =
      .ok ((),inScope [] (write id (headerKey h) st (marks rs) [])) := by
    unfold choice
    rw [stepAt]
    simp only [Expr.k]
    rw [arm_scope]
    have nested :
        (do let _ ← bindersAt 99998 [] false
            walk id (rs.map IntRecord.term) : Check.M Unit).run (inScope [] (inScope [] st)) =
          .ok ((),inScope [] (inScope [] (write id (headerKey h) st (marks rs) []))) := by
      rw [StateT.run_bind,no_binders 99997,ok_bind]
      exact inside
    change ((do let _ ← bindersAt 99998 [] false
                walk id (rs.map IntRecord.term) : Check.M Unit).run
              (inScope [] (inScope [] st))).map _ = _
    rw [nested]
    rfl
  rw [Check.stepBlock,show checkDepth = 99999+1 from rfl,stepBlockAt,arm_scope]
  simp only [List.forIn_nil,pure_bind]
  change ((stepAt 99999 (choice rs sp) (.def_ id)).run (inScope [] st)).map _ = _
  rw [step]
  rfl

/-- Each arm uses two independent slots. The resulting reads, including
absence outside the recorded positions, survive the remaining bodies. -/
theorem advance (act : h.2.kind = .action)
    (shape : h.2.body = .mk [] (choice rs sp) outer) (sites : Sites sp rs) :
    Advance s h (After h (CompareGuards.Recorded s h (marks rs))) := by
  intro id st hs ready scalar _ ds
  obtain ⟨pos,input,sig,hit,_⟩ := ready.inputs h (.head _)
  have loc : Syntax.Inside h.2.span sp := by
    have placed := pos.tail shape
    unfold choice at placed
    exact placed.span
  have range : Mixed.Range h.2.span (marks rs) :=
    ⟨fun w m => loc.trans (sites.range.inside w m),sites.range.unique⟩
  let start := enterBody id h st
  have slots : Mixed.Ready s h id start (marks rs) :=
    ⟨⟨scalar.layout,scalar.concrete⟩,fun has => .self has (by simp [start,enterBody,bodyContext,has]),
      range.unique,fun w m => ready.fresh (.head _) (range.inside w m)⟩
  have checked : (checkBody id h.2).run start =
      .ok ((),Mixed.save id (headerKey h) start (marks rs)) := by
    rw [checkBody,act,shape]
    have plain := ready.scope.plain
    exact checked_choice sites (inputs input shape) slots
      ⟨plain.cur,plain.root,plain.subs,plain.structs,plain.types⟩ rfl ready.scope.hit
  have loop (ds) : (bodyLoop (h :: hs) ds).run st =
      (bodyLoop hs ds).run (finishParams (marks rs) [] id h st) := by
    rw [bodyLoop_cons ready.scope sig hit,checked]
    rfl
  have stable : Unchanged st (finishParams (marks rs) [] id h st) := by
    have u := CompareGuards.preserve id (headerKey h) start (marks rs)
    exact ⟨u.names,u.ctors,u.consts⟩
  refine ⟨_,loop ds,written_suffix ready range.inside (by simp),rfl,
    (Mixed.frame id (headerKey h) start (marks rs)).2.2.2.1,
    fun _ i => written_keeps range.inside (by simp) id st i,stable,?_⟩
  intro last body tables
  have owner : last.names.get? s.state = some (.def_ id) := by
    rw [(stable.trans tables).names,ready.scope.hit]
  obtain ⟨reads,miss⟩ := written_types range ready body
  have unit : (NamedLt.bound h last).unit = 0 := (context_frame true h last).2
  rw [unit] at miss
  exact ⟨id,st,hs,ready,owner,checked,loop,body,range,reads,miss⟩

def returns (Γ : TyEnv) (rs : List IntRecord) : List (Ta .empty Γ .int) :=
  rs.map fun r => Ta.ret (Tm.intLit r.value)

private theorem translate_arms {cx : Cx} {state label : String}
    (n : Nat) (Γ : TyEnv) (layout : FieldLayout id cx state label)
    (labels : ∀ r ∈ rs, r.field.text = label) (reads : Mixed.Reads id cx (marks rs)) :
    (rs.map IntRecord.term).mapM (trA (n+6) .empty Γ cx _ (Alg.act .empty .int) (Out.top .int)) =
      .ok (returns Γ rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨name,names⟩ := List.forall_mem_cons.mp labels
    rw [marks] at reads
    obtain ⟨later,early⟩ := List.forall_mem_append.mp reads
    obtain ⟨root,child⟩ := List.forall_mem_cons.mp early
    have head := Witness.Action.return_field (n+1) ⟨[r.owner],r.path⟩
      (Γ := Γ) (field := r.field) (sp := r.outer) layout name root
      (Witness.Action.literal n r.value (sp := r.inner) layout.plain (child _ (.head _)))
    rw [trBlockA.eq_def] at head
    change trA (n+6) .empty Γ cx _ (Alg.act .empty .int) (Out.top .int) r.term =
      .ok (Ta.ret (Tm.intLit r.value)) at head
    rw [List.map_cons,List.mapM_cons,head]
    simp only [Bind.bind,Except.bind,ih names later]
    rfl

private theorem render_choice {last : St} (n : Nat) (next : Bool)
    (info : ∀ r ∈ rs, Matches s h r)
    (plain : NamedLt.Plain last) (scalar : CoveredBody.Scalar s id last)
    (seen : Mixed.Reads id (context next h last) (marks rs)) :
    trBlockA (n+9) .empty (Witness.Action.env next) (context next h last) _
      (Alg.act .empty .int) (Out.top .int) [] (choice rs sp) =
      .ok (Ta.any (returns (Witness.Action.env next) rs)) := by
  obtain ⟨label,fields,slot⟩ := scalar.layout
  have labels : ∀ r ∈ rs, r.field.text = label := by
    intro r mem
    have eq := (info r mem).2
    exact (Prod.mk.inj (List.cons.inj (eq.symm.trans fields)).1).1
  have layout : FieldLayout id (context next h last) s.state label := by
    constructor
    · rw [(context_frame next h last).1]; exact plain
    · rw [(context_frame next h last).1]; exact slot
  have arms := translate_arms n (Witness.Action.env next) layout labels seen
  unfold choice
  rw [trBlockA.eq_def]
  change trA (n+8) .empty (Witness.Action.env next) (context next h last) _
    (Alg.act .empty .int) (Out.top .int) (.mk (.any [] (.arms (rs.map IntRecord.term))) sp) = _
  rw [trA.eq_def]
  change trAny (n+7) .empty (Witness.Action.env next) (context next h last) _
    (Alg.act .empty .int) (Out.top .int) [] (.arms (rs.map IntRecord.term)) = _
  rw [trAny.eq_def]
  simp only [arms]
  rfl

/-- Width does not consume translation depth. Every arm runs with the
same six calls available after the outer block, action and choice. -/
theorem translate {last : St} (n : Nat) (next : Bool)
    (shape : h.2.body = .mk [] (choice rs sp) outer)
    (recorded : CompareGuards.Recorded s h (marks rs) last)
    (plain : NamedLt.Plain last) (scalar : CoveredBody.Scalar s id last)
    (owner : last.names.get? s.state = some (.def_ id)) :
    trBlockA (n+9) .empty (Witness.Action.env next) (context next h last) _
      (Alg.act .empty .int) (Out.top .int) [] (choice rs sp) =
      .ok (Ta.any (returns (Witness.Action.env next) rs)) := by
  obtain ⟨j,st,hs,ready,key,_,_,_,_,reads,_⟩ := recorded
  have same : j = id := by
    have eq := Option.some.inj (key.symm.trans owner)
    injection eq
  subst j
  have seen : Mixed.Reads id (context next h last) (marks rs) := by
    intro w mem
    have hit := reads w mem
    change (context true h last).tyAtRec (context true h last).unit w.1 = _ at hit
    simp only [Cx.tyAtRec,context_key,(context_frame true h last).1,
      (context_frame true h last).2] at hit
    simp only [Cx.tyAtRec,context_key,(context_frame next h last).1,
      (context_frame next h last).2]
    exact hit
  exact render_choice (sp := sp) n next (inputs (ready.inputs _ (.head _)).2.1 shape) plain scalar seen

def action (rs : List IntRecord) : TypedTLA.Action :=
  .any (rs.map fun r => .ret (.intLit r.value))

private theorem emitted (Γ : TyEnv) (rs : List IntRecord) :
    (Ta.any (returns Γ rs)).a = action rs := by
  have eq : (Ta.branches (returns Γ rs)).1 =
      rs.map (fun r => TypedTLA.Action.ret (.intLit r.value)) := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      change TypedTLA.Action.ret (.intLit r.value) :: (Ta.branches (returns Γ rs)).1 = _
      exact congrArg (List.cons (TypedTLA.Action.ret (.intLit r.value))) ih
  exact congrArg TypedTLA.Action.any eq

-- Use the same entry reduction as Witness.Action.step_of_body, but keep
-- the actual branch result. Abstract the fixed-fuel block translator before
-- splitting on the receiver flag, so neither case reduces its recursion.
private theorem choice_step {last : St} (next : Bool)
    (shape : h.2.body = .mk [] (choice rs sp) outer)
    (recorded : CompareGuards.Recorded s h (marks rs) last)
    (plain : NamedLt.Plain last) (scalar : CoveredBody.Scalar s id last)
    (owner : last.names.get? s.state = some (.def_ id)) :
    stepActOf last .int (h.2,0,headerKey h) (Witness.Action.env next) next =
      .ok (Ta.any (returns (Witness.Action.env next) rs)) := by
  have body := translate 991 next shape recorded plain scalar owner
  rw [show (991 : Nat) + 9 = 1000 from rfl] at body
  have checked : (NamedLt.context h last).checkedState h.2 = .ok (NamedLt.bound h last) := by
    simp only [Cx.checkedState, NamedLt.context, plain.effects]; rfl
  unfold stepActOf stepIn
  generalize eq : trBlockA 1000 = block
  rw [eq] at body
  unfold NamedLt.context at checked
  cases next <;>
    simp only [Bool.false_eq_true, ↓reduceIte, checked, shape, Steps.act,
      Bind.bind, Except.bind] <;> exact body

-- Traverse the headers once. The same recorded call supplies both the
-- selected translation for lowering and the exact result used by retention.
private theorem finish_choice {file : SourceFile} {first : IntRecord} {rest : List IntRecord}
    (v : Valid g m src) (hf : g.files = [file]) (mem : h ∈ file.ast.items.flatMap headers)
    (kind : h.2.kind = .action)
    (others : ∀ j ∈ file.ast.items.flatMap headers, Guarded.Prior j ∨ j = h)
    (nextBody : h.2.body = .mk [] (choice (first::rest) sp) outer)
    (sites : Sites sp (first::rest)) :
    ∃ last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      CompareGuards.Recorded src.layout h (marks (first::rest)) last ∧
      stepActOf last .int (h.2,0,headerKey h) (Witness.Action.env true) true =
        .ok (Ta.any (returns (Witness.Action.env true) (first::rest))) := by
  have fields := (inputs (body_inputs v hf h mem) nextBody first (.head _)).2
  let post := fun j last => (j ≠ h → Branch.MixedPost src.layout j last) ∧
    (j = h → CompareGuards.Recorded src.layout h (marks (first::rest)) last)
  let test := fun j => j = h ∨ Scoped.Shape j ∨ ¬ Branch.Prior j
  have steps : ∀ {f}, g.files = [f] → ∀ j ∈ f.ast.items.flatMap headers,
      Advance src.layout j (fun i t => After j (post j) i t ∧
        (¬ test j → Saved src.layout i j t)) := by
    intro f eq j hj id st hs ready scalar basis ds
    have same := List.singleton_inj.mp (eq.symm.trans hf)
    subst f
    by_cases key : j = h
    · subst j
      obtain ⟨mid,loop,tail,mode,units,keep,tables,read⟩ :=
        advance kind nextBody sites ready scalar basis ds
      exact ⟨mid,loop,tail,mode,units,keep,tables,
        fun last body stable => ⟨fun no => (no rfl).elim,fun _ => read last body stable⟩,
        fun miss => (miss (.inl rfl)).elim⟩
    · have old := (others j hj).resolve_right key
      obtain ⟨mid,loop,tail,mode,units,keep,tables,read,saved⟩ :=
        Branch.structural_step v hf fields hj old ready scalar basis ds
      exact ⟨mid,loop,tail,mode,units,keep,tables,
        fun last body stable => ⟨fun _ => read last body stable,fun no => (key no).elim⟩,
        fun miss => saved (fun oldCase => miss (.inr oldCase))⟩
  obtain ⟨f,_,_,_,_,_,id,_,_,last,r,tables,scalar,unit,read⟩ :=
    produced_for (test := test) (reads := post) v fields steps
  have same := List.singleton_inj.mp (r.prepared.file.symm.trans hf)
  subst f
  have owner : last.names.get? src.layout.state = some (.def_ id) := by
    rw [tables.names,r.prepared.start.owner.hit]
  have recorded := (read h mem).1.2 rfl
  have run := fun next => choice_step next nextBody recorded r.plain scalar owner
  have all : Translations file id last := by
    intro j hj
    by_cases key : j = h
    · subst j
      constructor
      · exact fun next _ => ⟨_,run next⟩
      · intro fn
        cases fn.symm.trans kind
    · have old := (others j hj).resolve_right key
      obtain ⟨seen,saved⟩ := read j hj
      exact old.translated ((signature_inputs v hf).typed j hj) r.plain (seen.1 key)
        (fun miss => saved (fun bad => bad.elim key miss))
  obtain ⟨t,full,typed,kept⟩ := r.lower.result.retention_iff.mpr (r.selected_terms scalar unit all)
  have state : t.model.S = .int := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,names,_⟩ := kept
    have slot := (r.lower.result.full_layout full names).1
    exact (Prod.mk.inj (Except.ok.inj (slot.symm.trans (r.state_of scalar)))).2
  exact ⟨last,t,r.front,full,r.acceptEq.trans full,typed,kept,state,recorded,run true⟩

/-- Separate the selected-body traversal from the grammar used for the other
headers. The exact action and the retained model share one checker state. -/
theorem complete_with_headers {first : IntRecord} {rest : List IntRecord}
    (v : Valid g m src)
    (coverage : ∃ f n, g.files = [f] ∧ (n, src.next.decl) ∈ f.ast.items.flatMap headers ∧
      headerPath (n, src.next.decl) = src.next.path ∧ src.next.decl.kind = .action ∧
      ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ h = (n, src.next.decl))
    (shape : src.next.decl.body = .mk [] (choice (first::rest) sp) outer)
    (sites : Sites sp (first::rest)) :
    ∃ n last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      t.model.M.next = action (first::rest) ∧
      CompareGuards.Recorded src.layout (n,src.next.decl) (marks (first::rest)) last := by
  obtain ⟨file,n,hf,mem,path,act,others⟩ := coverage
  let h : Header := (n,src.next.decl)
  obtain ⟨last,t,front,full,ok,typed,kept,state,recorded,step⟩ :=
    finish_choice (h := h) v hf mem act others shape sites
  refine ⟨n,last,t,front,full,ok,typed,kept,state,?_,recorded⟩
  have key : src.next.resolved = (h.2,0,headerKey h) := by
    unfold Binding.resolved
    rw [← path]
    cases n <;> simp [h,headerKey,headerPath]
  have retained : ∃ next, stepActOf last t.model.S src.next.resolved
      (Model.selfTy t.model.S) true = .ok next ∧ t.model.M.next = next.a := by
    obtain ⟨_,next,_,_,_,hit,_,_,eq,_⟩ := kept
    exact ⟨next,hit,by rw [eq]⟩
  rw [state,key] at retained
  obtain ⟨next,hit,eq⟩ := retained
  simp only [Witness.Action.env] at step
  have sameAction : next = Ta.any (returns (Model.selfTy .int) (first::rest)) :=
    Except.ok.inj (hit.symm.trans step)
  rw [eq,sameAction]
  exact emitted _ _

/-- Nonempty literal choices, including singleton choices. No prior
projection, scanner result, checker state or translator run is required.
The exact selected next action preserves the source order and multiplicity. -/
theorem complete {first : IntRecord} {rest : List IntRecord}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    (allow : Predicate src.constraint.decl.body) (inv : Predicate src.invariant.decl.body)
    (shape : src.next.decl.body = .mk [] (choice (first::rest) sp) outer)
    (sites : Sites sp (first::rest)) :
    ∃ n last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      t.model.M.next = action (first::rest) ∧
      CompareGuards.Recorded src.layout (n,src.next.decl) (marks (first::rest)) last :=
  complete_with_headers v (other_headers v init allow inv) shape sites

/-- Consume a choice as the remaining suffix, with arbitrary preceding
writes. The checker uses fresh slots, while translation only needs the
arm reads on the final state. No whole-body equality is needed. -/
theorem choice_terminal {p : Span} {ρ : Fragment.Env}
    (arms : ∀ r ∈ rs, ∃ a, Fragment.expr s h.1.isSome 15 ρ true (some .state) r.term = some a)
    (loc : Syntax.Suffix p [] (choice rs sp)) (sites : Sites sp rs) :
    LocalTail.Fits p ⟨marks rs,[]⟩ ∧
    (∀ {st id outer}, Mixed.Ready s h id st (marks rs) → PlainScope st →
      st.body.owner = receiver id h.1.isSome → st.names.get? s.state = some (.def_ id) →
      (Check.stepBlock (.mk [] (choice rs sp) outer) (.def_ id)).run st =
        .ok ((),write id (headerKey h) st (marks rs) [])) ∧
    (∀ {last id} (n : Nat), NamedLt.Plain last → CoveredBody.Scalar s id last →
      Mixed.Reads id (NamedLt.bound h last) (marks rs) →
      ∃ t, trBlockA (n+9) .empty (Model.selfTy .int) (NamedLt.bound h last) _
        (Alg.act .empty .int) (Out.top .int) [] (choice rs sp) = .ok t ∧ t.a = action rs) := by
  have info : ∀ r ∈ rs, Matches s h r := by
    intro r mem
    obtain ⟨_,ok⟩ := arms r mem
    exact arm_input ok
  have sub : Syntax.Inside p sp := by
    have placed := loc.nil
    unfold choice at placed
    exact placed.span
  refine ⟨⟨⟨fun w m => sub.trans (sites.range.inside w m),sites.range.unique⟩,
    ⟨by simp,List.Pairwise.nil⟩⟩,?_,?_⟩
  · intro st id outer slots scope own hit
    exact checked_choice sites info slots scope own hit
  · intro last id n plain scalar reads
    exact ⟨_,render_choice (sp := sp) n true info plain scalar reads,emitted _ _⟩

end Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
