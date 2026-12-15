import Pipeline.Surface.Tr.FragmentChoicePrefix

/-! Experimental F0019 / #248. Require sequences ending in a literal
choice. Each guard has its own lexical scope and sees the same receiver. -/

namespace Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail Sequential CoveredBody
open ReceiverConjunction (GuardTree charge Inputs)
open CompareGuards (view)
open Syntax (Suffix SuffixAt)

variable {s : Schema} {h : Header} {ss : List SStmt} {w : Writes} {k : Nat}
  {p sp outer : Span} {rs : List IntRecord} {g : Graph} {m : String} {src : Source}

/-- Source grammar. The indices compute the reverse write schedule and
a sufficient translation budget, including all arms of the final choice. -/
inductive Guards (rs : List IntRecord) : List SStmt → Writes → Nat → Prop where
  | done : Guards rs [] ⟨marks rs,[]⟩ 9
  | guard {c q u flat n tail v b} (head : GuardTree c u flat n)
      (rest : Guards rs tail v b) :
      Guards rs (.require c q :: tail) (u.thenWrite v) (max (3*n+2) (b+1))

/-- The emitted action has exactly one require per source guard. Each
condition translates at its own fuel in the unchanged action context. -/
inductive Emits (cx : Cx) (rs : List IntRecord) : List SStmt → Nat → TypedTLA.Action → Prop where
  | done {fuel : Nat} : Emits cx rs [] fuel (action rs)
  | guard {c q d tail a} {x : Tm .empty (Model.selfTy .int) .bool}
      (term : tr d .empty (Model.selfTy .int) cx c = .ok ⟨.bool,x⟩)
      (rest : Emits cx rs tail (d+1) a) :
      Emits cx rs (.require c q :: tail) (d+2) (.req x.e a)

def atChoice (h : Header) (last : St) (ss : List SStmt) (rs : List IntRecord) (sp : Span) (k : Nat) :=
  trBlockA k .empty (Model.selfTy .int) (NamedLt.bound h last) _
    (Alg.act .empty .int) (Out.top .int) ss (choice rs sp)

private theorem receiver_signature (sig : Signature s h) (has : h.2.selfParam.isSome = true) :
    Signature s (view h) := by
  have method : h.1.isSome = true := by
    have params := sig.2.2
    unfold Params at params
    split at params <;> first | assumption | contradiction | rename_i absent _; simp [absent] at has
  refine ⟨?_,?_,method⟩
  · obtain ⟨_,present⟩ := Option.isSome_iff_exists.mp method
    simpa only [view,present] using sig.1
  · unfold Schema.resolve
    have name : typeName (view h).2.ret = some "Bool" := by
      simp [view,Syntax.guardSignature,typeName,one,show short "Bool" = true by decide,guard]
    rw [name]
    rfl

private theorem Guards.inputs {σ cost}
    (seq : Guards rs ss w k) (sig : Signature s h) (has : h.2.selfParam.isSome = true)
    (line : Prefix s h.1.isSome (Sequential.locals h []) ss σ cost) :
    charge s h ss = cost ∧ Inputs s h ss := by
  have liftTest {c v} (val : Fragment.expr s h.1.isSome 16 (Sequential.locals h [])
      false (some .bool) c = some v) : Mixed.infer s (view h) 16 false (some .bool) c = some v := by
    simpa only [Mixed.infer,view,Sequential.locals,List.map_nil,List.nil_append,formalNames,has,
      Syntax.guardSignature,Option.isSome_some,↓reduceIte] using val
  induction seq generalizing cost with
  | done =>
    cases line
    exact ⟨rfl,by simp [Inputs]⟩
  | guard _ _ ih =>
    cases line with
    | require test _ rest =>
      obtain ⟨len,more⟩ := ih rest
      have val := liftTest test
      refine ⟨by simp [charge,val,node,len],?_⟩
      intro e p hit
      rcases List.mem_cons.mp hit with eq | later
      · cases eq
        exact ⟨receiver_signature sig has,_,val⟩
      · exact more e p later

theorem Guards.bound (seq : Guards rs ss w k) (inputs : Inputs s h ss) :
    k ≤ max (charge s h ss + 98) (3 * charge s h ss + 2) := by
  induction seq with
  | done => simp [charge]
  | @guard c q _ _ _ tail _ _ tree _ ih =>
    obtain ⟨_,v,val⟩ := inputs c q (.head _)
    have bound := tree.height val
    have rest := ih (fun e p hit => inputs e p (.tail _ hit))
    simp only [charge,val,Option.map_some,Option.getD_some]
    omega

/-- The checker consumes disjoint sibling ranges in source order and
each guard restores the incoming scope. Translation reads both parts of
the reverse schedule from one final state. -/
private theorem Guards.visit {ρ : Fragment.Env} (seq : Guards rs ss w k) (inputs : Inputs s h ss)
    (small : charge s h ss ≤ 256) (placed : Syntax.Placed h.2)
    (loc : Suffix p ss (choice rs sp)) (has : h.2.selfParam.isSome = true)
    (arms : ∀ r ∈ rs, ∃ a, Fragment.expr s h.1.isSome 15 ρ true (some .state) r.term = some a)
    (sites : Sites sp rs) :
    Fits p w ∧
    (∀ {st id outer}, Ready s h id st w.types → PlainScope st →
      st.body.owner = receiver id h.1.isSome → st.names.get? s.state = some (.def_ id) →
      (Check.stepBlock (.mk ss (choice rs sp) outer) (.def_ id)).run st =
        .ok ((),write id (headerKey h) st w.types w.names)) ∧
    (∀ {last id fuel}, PlainScope last → NamedLt.Plain last → CoveredBody.Scalar s id last →
      (∀ q, Syntax.Inside p q → bvAt (NamedLt.bound h last) q = none) →
      Scope.Seen id (NamedLt.bound h last) w → k ≤ fuel → ∃ t, atChoice h last ss rs sp fuel = .ok t ∧
        Emits (NamedLt.bound h last) rs ss fuel t.a) := by
  induction seq generalizing p with
  | done =>
    obtain ⟨fit,check,render⟩ := choice_terminal (h := h) arms loc sites
    refine ⟨fit,check,?_⟩
    intro last id fuel _ plain scalar _ seen room
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+9 := ⟨fuel-9,by omega⟩
    obtain ⟨t,run,eq⟩ := render n plain scalar seen.1
    exact ⟨t,run,by rw [eq]; exact .done⟩
  | @guard c q u _ _ tail v _ tree _ ih =>
    cases c
    obtain ⟨here,_,sub,sep,later⟩ := SuffixAt.require loc
    obtain ⟨sig,t,val⟩ := inputs _ q (.head _)
    have input : Input s (view h) _ := ⟨placed.guardSignature,sig,rfl,16,false,some .bool,t,val⟩
    have len := tree.height val
    simp only [charge,val,Option.map_some,Option.getD_some] at small
    obtain ⟨fit,run,render⟩ := ih (fun e p hit => inputs e p (.tail _ hit)) (by omega) later
    refine ⟨(tree.ranges here).1.concat fit here.span sub sep,?_,?_⟩
    · intro st id outer slots scope own hit
      have range := (tree.ranges here).1
      have frame := Variant.write_frame range.1.inside range.2.1 st id (headerKey h)
      have fresh : Ready s h id st (v.types ++ u.types) := slots
      unfold Check.stepBlock at run ⊢
      rw [tree.consume input (by omega) scope here fresh.append.1 has,
        run (st := write id (headerKey h) st u.types u.names)
          ((fresh.locals u.names).append.2) (Annotated.scope_write scope _ _ _ _)
          (by rw [frame.body,own]) (by rw [frame.names,hit])]
      simp only [Writes.thenWrite,write_append]
    · intro last id fuel scope plain scalar safe seen room
      obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
      obtain ⟨x,guardTerm⟩ := tree.render input scope here has plain scalar safe
        (.inl seen.seq.1) d (by omega)
      obtain ⟨y,suffix,order⟩ := render scope plain scalar (fun q i => safe q (sub.trans i))
        seen.seq.2 (fuel := d+1) (by omega)
      refine ⟨(Alg.act .empty .int).req x y,?_,.guard guardTerm order⟩
      unfold atChoice at suffix ⊢
      rw [trBlockA.eq_def]
      simp only [BoolTree.atBool guardTerm,suffix]
      rfl

open Variant Inventory TypedChain

-- The suffix can use the method owner and state name after all guards.
-- Both are supplied by the callable loop, not by the grammar.
private theorem advanceGuards {outer : Span} (has : h.2.selfParam.isSome = true)
    (act : h.2.kind = .action) (shape : h.2.body = .mk ss (choice rs sp) outer)
    (fits : ∀ {p}, Syntax.Suffix p ss (choice rs sp) → Fits p w)
    (check : ∀ {p st id}, Syntax.Suffix p ss (choice rs sp) → Ready s h id st w.types →
      PlainScope st →
      st.body.owner = receiver id h.1.isSome → st.names.get? s.state = some (.def_ id) →
      (Check.stepBlock (.mk ss (choice rs sp) outer) (.def_ id)).run st =
        .ok ((),write id (headerKey h) st w.types w.names)) :
    Advance s h (After h (LocalGuards.Recorded s h w)) := by
  intro id st hs ready scalar _ ds
  obtain ⟨pos,_,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨_,sub,loc⟩ := pos.suffix shape
  have fit := Sequential.widen (fits loc) sub
  let start := enterBody id h st
  have slots : Ready s h id start w.types :=
    ⟨⟨scalar.layout,scalar.concrete⟩,fun _ => .self has (by simp [start,enterBody,bodyContext,has]),
      fit.1.unique,fun w m => ready.fresh (.head _) (fit.1.inside w m)⟩
  have checked : (checkBody id h.2).run start =
      .ok ((),write id (headerKey h) start w.types w.names) := by
    rw [checkBody,act,shape]
    have plain := ready.scope.plain
    exact check loc slots ⟨plain.cur,plain.root,plain.subs,plain.structs,plain.types⟩ rfl ready.scope.hit
  have loop (ds) : (bodyLoop (h :: hs) ds).run st =
      (bodyLoop hs ds).run (finishParams w.types w.names id h st) := by
    rw [bodyLoop_cons ready.scope sig hit,checked]
    rfl
  have frame := write_frame fit.1.inside fit.2.1 start id (headerKey h)
  have stable : Unchanged st (finishParams w.types w.names id h st) :=
    ⟨frame.names,frame.ctors,frame.consts⟩
  refine ⟨_,loop ds,written_suffix ready fit.1.inside fit.2.1,rfl,frame.typeUnits,
    fun _ i => written_keeps fit.1.inside fit.2.1 id st i,stable,?_⟩
  intro last body tables
  have owner : last.names.get? s.state = some (.def_ id) := by
    rw [(stable.trans tables).names,ready.scope.hit]
  obtain ⟨reads,miss⟩ := written_types fit.1 ready body
  obtain ⟨names,absent⟩ := written_names fit.2 ready body
  exact ⟨id,st,hs,ready,owner,checked,loop,body,fit,⟨reads,names⟩,miss,absent⟩

private theorem choiceEntry {last : St} (shape : h.2.body = .mk ss (choice rs sp) outer)
    (plain : NamedLt.Plain last) :
    stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true = atChoice h last ss rs sp 1000 := by
  unfold stepActOf stepIn
  simp only [↓reduceIte,shape,Cx.checkedState,plain.effects,atChoice,NamedLt.bound,NamedLt.context,Steps.act]
  rfl

private theorem finish {file : SourceFile} {ρ : Fragment.Env}
    (v : Valid g m src) (hf : g.files = [file]) (mem : h ∈ file.ast.items.flatMap headers)
    (kind : h.2.kind = .action)
    (others : ∀ j ∈ file.ast.items.flatMap headers, Guarded.Prior j ∨ j = h)
    (has : h.2.selfParam.isSome = true)
    (shape : h.2.body = .mk ss (choice rs sp) outer)
    (arms : ∀ r ∈ rs, ∃ a, Fragment.expr src.layout h.1.isSome 15 ρ true (some .state) r.term = some a)
    (sites : Sites sp rs) (seq : Guards rs ss w k) (inputs : Inputs src.layout h ss)
    (small : charge src.layout h ss ≤ 256) :
    k ≤ 770 ∧ ∃ last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      PlainScope last ∧ NamedLt.Plain last ∧
      (∀ j, last.names.get? src.layout.state = some (.def_ j) → CoveredBody.Scalar src.layout j last) ∧
      LocalGuards.Recorded src.layout h w last ∧
      (∀ d, k ≤ d → ∃ a, atChoice h last ss rs sp d = .ok a ∧
        Emits (NamedLt.bound h last) rs ss d a.a) ∧
      stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true =
        atChoice h last ss rs sp 1000 := by
  have limit : k ≤ 770 := by
    have bound := seq.bound inputs
    omega
  have placed := (header_ranges v.2.1 hf).1 h mem
  have next : Advance src.layout h (After h (LocalGuards.Recorded src.layout h w)) :=
    advanceGuards has kind shape (fun loc => (seq.visit inputs small placed loc has arms sites).1)
      (fun loc slots scope own hit => (seq.visit inputs small placed loc has arms sites).2.1
        slots scope own hit)
  have fields : ∃ label, src.layout.fields = [(label,.int)] := by
    apply CompareGuards.fields_of v
    intro file' eq j hj
    have same := List.singleton_inj.mp (eq.symm.trans hf)
    subst file'
    rcases others j hj with old | eq
    · exact .inl old
    · exact .inr (eq.symm ▸ has)
  obtain ⟨label,layout⟩ := fields
  let post := fun j last => (j ≠ h → Branch.MixedPost src.layout j last) ∧
    (j = h → LocalGuards.Recorded src.layout h w last)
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
        next ready scalar basis ds
      exact ⟨mid,loop,tail,mode,units,keep,tables,
        fun last body stable => ⟨fun no => (no rfl).elim,fun _ => read last body stable⟩,
        fun miss => (miss (.inl rfl)).elim⟩
    · have old := (others j hj).resolve_right key
      obtain ⟨mid,loop,tail,mode,units,keep,tables,read,saved⟩ :=
        Branch.structural_step v hf layout hj old ready scalar basis ds
      exact ⟨mid,loop,tail,mode,units,keep,tables,
        fun last body stable => ⟨fun _ => read last body stable,fun no => (key no).elim⟩,
        fun miss => saved (fun oldCase => miss (.inr oldCase))⟩
  obtain ⟨f,_,_,_,_,_,id,_,_,last,r,tables,scope,scalar,unit,read⟩ :=
    produced_scoped (test := test) (reads := post) v layout steps
  have same := List.singleton_inj.mp (r.prepared.file.symm.trans hf)
  subst f
  have owner : last.names.get? src.layout.state = some (.def_ id) := by
    rw [tables.names,r.prepared.start.owner.hit]
  have recorded := (read h mem).1.2 rfl
  have run : ∀ d, k ≤ d → ∃ a, atChoice h last ss rs sp d = .ok a ∧
      Emits (NamedLt.bound h last) rs ss d a.a := by
    obtain ⟨j,st,hs,ready,name,_,_,body,range,seen,_⟩ := recorded
    cases name.symm.trans owner
    obtain ⟨_,sub,loc⟩ := (ready.inputs _ (.head _)).1.suffix shape
    intro d room
    exact (seq.visit inputs small placed loc has arms sites).2.2 scope r.plain scalar
      (fun q i => written_no_bv range.1 ready body r.plain scalar (sub.trans i)) seen room
  have entry := choiceEntry shape r.plain
  have all : Translations file id last := by
    intro j hj
    by_cases key : j = h
    · subst j
      constructor
      · intro flag active
        obtain rfl := active.receiver has
        obtain ⟨x,ok,_⟩ := run 1000 (by omega)
        exact ⟨x,entry.trans ok⟩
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
  refine ⟨limit,last,t,r.front,full,r.acceptEq.trans full,typed,kept,state,scope,r.plain,?_,recorded,run,entry⟩
  intro j hit
  cases owner.symm.trans hit
  exact scalar

/-- Retain the selected path, final annotation scope and concrete scalar
layout for consumers that reconstruct a preservation derivation. -/
theorem complete_guarded_context {bs : List _root_.Surface.Binder}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    (allow : Comparison.Body src.constraint.decl.body) (inv : Comparison.Body src.invariant.decl.body)
    (has : src.next.decl.selfParam.isSome = true)
    (shape : src.next.decl.body = .mk ss (.mk (.any bs (.arms (rs.map IntRecord.term))) sp) outer)
    (seq : Guards rs ss w k) :
    k ≤ 770 ∧ ∃ n last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      headerPath (n,src.next.decl) = src.next.path ∧ PlainScope last ∧ NamedLt.Plain last ∧
      (∀ j, last.names.get? src.layout.state = some (.def_ j) → CoveredBody.Scalar src.layout j last) ∧
      LocalGuards.Recorded src.layout (n,src.next.decl) w last ∧
      Emits (NamedLt.bound (n,src.next.decl) last) rs ss 1000 t.model.M.next := by
  obtain ⟨file,n,hf,mem,path,act,others⟩ := Comparison.headers v init allow inv
  let h : Header := (n,src.next.decl)
  obtain ⟨rfl,_,_,j,σ,cost,_,key,line,_,cap,children⟩ := prefix_of_valid v shape
  have method : j.isSome = n.isSome := by
    have equal := key.trans path.symm
    cases j <;> cases n <;> first | rfl | simp [headerPath] at equal
  change LiteralChoice.Prefix src.layout j.isSome (Sequential.locals h []) ss σ cost at line
  rw [method] at line children
  have arms : ∀ r ∈ rs, ∃ a, Fragment.expr src.layout n.isSome 15 σ true (some .state) r.term = some a := by
    intro r hit
    obtain ⟨a,read,_⟩ := children r.term (List.mem_map_of_mem hit)
    exact ⟨a,read⟩
  have placed := (header_ranges v.2.1 hf).1 h mem
  have sites : Sites sp rs := sites_of_location (sp := sp) (rs := rs) (placed.tail shape)
  obtain ⟨len,inputs⟩ := seq.inputs ((signature_inputs v hf).typed h mem) has line
  obtain ⟨limit,last,t,front,full,ok,typed,kept,state,scope,plain,scalar,recorded,run,entry⟩ :=
    finish (h := h) (sp := sp) (outer := outer) (rs := rs) v hf mem act others has shape arms sites seq inputs (by omega)
  refine ⟨limit,n,last,t,front,full,ok,typed,kept,state,path,scope,plain,scalar,recorded,?_⟩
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
  obtain ⟨a,success,order⟩ := run 1000 (by omega)
  have same : next = a := Except.ok.inj (hit.symm.trans (entry.trans success))
  rw [eq,same]
  exact order

/-- Extend the list endpoint to any number of supported guards in a
receiver action. Validity supplies the binder check, arm and site facts,
guard inferences and total budget. The model keeps every request and
emits the guard spine followed by the exact ordered literal alternatives. -/
theorem complete_guarded {bs : List _root_.Surface.Binder}
    (v : Valid g m src) (init : Initialization src.init.decl.body)
    (allow : Comparison.Body src.constraint.decl.body) (inv : Comparison.Body src.invariant.decl.body)
    (has : src.next.decl.selfParam.isSome = true)
    (shape : src.next.decl.body = .mk ss (.mk (.any bs (.arms (rs.map IntRecord.term))) sp) outer)
    (seq : Guards rs ss w k) :
    k ≤ 770 ∧ ∃ n last t, Front.run g m = .ok last ∧ trFull last = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
      LocalGuards.Recorded src.layout (n,src.next.decl) w last ∧
      Emits (NamedLt.bound (n,src.next.decl) last) rs ss 1000 t.model.M.next := by
  obtain ⟨limit,n,last,t,front,full,ok,typed,kept,state,_,_,_,_,recorded,order⟩ :=
    complete_guarded_context (rs := rs) (ss := ss) (sp := sp) (outer := outer)
      v init allow inv has shape seq
  exact ⟨limit,n,last,t,front,full,ok,typed,kept,state,recorded,order⟩

end Pipeline.Surface.Tr.Fragment.Reuse.LiteralChoice
